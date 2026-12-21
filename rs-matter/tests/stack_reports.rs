#![recursion_limit = "256"]

//! A node run by `MatterStack` that is also a client: it subscribes to another node and
//! hears its reports through the `ReportDataHandler` given in `Options::reports`.
//!
//! Three in-process Matter stacks over loopback UDP (the setup of `binding.rs`):
//! - Sensor S: a Temperature Sensor (plain `InteractionModel`), `MeasuredValue` reported when
//!   the test changes it;
//! - Client C: a **`MatterStack`** node (Room Air Conditioner with a Binding and the
//!   `TemperatureMeasurement` client), run with `Options::new().reports(..)`;
//! - A commissioner, which puts both on one fabric, grants C View on S and writes C's binding.
//!
//! C then opens CASE to the bound S and reads `MeasuredValue`, subscribes to it, and its
//! report handler hears S's changes and the keep-alive. Without `Options::reports` the
//! stack disowns `ReportData` (the accessory role) and nothing is heard.

#![cfg(all(feature = "std", feature = "async-io"))]

use core::num::NonZeroU8;
use core::pin::pin;
use core::sync::atomic::{AtomicI32, AtomicU32, Ordering};

use std::net::UdpSocket;
use std::sync::Mutex;

use log::info;

use rand_core::Rng;

use rs_matter::cert::gen::VALID_FOREVER;
use rs_matter::cert::{MAX_CERT_TLV_AND_ASN1_LEN, MAX_CERT_TLV_LEN};
use rs_matter::crypto::{
    test_only_crypto, CanonAeadKey, CanonPkcSecretKey, Crypto, SecretKey, SigningSecretKey,
};
use rs_matter::dm::clusters::binding::{self, BindingHandler, Bindings};
use rs_matter::dm::clusters::decl::access_control::{
    AccessControlEntryAuthModeEnum, AccessControlEntryPrivilegeEnum,
};
use rs_matter::dm::clusters::decl::temperature_measurement::{
    self, AttributeId as TempAttr, TemperatureMeasurementClient as _,
};
use rs_matter::dm::clusters::desc::{self, ClusterHandler as _};
use rs_matter::dm::devices::test::{TEST_DEV_ATT, TEST_DEV_COMM, TEST_DEV_DET};
use rs_matter::dm::devices::{DEV_TYPE_ROOM_AIR_CONDITIONER, DEV_TYPE_TEMPERATURE_SENSOR};
use rs_matter::dm::endpoints::ROOT_ENDPOINT_ID;
use rs_matter::dm::networks::eth::EthNetwork;
use rs_matter::dm::networks::SysNetifs;
use rs_matter::dm::{
    endpoints, Async, Cluster, DataModel, Dataver, EmptyHandler, Endpoint, HandlerContext, Node,
    ReadContext,
};
use rs_matter::error::Error;
use rs_matter::im::encoding::ReportDataResp;
use rs_matter::im::subscriptions::DEFAULT_MAX_SUBSCRIPTIONS;
use rs_matter::im::{
    AttrPath, AttrResp, GenericPath, IMStatusCode, ImClient, InteractionModel,
    InteractionModelState, ReportContext, ReportDataHandler, SubscribeOutcome, TxOutcome,
};
use rs_matter::onboard::cac::{IcacGenerator, RcacGenerator};
use rs_matter::onboard::noc::NocGenerator;
use rs_matter::onboard::{CommissionOptions, Commissioner};
use rs_matter::persist::DummyKvBlobStore;
use rs_matter::respond::DefaultResponder;
use rs_matter::sc::case::CaseInitiator;
use rs_matter::sc::pase::MAX_COMM_WINDOW_TIMEOUT_SECS;
use rs_matter::sc::ExchangeInitiator as _;
use rs_matter::stack::eth::PreexistingEthernet;
use rs_matter::stack::mdns::Mdns;
use rs_matter::stack::net::std::StdNetStack;
use rs_matter::stack::net::NetStack;
use rs_matter::stack::{MatterStack, Options};
use rs_matter::tlv::{FromTLV, Nullable};
use rs_matter::transport::exchange::Exchange;
use rs_matter::transport::network::{Address, NoNetwork, SocketAddr, SocketAddrV6};
use rs_matter::transport::MatterBuffers;
use rs_matter::utils::init::InitMaybeUninit;
use rs_matter::utils::sync::MaybeSend;
use rs_matter::utils::sync::Notification;
use rs_matter::{clusters, devices, root_endpoint, with, Matter, MATTER_PORT};

use rs_matter::dm::clusters::decl::access_control::AccessControlAttrWrites as _;
use rs_matter::dm::clusters::decl::binding::BindingAttrWrites as _;
use rs_matter::utils::futures::{select, select3, Coalesce, Either};
use rs_matter::utils::timers::{Duration, Instant, Timer};

use static_cell::StaticCell;

use crate::common::mdns::stub_mdns_resolver;
use crate::common::{init_env_logger, run_device_controller, run_with_transport, MemKvBlobStore};

#[allow(dead_code)]
mod common;

const TEST_PASSCODE: u32 = 20202021;

/// The client's port; the sensor takes `MATTER_PORT`.
const PORT_C: u16 = 5581;
const PORT_S: u16 = MATTER_PORT;

const NODE_ID_C: u64 = 0x11;
const NODE_ID_S: u64 = 0x22;
const CONTROLLER_NODE_ID: u64 = 112233;

const ROOM_AC_ENDPOINT: u16 = 1;
const SENSOR_ENDPOINT: u16 = 1;

const MAX_BINDINGS: usize = 2;

/// The subscription's max interval ceiling the client asks for: short, so the keep-alive shows.
const MAX_INTERVAL_CEIL_SECS: u16 = 4;

const FLOW_TIMEOUT_SECS: u64 = 90;

type DeviceDmState = InteractionModelState<DEFAULT_MAX_SUBSCRIPTIONS, 0>;

/// The client's stack, with room for its futures in an unoptimized build.
const C_BUMP_SIZE: usize = 64 * 1024;
static C_STACK: StaticCell<MatterStack<C_BUMP_SIZE, EthNetwork>> = StaticCell::new();
static S_MATTER: StaticCell<Matter> = StaticCell::new();
static S_BUFFERS: StaticCell<MatterBuffers> = StaticCell::new();
static S_STATE: StaticCell<DeviceDmState> = StaticCell::new();
static CTRL_MATTER: StaticCell<Matter> = StaticCell::new();

/// The room's temperature the sensor serves, hundredths of a degree (the test changes it).
static ROOM_C100: AtomicI32 = AtomicI32::new(2150);

// ============================================================================
// Sensor S: a Temperature Sensor, reporting MeasuredValue when it changes
// ============================================================================

const TEMP_MEAS_CLUSTER: Cluster<'static> = temperature_measurement::FULL_CLUSTER
    .with_attrs(with!(required))
    .with_cmds(with!());

const SENSOR_NODE: Node<'static> = Node {
    endpoints: &[
        root_endpoint!(eth),
        Endpoint::new(
            SENSOR_ENDPOINT,
            devices!(DEV_TYPE_TEMPERATURE_SENSOR),
            clusters!(desc::DescHandler::CLUSTER, TEMP_MEAS_CLUSTER),
        ),
    ],
};

struct RoomSensor {
    dataver: Dataver,
    reported: AtomicI32,
}

impl temperature_measurement::ClusterHandler for RoomSensor {
    const CLUSTER: Cluster<'static> = TEMP_MEAS_CLUSTER;

    fn dataver(&self) -> u32 {
        self.dataver.get()
    }

    fn dataver_changed(&self) {
        self.dataver.changed();
    }

    /// Sample every 50 ms; a change is reported (the firmware's `TemperatureSensor` does the same
    /// with a step and a 10 s period).
    async fn run(&self, ctx: impl HandlerContext) -> Result<(), Error> {
        loop {
            let now = ROOM_C100.load(Ordering::Relaxed);
            if self.reported.swap(now, Ordering::Relaxed) != now {
                self.dataver.changed();
                ctx.notify_attr_changed(
                    SENSOR_ENDPOINT,
                    TEMP_MEAS_CLUSTER.id,
                    TempAttr::MeasuredValue as _,
                );
            }
            Timer::after(Duration::from_millis(50)).await;
        }
    }

    fn measured_value(&self, _ctx: impl ReadContext) -> Result<Nullable<i16>, Error> {
        Ok(Nullable::some(ROOM_C100.load(Ordering::Relaxed) as i16))
    }

    fn min_measured_value(&self, _ctx: impl ReadContext) -> Result<Nullable<i16>, Error> {
        Ok(Nullable::some(-4500))
    }

    fn max_measured_value(&self, _ctx: impl ReadContext) -> Result<Nullable<i16>, Error> {
        Ok(Nullable::some(13_000))
    }
}

fn sensor_data_model<'a>(
    matter: &'a Matter<'a>,
    mut rand: impl Rng + Copy,
    sensor: &'a RoomSensor,
) -> impl DataModel + 'a {
    (
        SENSOR_NODE,
        endpoints::EthSysHandlerBuilder::new()
            .netif_diag(&SysNetifs)
            .build(matter, rand)
            .chain(
                |e, c| e == SENSOR_ENDPOINT && c == desc::DescHandler::CLUSTER.id,
                Async(desc::DescHandler::new(Dataver::new_rand(&mut rand)).adapt()),
            )
            .chain(
                |e, c| e == SENSOR_ENDPOINT && c == TEMP_MEAS_CLUSTER.id,
                Async(temperature_measurement::HandlerAdaptor(sensor)),
            ),
    )
}

// ============================================================================
// Client C: Room AC with Binding + TemperatureMeasurement client, and a report handler
// ============================================================================

const ROOM_AC_NODE: Node<'static> = Node {
    endpoints: &[
        root_endpoint!(eth),
        Endpoint::new_with_clients(
            ROOM_AC_ENDPOINT,
            devices!(DEV_TYPE_ROOM_AIR_CONDITIONER),
            clusters!(desc::DescHandler::CLUSTER, binding::CLUSTER),
            &[TEMP_MEAS_CLUSTER.id],
        ),
    ],
};

fn room_ac_data_model<'a>(
    matter: &'a Matter<'a>,
    mut rand: impl Rng + Copy,
    bindings: &'a Bindings<MAX_BINDINGS>,
) -> impl DataModel + 'a {
    (
        ROOM_AC_NODE,
        EmptyHandler
            .chain(
                |e, _| e == ROOT_ENDPOINT_ID,
                Async(MatterStack::<0, EthNetwork>::root_handler(
                    matter,
                    &(),
                    rand,
                )),
            )
            .chain(
                |e, c| e == ROOM_AC_ENDPOINT && c == desc::DescHandler::CLUSTER.id,
                Async(desc::DescHandler::new(Dataver::new_rand(&mut rand)).adapt()),
            )
            .chain(
                |e, c| e == ROOM_AC_ENDPOINT && c == binding::CLUSTER.id,
                Async(
                    BindingHandler::new(Dataver::new_rand(&mut rand), ROOM_AC_ENDPOINT, bindings)
                        .adapt(),
                ),
            ),
    )
}

/// What the client's report handler heard: the last room temperature, how many reports, and
/// when the last one came.
#[derive(Default)]
struct RoomReports {
    count: AtomicU32,
    last_c100: Mutex<Option<i16>>,
    last_at: Mutex<Option<Instant>>,
    arrived: Notification,
}

impl ReportDataHandler for RoomReports {
    async fn handle_report(
        &self,
        _ctx: impl ReportContext,
        report: &ReportDataResp<'_>,
    ) -> Result<(), IMStatusCode> {
        let mut value = None;
        if let Some(attr_reports) = &report.attr_reports {
            for attr in attr_reports.iter().flatten() {
                if let AttrResp::Data(data) = attr {
                    if data.path.attr == Some(TempAttr::MeasuredValue as u32) {
                        value = Nullable::<i16>::from_tlv(&data.data)
                            .ok()
                            .and_then(|n| n.into_option());
                    }
                }
            }
        }
        // A keep-alive (no change) carries no attribute: the last value stands.
        if value.is_some() {
            *self.last_c100.lock().unwrap() = value;
        }
        *self.last_at.lock().unwrap() = Some(Instant::now());
        let n = self.count.fetch_add(1, Ordering::Relaxed) + 1;
        info!("Client: report #{n}: room {value:?} (c100)");
        self.arrived.notify();
        Ok(())
    }
}

/// No mDNS: the commissioner and C are given the addresses (as in `binding.rs`).
struct NoMdns;

impl Mdns for NoMdns {
    #[allow(clippy::too_many_arguments)]
    fn run<C, S>(
        &mut self,
        _matter: &Matter<'_>,
        _crypto: &C,
        _net_stack: &S,
        _mac: &[u8],
        _ipv4: std::net::Ipv4Addr,
        _ipv6: &[std::net::Ipv6Addr],
        _interface: u32,
    ) -> impl core::future::Future<Output = Result<(), Error>> + MaybeSend
    where
        C: Crypto,
        S: NetStack,
    {
        core::future::pending()
    }
}

// ============================================================================
// The test
// ============================================================================

#[test]
fn test_stack_node_hears_its_subscription_reports() {
    let thread = std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            init_env_logger();
            futures_lite::future::block_on(async {
                run_test().await.unwrap();
            });
        })
        .unwrap();
    thread.join().unwrap();
}

async fn run_test() -> Result<(), Error> {
    // ---- Client C: a MatterStack node with a report handler ----
    let stack = C_STACK.uninit().init_with(MatterStack::init_with_port(
        &TEST_DEV_DET,
        TEST_DEV_COMM,
        &TEST_DEV_ATT,
        PORT_C,
    ));
    let c_crypto = test_only_crypto();
    let c_rand = c_crypto.rand()?;
    let mut c_store = MemKvBlobStore::default();
    // Not commissioned: this opens the basic commissioning window.
    stack.startup(&c_crypto, &mut c_store).await?;
    let c_kv = stack.kv(c_store);
    let c_matter = stack.matter();
    let bindings = Bindings::<MAX_BINDINGS>::new();
    let reports = RoomReports::default();
    let c_fut = stack.run_eth(
        PreexistingEthernet::new(StdNetStack::new(), SysNetifs, &(), NoMdns),
        &c_crypto,
        room_ac_data_model(c_matter, c_rand, &bindings),
        c_kv,
        Options::new().reports(&reports),
    );

    // ---- Sensor S ----
    let s_matter = S_MATTER.uninit().init_with(Matter::init(
        &TEST_DEV_DET,
        TEST_DEV_COMM,
        &TEST_DEV_ATT,
        PORT_S,
    ));
    let s_crypto = test_only_crypto();
    let mut s_rand = s_crypto.rand()?;
    let s_buffers = S_BUFFERS.uninit().init_with(MatterBuffers::init());
    let s_state = S_STATE.init(InteractionModelState::new());
    let s_kv = s_matter.kv(DummyKvBlobStore);
    let sensor = RoomSensor {
        dataver: Dataver::new_rand(&mut s_rand),
        reported: AtomicI32::new(ROOM_C100.load(Ordering::Relaxed)),
    };
    let s_dm = InteractionModel::new(
        s_matter,
        &s_crypto,
        s_buffers,
        sensor_data_model(s_matter, s_rand, &sensor),
        &s_kv,
        s_state,
    );
    s_matter.open_basic_comm_window(MAX_COMM_WINDOW_TIMEOUT_SECS, &s_crypto, &())?;
    let s_responder = DefaultResponder::new(&s_dm);
    let s_net = async_io::Async::<UdpSocket>::bind(device_bind_addr(PORT_S))?;
    let s_fut = async {
        select3(
            s_matter.run(&s_crypto, &s_net, &s_net, NoNetwork),
            s_responder.run::<4, 4>(),
            s_dm.run(),
        )
        .coalesce()
        .await
    };

    // ---- The commissioner ----
    let ctrl_matter = CTRL_MATTER.uninit().init_with(Matter::init(
        &TEST_DEV_DET,
        TEST_DEV_COMM,
        &TEST_DEV_ATT,
        0,
    ));
    let ctrl_crypto = test_only_crypto();
    let ctrl_net = async_io::Async::<UdpSocket>::bind(SocketAddr::V6(SocketAddrV6::new(
        std::net::Ipv6Addr::UNSPECIFIED,
        0,
        0,
        0,
    )))?;

    let controller_fut = run_with_transport(
        ctrl_matter.run(&ctrl_crypto, &ctrl_net, &ctrl_net, NoNetwork),
        run_flow_with_timeout(
            ctrl_matter,
            &ctrl_crypto,
            c_matter,
            &c_crypto,
            &bindings,
            &reports,
        ),
    );
    let devices_fut = async {
        let mut c_fut = pin!(c_fut);
        let mut s_fut = pin!(s_fut);
        select(&mut c_fut, &mut s_fut).coalesce().await
    };

    run_device_controller(devices_fut, controller_fut).await
}

async fn run_flow_with_timeout<C: Crypto, CC: Crypto>(
    ctrl_matter: &Matter<'_>,
    ctrl_crypto: &C,
    c_matter: &Matter<'_>,
    c_crypto: &CC,
    bindings: &Bindings<MAX_BINDINGS>,
    reports: &RoomReports,
) -> Result<(), Error> {
    let mut flow = pin!(run_flow(
        ctrl_matter,
        ctrl_crypto,
        c_matter,
        c_crypto,
        bindings,
        reports
    ));
    let mut timeout = pin!(Timer::after(Duration::from_secs(FLOW_TIMEOUT_SECS)));
    match select(&mut flow, &mut timeout).await {
        Either::First(result) => result,
        Either::Second(_) => panic!("bound sensor flow timed out after {FLOW_TIMEOUT_SECS}s"),
    }
}

async fn run_flow<C: Crypto, CC: Crypto>(
    ctrl_matter: &Matter<'_>,
    ctrl_crypto: &C,
    c_matter: &Matter<'_>,
    c_crypto: &CC,
    bindings: &Bindings<MAX_BINDINGS>,
    reports: &RoomReports,
) -> Result<(), Error> {
    let addr_c = device_addr(PORT_C)?;
    let addr_s = device_addr(PORT_S)?;

    info!("=== Setup: commission both, grant C View on S, bind C's EP 1 to S's temperature ===");
    let fab = commission_both(ctrl_matter, ctrl_crypto, addr_c, addr_s).await?;
    write_sensor_acl(ctrl_matter, ctrl_crypto, fab).await?;
    write_client_binding(ctrl_matter, ctrl_crypto, fab).await?;

    // The bound target, from C's own registry (what the firmware's PeerLink would look up).
    let (fab_idx, node, endpoint) = bound_temperature(bindings).expect("a bound temperature");
    assert_eq!((node, endpoint), (NODE_ID_S, SENSOR_ENDPOINT));

    info!("=== S1: CASE from C to S, then a read ===");
    let t0 = Instant::now();
    let case = Exchange::initiate_plaintext(c_matter.transport(), c_crypto, addr_s).await?;
    CaseInitiator::perform(c_matter, case, c_crypto, fab_idx, node, None).await?;
    let case_ms = t0.elapsed().as_millis();
    let t1 = Instant::now();
    let exchange = Exchange::initiate(c_matter, c_crypto, fab_idx, node).await?;
    let read = exchange
        .temperature_measurement()
        .measured_value_read(endpoint)
        .await?;
    let read_ms = t1.elapsed().as_millis();
    let read = read.into_option();
    info!("S1: CASE {case_ms} ms, read {read_ms} ms: room {read:?}");
    assert_eq!(read, Some(2150));

    info!("=== S2: C subscribes to S's MeasuredValue ===");
    let path = AttrPath::from_gp(&GenericPath::new(
        Some(endpoint),
        Some(TEMP_MEAS_CLUSTER.id),
        Some(TempAttr::MeasuredValue as u32),
    ));
    let paths = [path];
    let exchange = Exchange::initiate(c_matter, c_crypto, fab_idx, node).await?;
    let mut sender = exchange.subscribe_sender().await?;
    let mut chunk = loop {
        match sender.tx().await? {
            TxOutcome::BuildRequest(builder) => {
                sender = builder
                    .keep_subs(true)?
                    .min_int_floor(0)?
                    .max_int_ceil(MAX_INTERVAL_CEIL_SECS)?
                    .attr_requests_from(&paths)?
                    .fabric_filtered(true)?
                    .end()?;
            }
            TxOutcome::GotResponse(c) => break c,
        }
    };
    let mut primed = None;
    let established = loop {
        {
            let resp = chunk.response()?;
            if let Some(attr_reports) = &resp.attr_reports {
                for attr in attr_reports.iter().flatten() {
                    if let AttrResp::Data(data) = attr {
                        primed = Nullable::<i16>::from_tlv(&data.data)
                            .ok()
                            .and_then(|n| n.into_option());
                    }
                }
            }
        }
        match chunk.complete().await? {
            SubscribeOutcome::NextChunk(next) => chunk = next,
            SubscribeOutcome::Established(est) => break est,
        }
    };
    info!(
        "S2: subscription {} established, max interval {} s, priming report: room {primed:?}",
        established.subscription_id, established.max_int
    );
    assert_eq!(primed, Some(2150));

    info!("=== S2: the room warms to 22.30; S reports it ===");
    let changed_at = Instant::now();
    ROOM_C100.store(2230, Ordering::Relaxed);
    wait_for(reports, |v| v == Some(2230), 10).await;
    info!(
        "S2: change heard {} ms after it was made",
        changed_at.elapsed().as_millis()
    );

    info!("=== S2: no change; a keep-alive report within the max interval ===");
    let before = reports.count.load(Ordering::Relaxed);
    let quiet_from = Instant::now();
    let deadline = quiet_from + Duration::from_secs(established.max_int as u64 + 3);
    while reports.count.load(Ordering::Relaxed) == before {
        if Instant::now() > deadline {
            panic!("no keep-alive report within the max interval");
        }
        Timer::after(Duration::from_millis(100)).await;
    }
    info!(
        "S2: keep-alive after {} ms of quiet; room still {:?}",
        quiet_from.elapsed().as_millis(),
        *reports.last_c100.lock().unwrap()
    );
    assert_eq!(*reports.last_c100.lock().unwrap(), Some(2230));

    info!("=== S2: a second change, after the keep-alive ===");
    ROOM_C100.store(2195, Ordering::Relaxed);
    wait_for(reports, |v| v == Some(2195), 10).await;

    info!("=== The stack node heard its subscription's reports ===");
    Ok(())
}

async fn wait_for(reports: &RoomReports, ok: impl Fn(Option<i16>) -> bool, secs: u64) {
    let deadline = Instant::now() + Duration::from_secs(secs);
    loop {
        if ok(*reports.last_c100.lock().unwrap()) {
            return;
        }
        if Instant::now() > deadline {
            panic!(
                "the report never came: last {:?}",
                *reports.last_c100.lock().unwrap()
            );
        }
        let _ = select(
            reports.arrived.wait(),
            Timer::after(Duration::from_millis(200)),
        )
        .await;
    }
}

/// C's binding to a temperature: (fabric, node, endpoint).
fn bound_temperature(bindings: &Bindings<MAX_BINDINGS>) -> Option<(NonZeroU8, u64, u16)> {
    (0..bindings.len()).find_map(|i| {
        let b = bindings.get(i)?;
        if b.local_endpoint != ROOM_AC_ENDPOINT
            || b.cluster.is_some_and(|c| c != TEMP_MEAS_CLUSTER.id)
        {
            return None;
        }
        Some((b.fab_idx, b.node?, b.endpoint?))
    })
}

async fn commission_both<C: Crypto>(
    matter: &Matter<'_>,
    crypto: &C,
    addr_c: Address,
    addr_s: Address,
) -> Result<NonZeroU8, Error> {
    const FABRIC_ID: u64 = 1;
    const ADMIN_VENDOR_ID: u16 = 0xFFF1;

    let mut rcac_buf = [0u8; MAX_CERT_TLV_AND_ASN1_LEN];
    let mut rcac_gen = RcacGenerator::new(&mut rcac_buf);
    let (rcac_priv, rcac) = rcac_gen.generate(crypto, FABRIC_ID, VALID_FOREVER)?;
    let mut icac_buf = [0u8; MAX_CERT_TLV_AND_ASN1_LEN];
    let mut icac_gen = IcacGenerator::new(&mut icac_buf);
    let (icac_priv, icac) =
        icac_gen.generate(crypto, rcac_priv.reference(), rcac, VALID_FOREVER)?;
    drop(rcac_priv);

    let controller_secret_key = crypto.generate_secret_key()?;
    let mut controller_csr_buf = [0u8; 256];
    let controller_csr = controller_secret_key.csr(&mut controller_csr_buf)?;
    let mut controller_secret_key_canon = CanonPkcSecretKey::new();
    controller_secret_key.write_canon(&mut controller_secret_key_canon)?;
    let mut noc_buf = [0u8; MAX_CERT_TLV_AND_ASN1_LEN];
    let mut noc_generator = NocGenerator::create(icac_priv.reference(), rcac, icac, &mut noc_buf)?;
    let controller_noc = noc_generator.generate(
        crypto,
        controller_csr,
        CONTROLLER_NODE_ID,
        &[],
        VALID_FOREVER,
    )?;
    let mut ipk = CanonAeadKey::new();
    crypto.rand()?.fill_bytes(ipk.access_mut());
    let ctrl_fab_idx = matter.with_state(|state| {
        state
            .fabrics
            .add(
                crypto,
                controller_secret_key_canon.reference(),
                rcac,
                controller_noc,
                icac,
                Some(ipk.reference()),
                ADMIN_VENDOR_ID,
                CONTROLLER_NODE_ID,
            )
            .map(|f| f.fab_idx())
    })?;

    let mut commissioner_buf = [0u8; MAX_CERT_TLV_LEN];
    let mut commissioner = Commissioner::new(
        matter,
        crypto,
        ctrl_fab_idx,
        &mut noc_generator,
        &mut commissioner_buf,
    );
    let opts = CommissionOptions {
        allow_test_attestation: true,
        ..CommissionOptions::default()
    };
    let sock_of = |addr: Address| match addr {
        Address::Udp(SocketAddr::V6(sock)) | Address::Tcp(SocketAddr::V6(sock)) => sock,
        _ => panic!("expected an IPv6 device address"),
    };
    let mdns_table = [(NODE_ID_C, sock_of(addr_c)), (NODE_ID_S, sock_of(addr_s))];
    let mdns = stub_mdns_resolver(matter, &mdns_table);
    let commission = async {
        for (addr, node_id, tag) in [
            (addr_c, NODE_ID_C, "client-C"),
            (addr_s, NODE_ID_S, "sensor-S"),
        ] {
            let result = commissioner
                .commission(addr, TEST_PASSCODE, &opts, node_id, VALID_FOREVER, &())
                .await?;
            commissioner.complete_via_case(&result, &()).await?;
            info!(
                "Commissioned {tag} as node 0x{:016x}",
                result.device_node_id
            );
        }
        Ok::<_, Error>(())
    };
    match select(pin!(commission), pin!(mdns)).await {
        Either::First(r) => r?,
        Either::Second(_) => unreachable!("the stub resolver never returns"),
    }
    Ok(ctrl_fab_idx)
}

/// S's ACL: the commissioner's admin entry, and View for C (a read and a subscription need no
/// more), whole node.
async fn write_sensor_acl<C: Crypto>(
    matter: &Matter<'_>,
    crypto: &C,
    fab_idx: NonZeroU8,
) -> Result<(), Error> {
    let exchange = Exchange::initiate(matter, crypto, fab_idx, NODE_ID_S).await?;
    let handle = exchange
        .write_with(None, |builder| {
            let entries = builder.write_requests()?;
            let acl = entries.access_control_write().acl(0)?;
            let acl = acl
                .push()?
                .privilege(Some(AccessControlEntryPrivilegeEnum::Administer))?
                .auth_mode(Some(AccessControlEntryAuthModeEnum::CASE))?
                .subjects()?
                .some()?
                .non_null()?
                .push(&CONTROLLER_NODE_ID)?
                .end()?
                .targets()?
                .some()?
                .null()?
                .auxiliary_type(None)?
                .fabric_index(None)?
                .end()?;
            let acl = acl
                .push()?
                .privilege(Some(AccessControlEntryPrivilegeEnum::View))?
                .auth_mode(Some(AccessControlEntryAuthModeEnum::CASE))?
                .subjects()?
                .some()?
                .non_null()?
                .push(&NODE_ID_C)?
                .end()?
                .targets()?
                .some()?
                .null()?
                .auxiliary_type(None)?
                .fabric_index(None)?
                .end()?;
            acl.end()?.end()?.end()?.end()
        })
        .await?;
    for status in handle.response()?.write_responses.iter() {
        assert_eq!(
            status?.status.status,
            IMStatusCode::Success,
            "ACL write on S failed"
        );
    }
    Ok(())
}

/// C's binding: its EP 1 to S's EP 1, the TemperatureMeasurement cluster.
async fn write_client_binding<C: Crypto>(
    matter: &Matter<'_>,
    crypto: &C,
    fab_idx: NonZeroU8,
) -> Result<(), Error> {
    let exchange = Exchange::initiate(matter, crypto, fab_idx, NODE_ID_C).await?;
    let handle = exchange
        .write_with(None, |builder| {
            let entries = builder.write_requests()?;
            let bindings = entries.binding_write().binding(ROOM_AC_ENDPOINT)?;
            let bindings = bindings
                .push()?
                .node(Some(NODE_ID_S))?
                .group(None)?
                .endpoint(Some(SENSOR_ENDPOINT))?
                .cluster(Some(TEMP_MEAS_CLUSTER.id))?
                .fabric_index(None)?
                .end()?;
            bindings.end()?.end()?.end()?.end()
        })
        .await?;
    for status in handle.response()?.write_responses.iter() {
        assert_eq!(
            status?.status.status,
            IMStatusCode::Success,
            "Binding write on C failed"
        );
    }
    Ok(())
}

fn device_bind_addr(port: u16) -> std::net::SocketAddr {
    std::net::SocketAddr::V6(std::net::SocketAddrV6::new(
        std::net::Ipv6Addr::UNSPECIFIED,
        port,
        0,
        0,
    ))
}

fn device_addr(port: u16) -> Result<Address, Error> {
    let ipv4 = find_host_ipv4()?;
    Ok(Address::Udp(SocketAddr::V6(SocketAddrV6::new(
        ipv4.to_ipv6_mapped(),
        port,
        0,
        0,
    ))))
}

fn find_host_ipv4() -> Result<std::net::Ipv4Addr, Error> {
    use nix::net::if_::InterfaceFlags;
    nix::ifaddrs::getifaddrs()
        .unwrap()
        .filter(|ia| {
            ia.flags.contains(InterfaceFlags::IFF_UP)
                && ia
                    .flags
                    .intersects(InterfaceFlags::IFF_BROADCAST | InterfaceFlags::IFF_MULTICAST)
                && !ia
                    .flags
                    .intersects(InterfaceFlags::IFF_LOOPBACK | InterfaceFlags::IFF_POINTOPOINT)
        })
        .find_map(|ia| {
            ia.address
                .and_then(|addr| addr.as_sockaddr_in().map(|addr| addr.ip()))
        })
        .ok_or_else(|| rs_matter::error::ErrorCode::NoNetworkInterface.into())
}
