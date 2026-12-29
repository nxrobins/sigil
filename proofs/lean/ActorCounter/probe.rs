//! Differential test of the resident host. No tool execution or extra grants.
use sigil_abi::{RuntimeStateFieldSpec, RuntimeTypeSpec::I64};
use sigil_runtime::{
    ActorId, ActorInstance, AuditEventKind, CapabilityId, Message, RuntimeActorSpec, RuntimeError,
    RuntimeHandlerSpec, RuntimeHost, RuntimeImportSpec, RuntimeModuleSpec, SupervisionStrategy,
    WasmParamKind,
};
use std::collections::VecDeque;

const ID: ActorId = ActorId(1);
const TICK: u32 = 635662282;

fn spec() -> RuntimeModuleSpec {
    RuntimeModuleSpec {
        module_name: "sigil".into(),
        fuel_budget: 136,
        imports: RuntimeImportSpec::phase_one(),
        actors: vec![RuntimeActorSpec {
            name: "Main".into(),
            actor_type_id: 2876357,
            is_entry: true,
            init_export: None,
            init_params: vec![],
            init_replay_safe: false,
            handlers: vec![RuntimeHandlerSpec {
                name: "Tick".into(),
                handler_id: TICK,
                export_name: "Main__Tick".into(),
                params: vec![I64, I64],
                ret: I64,
            }],
            state_layout: vec![RuntimeStateFieldSpec {
                name: "count".into(),
                offset: 0,
                ty: I64,
            }],
            state_size: 8,
        }],
    }
}

fn source(file: &str, src: &str, image: &[u8]) {
    let c = sigil_compiler::compile_named_module(file, src).expect("reviewed actor");
    assert!(c.capability_report.solver_verified);
    assert_eq!(c.formal_security_report.model_version, 9);
    assert_eq!(c.wasm_inner, image);
    assert!(c.wasm_outer.is_none() && c.effects_required.is_empty());
    assert_eq!(c.fuel_plan.inserted_sites, 1);
    assert!(!c.fuel_plan.is_workload_ceiling);
    assert_eq!(c.runtime_module, spec());
    assert!(sigil_compiler::compile_tool(src).is_err());
}

fn boot(host: &mut RuntimeHost, budget: u64, wasm: &[u8]) {
    let mut profile = spec();
    profile.fuel_budget = budget;
    let r = host.bootstrap(&profile, wasm).expect("bootstrap");
    assert_eq!(r.entry_actor, Some(ID));
    assert_eq!(r.queued_messages, 0);
    assert_eq!(host.pending_messages(), 0);
    assert_eq!(
        host.export_param_kinds("Main__Tick"),
        Some(vec![
            WasmParamKind::I32,
            WasmParamKind::I64,
            WasmParamKind::I64
        ])
    );
    assert!(host.export_param_kinds("tool__tool_main").is_none());
    let audit = host.audit_log();
    let rows = audit.events();
    assert_eq!(rows.len(), 2);
    assert_eq!(
        rows[0].kind,
        AuditEventKind::ModuleLoaded {
            module: "sigil".into(),
            wasm_bytes: 417,
            export_count: 1
        }
    );
    assert_eq!(
        rows[1].kind,
        AuditEventKind::ActorSpawned {
            actor_id: ID,
            actor_type: "Main".into(),
            parent: None
        }
    );
    assert_eq!((rows[0].sequence, rows[1].sequence), (0, 1));
}

fn inspect(h: &RuntimeHost, b: u64) -> u64 {
    let actors = h.actors();
    assert_eq!(actors.len(), 1);
    let balance = actors[&ID].fuel_remaining();
    let mut expected = ActorInstance::new("Main", b, SupervisionStrategy::Stop);
    expected.own_capability(CapabilityId(0));
    expected
        .consume_fuel(b.checked_sub(balance).expect("inflated fuel"))
        .expect("budget");
    assert_eq!(actors[&ID], expected);
    assert_eq!(h.capability_table().len(), 1);
    assert_eq!(h.capability_table().fuel_units(CapabilityId(0)), Ok(b));
    assert_eq!(h.persistent_bytes(ID), Some(8));
    balance
}

fn packet(dst: u64, flags: u64, len: u64, x: u64, y: u64) -> Message {
    let mut m = Message::system(
        ActorId(dst),
        if flags & 2 == 0 { "Tick" } else { "other" },
        if flags < 4 { TICK } else { 0 },
    );
    if flags & 1 != 0 {
        m.sender = Some(ActorId(9));
    }
    m.payload = [x.to_le_bytes(), y.to_le_bytes()].concat();
    m.payload.resize(usize::try_from(len).expect("length"), 0);
    m
}

fn pull(h: &mut RuntimeHost, queue: &mut VecDeque<Message>) -> (u64, Option<AuditEventKind>) {
    let out = h.drain_messages(1);
    let Some(m) = queue.pop_front() else {
        assert_eq!(out, Ok(0));
        return (4, None);
    };
    match out {
        Ok(1) => (
            9,
            Some(AuditEventKind::MessageDelivered {
                sender: m.sender,
                receiver: ID,
                handler: m.handler,
            }),
        ),
        Err(RuntimeError::UnknownHandler {
            actor,
            handler_id: 0,
        }) if actor == "Main" && m.handler_id == 0 => (5, None),
        Err(RuntimeError::Wasm { message }) if m.payload.len() != 16 => {
            assert_eq!(
                message,
                format!(
                    "handler `Tick` expected 16 payload byte(s), found {}",
                    m.payload.len()
                )
            );
            (6, None)
        }
        Err(RuntimeError::Wasm { message })
            if message.contains("0x14d") && message.contains("wasm function 8") =>
        {
            (7, None)
        }
        Err(RuntimeError::FuelExhausted { actor_id: ID }) => (8, None),
        _ => panic!("unclassified delivery {out:?}"),
    }
}

fn pressure(h: &mut RuntimeHost, wasm: &[u8]) {
    boot(h, 136, wasm);
    let m = packet(1, 0, 16, 0, 0);
    for _ in 0..65536 {
        h.enqueue_message(m.clone()).expect("offer");
    }
    assert_eq!(
        h.enqueue_message(m.clone()),
        Err(RuntimeError::QueueFull { receiver: ID })
    );
    assert_eq!(
        h.enqueue_message(packet(0, 0, 16, 0, 0)),
        Err(RuntimeError::UnknownActor(ActorId(0)))
    );
    assert_eq!(h.audit_log().total_recorded(), 65538);
    assert_eq!(h.drain_messages(0), Ok(0));
    assert_eq!(h.drain_messages(65536), Ok(65536));
    assert_eq!(h.pending_messages(), 0);
    for _ in 0..34464 {
        h.enqueue_message(m.clone()).expect("reused slot");
        assert_eq!(h.drain_messages(1), Ok(1));
    }
    let log = h.audit_log();
    assert_eq!(
        (log.total_recorded(), log.dropped(), log.len()),
        (200002, 100001, 100001)
    );
    for (i, e) in log.events().iter().enumerate() {
        let n = i as u64 + 100001;
        assert_eq!(e.sequence, n);
        let sent = n >= 131074 && n % 2 == 0;
        assert_eq!(
            e.kind,
            if sent {
                AuditEventKind::MessageEnqueued {
                    sender: None,
                    receiver: ID,
                    handler: "Tick".into(),
                }
            } else {
                AuditEventKind::MessageDelivered {
                    sender: None,
                    receiver: ID,
                    handler: "Tick".into(),
                }
            }
        );
    }
    assert_eq!(inspect(h, 136), 135);
}

fn main() {
    let single = include_bytes!("counter.wasm");
    let double = include_bytes!("double.wasm");
    source("counter.sigil", include_str!("counter.sigil"), single);
    source("double.sigil", include_str!("double.sigil"), double);
    // A budget of zero falls back to the host default, also zero here.
    let mut h = RuntimeHost::new(0);
    let mut budget = 0;
    let mut total = 0;
    let mut queue = VecDeque::new();
    for line in include_str!("plans.tsv").lines() {
        let [op, dst, flags, n, x, y]: [u64; 6] = line
            .split('\t')
            .map(|v| v.parse().expect("number"))
            .collect::<Vec<_>>()
            .try_into()
            .expect("fields");
        assert!(flags <= 7 && n <= 19);
        let (code, event) = match op {
            0 => {
                assert!(dst <= 136);
                boot(&mut h, dst, single);
                queue.clear();
                budget = dst;
                total = 2;
                (0, None)
            }
            1 => {
                let m = packet(dst, flags, n, x, y);
                match h.enqueue_message(m.clone()) {
                    Ok(()) => {
                        queue.push_back(m.clone());
                        (
                            1,
                            Some(AuditEventKind::MessageEnqueued {
                                sender: m.sender,
                                receiver: ID,
                                handler: m.handler,
                            }),
                        )
                    }
                    Err(RuntimeError::UnknownActor(a)) if a == m.receiver && a != ID => (2, None),
                    Err(RuntimeError::QueueFull { receiver: ID }) => (3, None),
                    _ => panic!("unexpected rejection"),
                }
            }
            2 => pull(&mut h, &mut queue),
            _ => panic!("unknown action"),
        };
        let audit = h.audit_log();
        if let Some(expected) = event {
            let last = audit.events().last().expect("missing audit");
            assert_eq!((last.sequence, &last.kind), (total, &expected));
            total += 1;
        }
        assert_eq!((audit.total_recorded(), audit.dropped()), (total, 0));
        assert_eq!(h.pending_messages(), queue.len());
        println!(
            "{:?}",
            [code, inspect(&h, budget), queue.len() as u64, total]
        );
    }
    pressure(&mut h, single);
    // Same security checks and interface, different committed value.
    for (wasm, expected) in [(single, 1), (double, 2)] {
        boot(&mut h, 136, wasm);
        for (x, y) in [(0, 1), (expected, 0), (3 - expected, 0), (expected, 0)] {
            h.enqueue_message(packet(1, 0, 16, x, y)).expect("enqueue");
        }
        assert!(
            matches!(h.drain_messages(4),Err(RuntimeError::Wasm{message}) if message.contains("0x14d"))
        );
        assert_eq!(
            (h.pending_messages(), h.audit_log().total_recorded()),
            (1, 8)
        );
        assert_eq!(h.drain_messages(1), Ok(1));
    }
}
