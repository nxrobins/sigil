//! Offline differential test of the compiled pair, including handle retention.
use sigil_abi::{
    RuntimeStateFieldSpec,
    RuntimeTypeSpec::{Cap, I64},
};
use sigil_runtime::{
    ActorId, ActorInstance, AuditEventKind, CapabilityId, Message, RuntimeActorSpec, RuntimeError,
    RuntimeHandlerSpec, RuntimeHost, RuntimeImportSpec, RuntimeModuleSpec, SupervisionStrategy,
    WasmParamKind,
};

const MAIN: ActorId = ActorId(1);
const WORKER: ActorId = ActorId(2);
const TICK: u32 = 519326623;
const START: u32 = 3796193677;

fn spec() -> RuntimeModuleSpec {
    RuntimeModuleSpec {
        module_name: "sigil".into(),
        fuel_budget: 192,
        imports: RuntimeImportSpec::phase_one(),
        actors: vec![
            RuntimeActorSpec {
                name: "Main".into(),
                actor_type_id: 2876357,
                is_entry: true,
                init_export: None,
                init_params: vec![],
                init_replay_safe: false,
                handlers: vec![RuntimeHandlerSpec {
                    name: "Start".into(),
                    handler_id: START,
                    export_name: "Main__Start".into(),
                    params: vec![],
                    ret: I64,
                }],
                state_layout: vec![RuntimeStateFieldSpec {
                    name: "fuel".into(),
                    offset: 0,
                    ty: Cap("Fuel".into()),
                }],
                state_size: 8,
            },
            RuntimeActorSpec {
                name: "Worker".into(),
                actor_type_id: 3540633210,
                is_entry: false,
                init_export: Some("Worker__init".into()),
                init_params: vec![Cap("Fuel".into())],
                init_replay_safe: true,
                handlers: vec![RuntimeHandlerSpec {
                    name: "Tick".into(),
                    handler_id: TICK,
                    export_name: "Worker__Tick".into(),
                    params: vec![I64, I64],
                    ret: I64,
                }],
                state_layout: vec![RuntimeStateFieldSpec {
                    name: "count".into(),
                    offset: 0,
                    ty: I64,
                }],
                state_size: 8,
            },
        ],
    }
}
fn verify(file: &str, src: &str, image: &[u8]) {
    let c = sigil_compiler::compile_named_module(file, src).expect("compiler");
    assert!(c.capability_report.solver_verified);
    assert_eq!(c.formal_security_report.model_version, 9);
    assert!(c.effects_required.is_empty() && c.wasm_outer.is_none());
    assert_eq!(c.wasm_inner, image);
    assert_eq!(c.fuel_plan.inserted_sites, 5);
    assert!(!c.fuel_plan.is_workload_ceiling);
    assert_eq!(c.runtime_module, spec());
    assert!(sigil_compiler::compile_tool(src).is_err());
}
fn tick(sender: Option<ActorId>, queue: bool) -> AuditEventKind {
    if queue {
        AuditEventKind::MessageEnqueued {
            sender,
            receiver: WORKER,
            handler: "Tick".into(),
        }
    } else {
        AuditEventKind::MessageDelivered {
            sender,
            receiver: WORKER,
            handler: "Tick".into(),
        }
    }
}
fn packet(x: u64, y: u64) -> Message {
    let mut m = Message::system(WORKER, "Tick", TICK);
    m.payload = [x.to_le_bytes(), y.to_le_bytes()].concat();
    m
}
fn inspect(h: &RuntimeHost) -> (u64, u32) {
    let actors = h.actors();
    assert_eq!(actors.len(), 2);
    let mut parent = ActorInstance::new("Main", 192, SupervisionStrategy::Stop);
    parent.own_capability(CapabilityId(0));
    parent.consume_fuel(7).unwrap();
    assert_eq!(actors[&MAIN], parent);
    let child = &actors[&WORKER];
    let n = child.restart_count();
    let b = child.fuel_remaining();
    assert!(n <= 2 && b <= 5);
    let mut expected = ActorInstance::new(
        "Worker",
        5,
        SupervisionStrategy::Restart { max_restarts: 2 },
    );
    expected.own_capability(CapabilityId(1));
    expected.record_init_caps(vec![], CapabilityId(1));
    expected.consume_fuel(5 - b).unwrap();
    for _ in 0..n {
        expected.increment_restart_count();
    }
    assert_eq!(*child, expected);
    assert_eq!(h.persistent_bytes(MAIN), Some(8));
    assert_eq!(h.persistent_bytes(WORKER), Some(8));
    let table = h.capability_table();
    assert_eq!(table.len(), 2);
    assert_eq!(table.fuel_units(CapabilityId(0)), Ok(187));
    assert_eq!(table.fuel_units(CapabilityId(1)), Ok(5));
    (b, n)
}
fn boot(h: &mut RuntimeHost, wasm: &[u8]) {
    use AuditEventKind::*;
    use WasmParamKind::{I32, I64};
    let boot = h.bootstrap(&spec(), wasm).unwrap();
    assert_eq!((boot.entry_actor, boot.queued_messages), (Some(MAIN), 1));
    assert_eq!(h.actors().len(), 1);
    assert_eq!(h.capability_table().len(), 1);
    assert_eq!(h.capability_table().fuel_units(CapabilityId(0)), Ok(192));
    assert_eq!(h.export_param_kinds("Main__Start"), Some(vec![I32]));
    assert_eq!(h.export_param_kinds("Worker__init"), Some(vec![I32, I32]));
    assert_eq!(
        h.export_param_kinds("Worker__Tick"),
        Some(vec![I32, I64, I64])
    );
    assert!(h.export_param_kinds("tool__tool_main").is_none());
    assert_eq!(h.drain_messages(1), Ok(1));
    assert_eq!(inspect(h), (0, 0));
    assert_eq!(h.pending_messages(), 1);
    let expected = [
        ModuleLoaded {
            module: "sigil".into(),
            wasm_bytes: 892,
            export_count: 3,
        },
        ActorSpawned {
            actor_id: MAIN,
            actor_type: "Main".into(),
            parent: None,
        },
        MessageEnqueued {
            sender: None,
            receiver: MAIN,
            handler: "Start".into(),
        },
        ActorSpawned {
            actor_id: WORKER,
            actor_type: "Worker".into(),
            parent: Some(MAIN),
        },
        tick(Some(MAIN), true),
        tick(Some(MAIN), true),
        tick(Some(MAIN), false),
        tick(Some(MAIN), true),
        tick(Some(MAIN), false),
        MessageDelivered {
            sender: None,
            receiver: MAIN,
            handler: "Start".into(),
        },
    ];
    let log = h.audit_log();
    assert_eq!(log.len(), expected.len());
    for (i, v) in log.events().iter().enumerate() {
        assert_eq!((v.sequence, &v.kind), (i as u64, &expected[i]));
    }
}
fn main() {
    let good = include_bytes!("transfer.wasm");
    let extra = include_bytes!("extra.wasm");
    let src = include_str!("transfer.sigil");
    verify("transfer.sigil", src, good);
    verify("extra.sigil", include_str!("extra.sigil"), extra);
    let mut h = RuntimeHost::new(11);
    let mut pending = 0;
    let mut total = 0;
    let mut sent = false;
    for line in include_str!("plans.tsv").lines() {
        let mut fields = line.split('\t').map(|f| f.parse::<u64>().unwrap());
        let (op, x, y) = (
            fields.next().unwrap(),
            fields.next().unwrap(),
            fields.next().unwrap(),
        );
        assert!(fields.next().is_none());
        let (tag, event) = match op {
            0 => {
                boot(&mut h, good);
                pending = 1;
                total = 10;
                sent = true;
                (0, None)
            }
            1 => {
                h.enqueue_message(packet(x, y)).unwrap();
                pending += 1;
                (1, Some(tick(None, true)))
            }
            2 if pending == 0 => {
                assert_eq!(h.drain_messages(1), Ok(0));
                (3, None)
            }
            2 => {
                let prev = inspect(&h).1;
                let sender = sent.then_some(MAIN);
                sent = false;
                pending -= 1;
                match h.drain_messages(1) {
                    Ok(1) if inspect(&h).1 == prev => (8, Some(tick(sender, false))),
                    Ok(1) if prev < 2 && inspect(&h).1 == prev + 1 => (
                        4,
                        Some(AuditEventKind::ActorRestarted {
                            actor_id: WORKER,
                            restart_count: prev + 1,
                        }),
                    ),
                    Err(RuntimeError::Wasm { message })
                        if prev == 2
                            && message.contains("wasm function 10")
                            && message.contains("0x328") =>
                    {
                        (6, None)
                    }
                    Err(RuntimeError::FuelExhausted { actor_id: WORKER }) if prev == 2 => (7, None),
                    other => panic!("unexpected result {other:?}"),
                }
            }
            _ => panic!("plan"),
        };
        let log = h.audit_log();
        if let Some(kind) = event {
            let v = log.events().last().unwrap();
            assert_eq!((v.sequence, &v.kind), (total, &kind));
            total += 1;
        }
        assert_eq!((log.total_recorded(), log.dropped()), (total, 0));
        assert_eq!(h.pending_messages(), pending);
        let (b, r) = inspect(&h);
        println!("{:?}", [tag, b, pending as u64, total, r as u64]);
    }
    // Matching certificates, different deferred result and observable restart.
    for (image, restarts) in [(good, 0), (extra, 1)] {
        boot(&mut h, image);
        h.enqueue_message(packet(4, 0)).unwrap();
        assert_eq!(h.drain_messages(2), Ok(2));
        assert_eq!(inspect(&h).1, restarts);
    }
    // A smaller grant exhausts during the second synchronous ask. No
    // top-level Worker recovery runs, and the queued send remains pending.
    let short = sigil_compiler::compile_module(&src.replace("split(5)", "split(4)")).unwrap();
    assert!(short.capability_report.solver_verified);
    assert_eq!(short.runtime_module, spec());
    h.bootstrap(&short.runtime_module, &short.wasm_inner)
        .unwrap();
    let fail = h.drain_messages(1);
    assert!(
        matches!(fail, Err(RuntimeError::FuelExhausted { actor_id: WORKER })),
        "{fail:?}"
    );
    assert_eq!(h.actors()[&WORKER].fuel_remaining(), 0);
    assert_eq!(h.actors()[&WORKER].restart_count(), 0);
    assert_eq!(h.pending_messages(), 1);
    assert_eq!(h.audit_log().total_recorded(), 8);
    assert_eq!(h.drain_messages(1), Ok(1));
    assert_eq!(h.actors()[&WORKER].fuel_remaining(), 2);
    // One deferred send plus 65,535 external packets. The full offer
    // records no phantom audit. The first pump frees exactly one slot.
    boot(&mut h, good);
    for _ in 1..65536 {
        h.enqueue_message(packet(4, 0)).unwrap();
    }
    assert_eq!(
        h.enqueue_message(packet(4, 0)),
        Err(RuntimeError::QueueFull { receiver: WORKER })
    );
    assert_eq!(h.audit_log().total_recorded(), 65545);
    assert_eq!(h.drain_messages(1), Ok(1));
    h.enqueue_message(packet(4, 0)).unwrap();
    assert_eq!(h.drain_messages(65536), Ok(65536));
    assert_eq!(inspect(&h), (4, 0));
    assert_eq!(h.pending_messages(), 0);
}
