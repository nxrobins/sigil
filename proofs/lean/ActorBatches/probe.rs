// Appended to the pinned ActorTransfer probe after its boot helper.
fn main() {
    assert_eq!(usize::BITS, 64);
    let image = include_bytes!("transfer.wasm");
    verify("transfer.sigil", include_str!("transfer.sigil"), image);
    verify(
        "extra.sigil",
        include_str!("extra.sigil"),
        include_bytes!("extra.wasm"),
    );
    let mut h = RuntimeHost::new(11);
    let mut clients = [0_u64; 4];
    for line in include_str!("plans.tsv").lines() {
        let parts: Vec<u64> = line.split('\t').map(|v| v.parse().unwrap()).collect();
        let [op, id, index, x, y] = parts[..] else {
            panic!("shape")
        };
        let mut base = h.audit_log().total_recorded();
        let mut attempted = 0;
        let mut processed = 0;
        let tag = match op {
            0 => {
                boot(&mut h, image);
                clients.fill(0);
                base = 10;
                0
            }
            1 => {
                let next = &mut clients[id as usize];
                assert_eq!(*next, index);
                *next += 1;
                h.enqueue_message(packet(x, y)).unwrap();
                1
            }
            2 => {
                let start = h.pending_messages();
                let answer = h.drain_messages(x as usize);
                attempted = start.checked_sub(h.pending_messages()).unwrap();
                match answer {
                    Ok(n) => {
                        assert_eq!(n, attempted);
                        processed = n;
                        2
                    }
                    Err(RuntimeError::Wasm { message })
                        if message.contains("wasm function 10") && message.contains("0x328") =>
                    {
                        3
                    }
                    Err(RuntimeError::FuelExhausted { actor_id: WORKER }) => 4,
                    other => panic!("unexpected result {other:?}"),
                }
            }
            _ => panic!("plan"),
        };
        let (balance, resets) = inspect(&h);
        let log = h.audit_log();
        assert_eq!(log.dropped(), 0);
        let mut row = vec![
            tag,
            balance,
            h.pending_messages() as u64,
            log.total_recorded(),
            resets as u64,
            attempted as u64,
            processed as u64,
        ];
        for (i, e) in log.events().iter().enumerate().skip(base as usize) {
            assert_eq!(e.sequence, i as u64);
            row.push(match &e.kind {
                v if *v == tick(None, true) => 1,
                v if *v == tick(Some(MAIN), false) => 2,
                v if *v == tick(None, false) => 3,
                AuditEventKind::ActorRestarted {
                    actor_id: WORKER,
                    restart_count,
                } => 3 + u64::from(*restart_count),
                other => panic!("event {other:?}"),
            });
        }
        println!("{row:?}");
    }
    // Cross the audit retention threshold while keeping the service alive.
    boot(&mut h, image);
    for n in [65535, 65536] {
        for _ in 0..n {
            h.enqueue_message(packet(4, 0)).unwrap();
        }
        assert_eq!(
            h.enqueue_message(packet(4, 0)),
            Err(RuntimeError::QueueFull { receiver: WORKER })
        );
        assert_eq!(h.drain_messages(usize::MAX), Ok(65536));
        assert_eq!(inspect(&h), (4, 0));
        assert_eq!(h.pending_messages(), 0);
    }
    let log = h.audit_log();
    assert_eq!((log.total_recorded(), log.dropped()), (262153, 100001));
    assert_eq!(log.len(), 162152);
    for (i, e) in log.events().iter().enumerate() {
        let seq = 100001 + i as u64;
        assert_eq!(e.sequence, seq);
        assert_eq!(e.kind, tick(None, (131081..196617).contains(&seq)));
    }
}
