//! Negotiated, bounded HTTP execution. The compiler owns the only input
//! stream. Workers receive a verified module and request-local execution state.
use super::*;
use sigil_compiler::{CompileError, CompileResult};
use std::cell::RefCell;
use std::collections::{HashSet, VecDeque};
use std::sync::{Mutex, mpsc};
use std::time::Duration;

const MAX_SLOTS: u64 = 16;
const CACHE_SIZE: usize = 8;

struct Entry {
    source: String,
    context: CompilerContext,
    result: Arc<CompileResult>,
}

thread_local! {
    // No disk artifacts, execution results, inputs, or grants. Only cache
    // locally solver-verified code. The R817 check still runs on hits.
    static CACHE: RefCell<VecDeque<Entry>> = const { RefCell::new(VecDeque::new()) };
}

pub(super) fn compile(
    source: &str,
    context: &CompilerContext,
) -> Result<Arc<CompileResult>, CompileError> {
    CACHE.with_borrow_mut(|entries| {
        if let Some(entry) = entries
            .iter()
            .find(|e| e.source == source && &e.context == context)
        {
            return Ok(Arc::clone(&entry.result));
        }
        let result = Arc::new(compile_tool_with_limits_and_context(
            source,
            &CompileLimits::default(),
            context,
        )?);
        if result.solver_verified && result.wasm.len() <= 1024 * 1024 {
            if entries.len() == CACHE_SIZE {
                entries.pop_front();
            }
            entries.push_back(Entry {
                source: source.to_owned(),
                context: context.clone(),
                result: Arc::clone(&result),
            });
        }
        Ok(result)
    })
}

pub(super) fn eligible(args: &ForgeArgs) -> bool {
    args.host_profile.as_deref() == Some("ephemeral")
        && args.grants.as_ref().is_some_and(|g| {
            matches!(g.http_timeout_ms, Some(1..=60_000))
                && g.net.len() == 1
                && g.fs.is_empty()
                && g.fs_write.is_empty()
                && g.kv.is_empty()
                && g.kv_write.is_empty()
                && g.random.is_empty()
                && g.time.is_empty()
        })
}

type Task = (u64, Box<ForgeJob>);

pub(super) struct Workers {
    pub slots: usize,
    send: mpsc::SyncSender<Task>,
    active: Arc<Mutex<HashSet<u64>>>,
}

impl Workers {
    pub fn start(params: &Value) -> Result<Self, RpcError> {
        let slots = params["slots"]
            .as_u64()
            .filter(|n| (1..=MAX_SLOTS).contains(n))
            .ok_or_else(|| RpcError::invalid_params("expected 1..=16 IO slots"))?
            as usize;
        let (send, recv) = mpsc::sync_channel::<Task>(slots);
        let recv = Arc::new(Mutex::new(recv));
        let active = Arc::new(Mutex::new(HashSet::new()));
        for _ in 0..slots {
            let recv = Arc::clone(&recv);
            let active = Arc::clone(&active);
            let http = sigil_runtime::ephemeral::HttpWorker::new()
                .map_err(|_| RpcError::internal_error("could not start HTTP worker"))?;
            std::thread::Builder::new()
                .name("sigil-forge-io".to_owned())
                .spawn(move || {
                    http.install();
                    loop {
                        let next = recv.lock().expect("receiver").recv();
                        let Ok((id, job)) = next else { break };
                        let result = std::panic::catch_unwind(|| run(*job))
                            .unwrap_or_else(|_| Err(RpcError::internal_error("IO worker failed")));
                        let response = match result {
                            Ok(text) => ok_response(json!(id), Value::String(text)),
                            Err(e) => error_response(json!(id), e),
                        };
                        active.lock().expect("active").remove(&id);
                        if write_response(&mut io::stdout().lock(), &response).is_err() {
                            std::process::exit(1);
                        }
                    }
                })
                .map_err(|_| RpcError::internal_error("could not start IO worker"))?;
        }
        Ok(Self {
            slots,
            send,
            active,
        })
    }

    pub fn submit(
        &self,
        id: &Value,
        params: &Value,
        context: &CompilerContext,
    ) -> Result<Option<String>, RpcError> {
        let id = id
            .as_u64()
            .ok_or_else(|| RpcError::invalid_params("expected an integer id"))?;
        let job = match prepare_forge(params, context, true)? {
            Prepared::Refused(text) => return Ok(Some(text)),
            Prepared::Ready(job) => job,
        };
        let mut active = self.active.lock().expect("active");
        if active.len() >= self.slots || !active.insert(id) {
            return Err(RpcError::invalid_params("no free IO slot or duplicate id"));
        }
        if self.send.try_send((id, job)).is_err() {
            active.remove(&id);
            return Err(RpcError::internal_error("IO workers unavailable"));
        }
        Ok(None)
    }
}

fn run(job: ForgeJob) -> Result<String, RpcError> {
    let limit = Duration::from_millis(job.grants.http_timeout_ms.expect("validated budget"));
    let end = job.start + limit;
    if Instant::now() >= end {
        return Err(RpcError::internal_error(
            "IO deadline expired before execution",
        ));
    }
    sigil_runtime::ephemeral::with_http_deadline(end, || execute_job(job))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unbounded_and_mixed_requests() {
        let base = json!({"source":"", "host_profile":"ephemeral",
            "grants":{"net":["example.invalid"], "http_timeout_ms":100}});
        let accepted = |v: Value| eligible(&serde_json::from_value(v).unwrap());
        assert!(accepted(base.clone()));
        for field in ["fs", "fs_write", "kv", "kv_write", "time", "random"] {
            let mut args = base.clone();
            args["grants"][field] = json!(["x"]);
            assert!(!accepted(args));
        }
        for budget in [Value::Null, json!(0), json!(60001)] {
            let mut args = base.clone();
            args["grants"]["http_timeout_ms"] = budget;
            assert!(!accepted(args));
        }
        for count in [0u64, 17, u64::MAX] {
            assert!(Workers::start(&json!({"slots":count})).is_err());
        }
    }

    #[test]
    fn cache_binds_context_and_only_keeps_verified_artifacts() {
        let src =
            "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }";
        let default = CompilerContext::default();
        let explicit = CompilerContext::with_host_profile(sigil_runtime::ephemeral_host_profile());
        let first = compile(src, &default).unwrap();
        let next = compile(src, &default).unwrap();
        assert_eq!(Arc::ptr_eq(&first, &next), first.solver_verified);
        assert!(!Arc::ptr_eq(&first, &compile(src, &explicit).unwrap()));
        assert!(!Arc::ptr_eq(
            &first,
            &compile(&format!("{src} "), &default).unwrap()
        ));
        assert!(compile("invalid", &default).is_err());
    }
}
