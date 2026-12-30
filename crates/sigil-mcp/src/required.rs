//! Fixed Public tool namespace for an operator-pinned MCP process.
use super::{
    Frame, Isolated, Request, RpcError, ceiling, error_response, handle_initialize, isolate,
    ok_response, read_frame, worker, write_response,
};
use serde::Deserialize;
use serde_json::{Value, json};
use sigil_runtime::{
    IoGrants,
    ephemeral::pilot::companion::required::{Required, RequiredCall, Route},
};
use std::{io, path::Path};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    jsonrpc: String,
    id: Value,
    method: String,
    params: Params,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    name: String,
    arguments: Arguments,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Arguments {
    source: String,
    input: String,
    fuel: u64,
}

fn invalid() -> RpcError {
    RpcError::invalid_params("rejected")
}

// The signed worker has its own fixed resource profile. Never silently
// substitute it for limits or an I/O policy selected for ordinary MCP.
fn check_settings(is_set: impl Fn(&str) -> bool) -> anyhow::Result<()> {
    for key in [
        ceiling::CEILING_ENV,
        ceiling::CALLER_GRANTS_ENV,
        worker::TIME_LIMIT_ENV,
        worker::HEAP_LIMIT_ENV,
    ] {
        if is_set(key) {
            anyhow::bail!("refusing to start: {key} is incompatible with the functional pilot");
        }
    }
    Ok(())
}

fn dispatch(
    tool: &RequiredCall,
    method: &str,
    params: &Value,
    bytes: &[u8],
) -> Result<Value, RpcError> {
    let name = "sigil_forge";
    match method {
        "initialize" => Ok(handle_initialize()),
        "shutdown" => Ok(Value::Null),
        "tools/list" => Ok(json!({"tools":[{
            "name":name,"description":"Invoke the installed Public research tool with its exact signed source.",
            "inputSchema":{"type":"object","additionalProperties":false,
              "required":["source","input","fuel"],
              "properties":{"source":{"type":"string"},"input":{"type":"string"},"fuel":{"type":"integer","minimum":0}}}
        }]})),
        "tools/call" => {
            if !params.is_object() || !params.get("arguments").is_some_and(Value::is_object) {
                return Err(invalid());
            }
            // Decode the original frame. Value would erase duplicate keys.
            let c: Call = serde_json::from_slice(bytes).map_err(|_| invalid())?;
            if c.jsonrpc != "2.0"
                || c.method != method
                || c.params.name != name
                || !(c.id.is_string() || c.id.is_number())
            {
                return Err(invalid());
            }
            let a = c.params.arguments;
            let result = tool
                .execute(
                    Some(&a.source),
                    a.input.as_bytes(),
                    a.fuel,
                    &IoGrants::none(),
                )
                .map_err(|r| RpcError::invalid_params(r.code()))?;
            let text = String::from_utf8(result.output).map_err(|_| invalid())?;
            let reply = json!({"schema_version":2,"status":"ok","command":"forge",
                "data":{"fuel_consumed":result.fuel_consumed,"output_bytes":text.len(),"output_text":text}});
            Ok(json!({"content":[{"type":"text","text":reply.to_string()}],"isError":false}))
        }
        _ => Err(RpcError::invalid_params("unsupported")),
    }
}

pub(super) fn serve(path: &Path) -> anyhow::Result<()> {
    check_settings(|key| std::env::var_os(key).is_some())?;
    let tool = Required::open(path, Route::Mcp).map_err(|r| anyhow::anyhow!(r.code()))?;
    eprintln!("sigil-mcp: signed Public pilot, isolated worker, no grants");
    let mut reader = io::stdin().lock();
    let mut writer = io::stdout().lock();
    loop {
        let frame = read_frame(&mut reader, 512 << 10)?;
        let bytes = match frame {
            Frame::Eof => return Ok(()),
            Frame::Line(b) => b,
            Frame::TooLarge => {
                write_response(&mut writer, &error_response(Value::Null, invalid()))?;
                continue;
            }
        };
        let Ok(req) = serde_json::from_slice::<Request>(&bytes) else {
            write_response(&mut writer, &error_response(Value::Null, invalid()))?;
            continue;
        };
        let Some(id) = req.id else { continue };
        // Contain handler failures as in ordinary MCP. Keep diagnostic
        // details private and never retry in another execution mode.
        let call = tool.calls();
        let response = match isolate(|| dispatch(call, &req.method, &req.params, &bytes)) {
            Isolated::Returned(Ok(reply)) => ok_response(id, reply),
            Isolated::Returned(Err(err)) => error_response(id, err),
            Isolated::Panicked(_) | Isolated::NotStarted(_) => {
                error_response(id, RpcError::internal_error("assumptions_unmet"))
            }
        };
        write_response(&mut writer, &response)?;
        if req.method == "shutdown" {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_mode_refuses_ordinary_policy_and_limit_overrides() {
        check_settings(|_| false).expect("default worker limits");
        for key in [
            "SIGIL_MCP_GRANT_CEILING",
            "SIGIL_MCP_ALLOW_CALLER_GRANTS",
            "SIGIL_MCP_TIME_LIMIT_SECS",
            "SIGIL_MCP_HEAP_LIMIT_MIB",
        ] {
            let err = check_settings(|name| name == key).unwrap_err();
            assert!(err.to_string().contains(key));
        }
    }

    #[test]
    fn required_forge_never_accepts_grants_or_a_caller_selected_profile() {
        let mut args = json!({"source":"tool", "input":"", "fuel":0});
        assert!(serde_json::from_value::<Arguments>(args.clone()).is_ok());
        for field in [
            "grants",
            "host_profile",
            "worker",
            "policy",
            "key",
            "certificate",
        ] {
            args[field] = json!({});
            assert!(serde_json::from_value::<Arguments>(args.clone()).is_err());
            args.as_object_mut()
                .expect("fixture is an object")
                .remove(field);
        }
        let duplicate = br#"{"source":"tool","input":"","fuel":1,"fuel":0}"#;
        assert!(serde_json::from_slice::<Arguments>(duplicate).is_err());
    }
}
