//! One installed Public MCP tool. No discovery of other routes or grants.

use super::{
    AssumptionsUnmet, Deserialize, Frame, INPUT, IoGrants, Path, Refusal, Rejected, Required,
    Result, Route, SOURCE, Unsupported, Value, emit, frame, io, json,
};

const SETTINGS: [&str; 4] = [
    "SIGIL_MCP_GRANT_CEILING",
    "SIGIL_MCP_ALLOW_CALLER_GRANTS",
    "SIGIL_MCP_TIME_LIMIT_SECS",
    "SIGIL_MCP_HEAP_LIMIT_MIB",
];

fn settings(is_set: impl Fn(&str) -> bool) -> Result<()> {
    // The protected profile cannot silently replace other operator controls.
    if SETTINGS.iter().any(|name| is_set(name)) {
        return Err(Unsupported);
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request<T> {
    jsonrpc: String,
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: T,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    name: String,
    arguments: Arguments,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Arguments {
    source: String,
    input: String,
    fuel: u64,
}

const TOOL: &str = "sigil_forge";

// Decode both the envelope and the typed call using the wire bytes. Decoding
// through Value alone would silently accept duplicate object keys.
fn arguments(request: &Request<Value>, bytes: &[u8]) -> Result<Arguments> {
    if !request.params.is_object()
        || !request
            .params
            .get("arguments")
            .is_some_and(Value::is_object)
    {
        return Err(Rejected);
    }
    let call: Request<Params> = serde_json::from_slice(bytes).map_err(|_| Rejected)?;
    let args = call.params.arguments;
    if call.params.name != TOOL || args.source.len() > SOURCE || args.input.len() > INPUT {
        return Err(Rejected);
    }
    Ok(args)
}

fn parse(bytes: &[u8]) -> Result<Request<Value>> {
    if bytes.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err(Rejected);
    }
    let request: Request<Value> = serde_json::from_slice(bytes).map_err(|_| Rejected)?;
    if request.jsonrpc != "2.0"
        || request.id.as_ref().is_some_and(|id| {
            !id.is_i64() && !id.is_u64() && !id.as_str().is_some_and(|s| s.len() <= 1024)
        })
    {
        return Err(Rejected);
    }
    Ok(request)
}

fn dispatch(owner: &Required, request: &Request<Value>, bytes: &[u8]) -> Result<Value> {
    match request.method.as_str() {
        "initialize" => Ok(json!({
            "protocolVersion":"2024-11-05", "capabilities":{"tools":{}},
            "serverInfo":{"name":"sigil-protected","version":"1"}
        })),
        "shutdown" => Ok(Value::Null),
        "tools/list" => Ok(json!({"tools":[{
            "name":TOOL,"description":"Invoke the installed Public contract with its exact source.",
            "inputSchema":{"type":"object","additionalProperties":false,
              "required":["source","input","fuel"],"properties":{
                "source":{"type":"string"},"input":{"type":"string"},
                "fuel":{"type":"integer","minimum":0}}}
        }]})),
        "tools/call" => {
            let args = arguments(request, bytes)?;
            let result = owner.calls().execute(
                Some(&args.source),
                args.input.as_bytes(),
                args.fuel,
                &IoGrants::none(),
            )?;
            let text = String::from_utf8(result.output).map_err(|_| Rejected)?;
            let reply = json!({"schema_version":2,"status":"ok","command":"forge",
                "data":{"fuel_consumed":result.fuel_consumed,"output_bytes":text.len(),"output_text":text}});
            Ok(json!({"content":[{"type":"text","text":reply.to_string()}],"isError":false}))
        }
        _ => Err(Unsupported),
    }
}

fn error(id: &Value, reason: Refusal) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":-32602,"message":reason.code()}})
}

pub(super) fn serve(config: &Path) -> Result<()> {
    settings(|key| std::env::var_os(key).is_some())?;
    let owner = Required::open(config, Route::Mcp)?;
    let mut reader = io::stdin().lock();
    loop {
        let bytes = match frame(&mut reader).map_err(|_| AssumptionsUnmet)? {
            Frame::Eof => return Ok(()),
            Frame::Line(bytes) => bytes,
            Frame::TooLarge => {
                emit(&error(&Value::Null, Rejected))?;
                continue;
            }
        };
        let Ok(request) = parse(&bytes) else {
            emit(&error(&Value::Null, Rejected))?;
            continue;
        };
        let Some(id) = &request.id else { continue };
        let response = match dispatch(&owner, &request, &bytes) {
            Ok(result) => json!({"jsonrpc":"2.0","id":id,"result":result}),
            Err(reason) => error(id, reason),
        };
        emit(&response)?;
        if request.method == "shutdown" {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn settings_are_not_overridden() {
        assert!(settings(|_| false).is_ok());
        for name in SETTINGS {
            assert!(settings(|key| name == key).is_err());
        }
    }

    #[test]
    fn call_requires_exact_schema() {
        let valid = r#"{"jsonrpc":"2.0","method":"tools/call","id":1,"params":{"name":"sigil_forge","arguments":{"source":"tool","input":"x","fuel":2}}}"#;
        let decode = |s: &str| parse(s.as_bytes()).and_then(|req| arguments(&req, s.as_bytes()));
        assert_eq!(decode(valid).unwrap().input, "x");
        for invalid in [
            valid.replace("sigil_forge", "sigil_check"),
            valid.replace("\"id\":1", "\"id\":1,\"id\":2"),
            valid.replace("\"fuel\":2", "\"fuel\":2,\"fue\\u006c\":1"),
            valid.replace("\"fuel\":2", "\"fuel\":2,\"grants\":[]"),
            valid.replace("\"params\":", "\"profile\":{},\"params\":"),
            valid.replace(
                r#"{"source":"tool","input":"x","fuel":2}"#,
                r#"["tool","x",2]"#,
            ),
            valid.replace("\"fuel\":2", "\"fuel\":2.0"),
        ] {
            assert!(decode(&invalid).is_err(), "{invalid}");
        }
    }
}
