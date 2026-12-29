//! Totality and fail-closed checks for the Wasm host-import boundary.

use std::collections::BTreeSet;

use sigil_abi::RuntimeTypeSpec;
use sigil_runtime::grants::IoGrants;
use sigil_runtime::{
    RuntimeActorSpec, RuntimeHandlerSpec, RuntimeHost, RuntimeImportSpec, RuntimeModuleSpec,
};

const EPHEMERAL_SOURCE: &str = include_str!("../src/ephemeral.rs");
const RUNTIME_SOURCE: &str = include_str!("../src/runtime.rs");

#[derive(Clone, Copy)]
struct ImportContract {
    module: &'static str,
    name: &'static str,
    params: &'static str,
    result: &'static str,
}

const ACTOR_IMPORTS: &[ImportContract] = &[
    ImportContract {
        module: "sigil",
        name: "fuel_decrement",
        params: "i32",
        result: "",
    },
    ImportContract {
        module: "sigil",
        name: "send",
        params: "i32 i32 i32 i32",
        result: "",
    },
    ImportContract {
        module: "sigil",
        name: "ask",
        params: "i32 i32 i32 i32 i64",
        result: "i64",
    },
    ImportContract {
        module: "sigil",
        name: "spawn",
        params: "i32 i32 i32 i32 i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "alloc",
        params: "i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "alloc_persistent",
        params: "i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_restrict",
        params: "i32 i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_split",
        params: "i32 i64",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_mint",
        params: "",
        result: "i32",
    },
];

const FORGE_SIGIL_IMPORTS: &[ImportContract] = &[
    ImportContract {
        module: "sigil",
        name: "fuel_decrement",
        params: "i32",
        result: "",
    },
    ImportContract {
        module: "sigil",
        name: "fuel_exhausted",
        params: "",
        result: "",
    },
    ImportContract {
        module: "sigil",
        name: "alloc",
        params: "i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "send",
        params: "i32 i32 i32 i32",
        result: "",
    },
    ImportContract {
        module: "sigil",
        name: "ask",
        params: "i32 i32 i32 i32 i64",
        result: "i64",
    },
    ImportContract {
        module: "sigil",
        name: "spawn",
        params: "i32 i32 i32 i32 i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_restrict",
        params: "i32 i32",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_split",
        params: "i32 i64",
        result: "i32",
    },
    ImportContract {
        module: "sigil",
        name: "cap_mint",
        params: "",
        result: "i32",
    },
];

const FORGE_FFI_IMPORTS: &[ImportContract] = &[
    ImportContract {
        module: "ffi",
        name: "http_get",
        params: "i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "http_post",
        params: "i32 i32 i32 i32",
        result: "i64",
    },
    // Outbound POST with caller-supplied request headers (agent-framework
    // arc): url ptr/len, body ptr/len, header-blob ptr/len.
    ImportContract {
        module: "ffi",
        name: "http_post_hdrs",
        params: "i32 i32 i32 i32 i32 i32",
        result: "i64",
    },
    // Same shape, but the header blob may carry `{{secret:NAME}}` placeholders
    // the host substitutes from a `SecretGrant` before sending.
    ImportContract {
        module: "ffi",
        name: "http_post_secret",
        params: "i32 i32 i32 i32 i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "fs_read",
        params: "i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "fs_list",
        params: "i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "fs_write",
        params: "i32 i32 i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "crypto_sha256",
        params: "i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "crypto_sha512",
        params: "i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "time_now",
        params: "",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "random_bytes",
        params: "i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "kv_get",
        params: "i32 i32 i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "kv_put",
        params: "i32 i32 i32 i32 i32 i32",
        result: "i64",
    },
    ImportContract {
        module: "ffi",
        name: "kv_delete",
        params: "i32 i32 i32 i32",
        result: "i64",
    },
];

const SOLVER_FFI_IMPORT: ImportContract = ImportContract {
    module: "ffi",
    name: "z3_check",
    params: "i32 i32",
    result: "i64",
};

fn region<'a>(src: &'a str, start: &str, end: &str) -> &'a str {
    let (_, tail) = src
        .split_once(start)
        .unwrap_or_else(|| panic!("source contract lost start marker {start:?}"));
    tail.split_once(end)
        .unwrap_or_else(|| panic!("source contract lost end marker {end:?}"))
        .0
}

fn literal_func_wraps(src: &str) -> BTreeSet<(String, String)> {
    src.split(".func_wrap(")
        .skip(1)
        .map(|tail| {
            let mut quoted = tail.split('"');
            let _ = quoted.next();
            let module = quoted.next().expect("func_wrap module must be a literal");
            let _ = quoted.next();
            let name = quoted.next().expect("func_wrap name must be a literal");
            (module.to_owned(), name.to_owned())
        })
        .collect()
}

fn names(contracts: &[ImportContract]) -> BTreeSet<(String, String)> {
    contracts
        .iter()
        .map(|contract| (contract.module.to_owned(), contract.name.to_owned()))
        .collect()
}

fn import_declarations(contracts: &[ImportContract]) -> String {
    contracts
        .iter()
        .enumerate()
        .map(|(index, contract)| {
            let result = if contract.result.is_empty() {
                String::new()
            } else {
                format!("(result {})", contract.result)
            };
            format!(
                "(import \"{}\" \"{}\" (func $i{index} (param {}) {result}))",
                contract.module, contract.name, contract.params
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn forge_wat(contracts: &[ImportContract]) -> Vec<u8> {
    wat::parse_str(format!(
        r#"(module
  {}
  (memory (export "memory") 1)
  (global (export "BUMP_PTR") (mut i32) (i32.const 1024))
  (func (export "tool__tool_main") (param i64 i64) (result i64) (i64.const 0)))"#,
        import_declarations(contracts)
    ))
    .expect("forge import-contract WAT parses")
}

fn actor_wat(contracts: &[ImportContract]) -> Vec<u8> {
    wat::parse_str(format!(
        r#"(module
  {}
  (memory (export "memory") 1)
  (func (export "Main__Start") (param i32) (result i64) (i64.const 0)))"#,
        import_declarations(contracts)
    ))
    .expect("actor import-contract WAT parses")
}

fn actor_spec() -> RuntimeModuleSpec {
    RuntimeModuleSpec {
        module_name: "import_contract".to_owned(),
        fuel_budget: 4096,
        imports: RuntimeImportSpec::phase_one(),
        actors: vec![RuntimeActorSpec {
            name: "Main".to_owned(),
            actor_type_id: 0,
            is_entry: true,
            init_export: None,
            init_params: vec![],
            handlers: vec![RuntimeHandlerSpec {
                name: "Start".to_owned(),
                handler_id: 0,
                export_name: "Main__Start".to_owned(),
                params: vec![],
                ret: RuntimeTypeSpec::I64,
            }],
            state_layout: vec![],
            state_size: 0,
            init_replay_safe: false,
        }],
    }
}

#[test]
fn host_import_manifests_are_total_over_linker_registrations() {
    let sigil_region = region(
        EPHEMERAL_SOURCE,
        "fn link_sigil_imports(",
        "fn link_ffi_imports(",
    );
    assert_eq!(
        literal_func_wraps(sigil_region),
        names(FORGE_SIGIL_IMPORTS),
        "every forge `sigil` registration must be classified"
    );

    let ffi_region = region(
        EPHEMERAL_SOURCE,
        "fn link_ffi_imports(",
        "const MAX_RANDOM_BYTES",
    );
    let mut expected_ffi = names(FORGE_FFI_IMPORTS);
    expected_ffi.insert((
        SOLVER_FFI_IMPORT.module.to_owned(),
        SOLVER_FFI_IMPORT.name.to_owned(),
    ));
    assert_eq!(
        literal_func_wraps(ffi_region),
        expected_ffi,
        "every forge `ffi` registration, including feature-gated ones, must be classified"
    );

    let actor_region = region(
        RUNTIME_SOURCE,
        "fn instantiate_runtime(",
        "fn collect_runtime_exports(",
    );
    assert_eq!(
        actor_region.matches(".func_wrap(").count(),
        ACTOR_IMPORTS.len(),
        "every actor linker registration must have one manifest row"
    );
    let fields: BTreeSet<&str> = actor_region
        .match_indices("&module_spec.imports.")
        .map(|(offset, marker)| {
            actor_region[offset + marker.len()..]
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()
                .unwrap_or_default()
        })
        .filter(|field| *field != "module")
        .collect();
    let expected_fields: BTreeSet<&str> = ACTOR_IMPORTS.iter().map(|row| row.name).collect();
    assert_eq!(
        fields, expected_fields,
        "actor import fields drifted from the manifest"
    );
}

#[test]
fn declared_host_imports_really_link_and_unknown_imports_fail_closed() {
    sigil_runtime::execute_ephemeral(
        &forge_wat(FORGE_SIGIL_IMPORTS),
        b"",
        4096,
        &IoGrants::none(),
    )
    .expect("all declared forge `sigil` imports must link");
    sigil_runtime::execute_ephemeral(&forge_wat(FORGE_FFI_IMPORTS), b"", 4096, &IoGrants::none())
        .expect("all unconditional forge `ffi` imports must link");

    let spec = actor_spec();
    RuntimeHost::new(spec.fuel_budget)
        .bootstrap(&spec, &actor_wat(ACTOR_IMPORTS))
        .expect("all declared actor imports must link");

    let unknown = [ImportContract {
        module: "sigil",
        name: "unclassified_import",
        params: "",
        result: "",
    }];
    assert!(
        sigil_runtime::execute_ephemeral(&forge_wat(&unknown), b"", 4096, &IoGrants::none(),)
            .is_err(),
        "an unknown forge import must fail at instantiation"
    );
    assert!(
        RuntimeHost::new(spec.fuel_budget)
            .bootstrap(&spec, &actor_wat(&unknown))
            .is_err(),
        "an unknown actor import must fail at instantiation"
    );

    let actor_only = [*ACTOR_IMPORTS
        .iter()
        .find(|row| row.name == "alloc_persistent")
        .expect("actor manifest has alloc_persistent")];
    assert!(
        sigil_runtime::execute_ephemeral(&forge_wat(&actor_only), b"", 4096, &IoGrants::none(),)
            .is_err(),
        "an actor-only import must not silently appear in the forge"
    );
}

#[test]
fn compiler_import_layout_matches_the_independent_host_contracts() {
    // Read the actual modules without instantiating them. This checks both
    // rings and the optional trailing import against the independent ABI.
    let engine = wasmtime::Engine::default();
    let check = |bytes: &[u8], host: &[ImportContract], expected: &[&str]| {
        let module = wasmtime::Module::new(&engine, bytes).expect("valid compiled module");
        let mut names = Vec::new();
        for import in module.imports() {
            let row = host
                .iter()
                .find(|row| row.name == import.name())
                .expect("known import");
            assert_eq!(row.module, import.module());
            let wasmtime::ExternType::Func(signature) = import.ty() else {
                panic!("non-function import");
            };
            let params = signature
                .params()
                .map(|t| t.to_string())
                .collect::<Vec<_>>();
            let results = signature
                .results()
                .map(|t| t.to_string())
                .collect::<Vec<_>>();
            assert_eq!(params.join(" "), row.params, "{} parameters", row.name);
            assert_eq!(results.join(" "), row.result, "{} results", row.name);
            names.push(row.name);
        }
        assert_eq!(names, expected);
    };

    let rings = sigil_compiler::compile_module(include_str!(
        "../../../tests/compile/ring_outer_pure.sigil"
    ))
    .expect("pure outer example");
    let mut full = vec![
        "fuel_decrement",
        "send",
        "ask",
        "spawn",
        "alloc",
        "cap_restrict",
        "cap_split",
        "cap_mint",
    ];
    check(&rings.wasm_inner, ACTOR_IMPORTS, &full);
    check(
        rings.wasm_outer.as_deref().expect("outer ring"),
        FORGE_SIGIL_IMPORTS,
        &["fuel_decrement", "alloc"],
    );

    let persistent = sigil_compiler::compile_module(
        r#"module sigil;
cap type Fuel {}
entry actor Main {
    state { fuel: Fuel }
    on Start() -> i64 {
        let w = spawn::<Acc>(fuel);
        w.send(Push(10));
        return 0;
    }
}
actor Acc {
    state { mut v: Vec<i64> }
    init(f: Fuel) { let tmp: Vec<i64> = Vec::new(); v = tmp; }
    on Push(x: i64) { let n: i64 = v.push(x); }
}
"#,
    )
    .expect("handler with persistent growth");
    full.push("alloc_persistent");
    check(&persistent.wasm_inner, ACTOR_IMPORTS, &full);
}

#[test]
fn malformed_guest_slices_preserve_each_imports_error_precedence() {
    // No grants are provided. HTTP must authorize the URL before reading the
    // body. KV validates all three byte slices before checking the namespace.
    for (name, args, code) in [
        ("http_post", &[0, 18, -1, 8][..], 403),
        ("http_post_secret", &[0, 18, -1, 8, -1, -1], 403),
        ("kv_put", &[0, 1, 1, 1, -1, 8], 400),
        ("kv_put", &[0, 1, 1, 1, 1, i32::MAX], 413),
        ("kv_get", &[0, 1, 1, 1], 403),
        ("fs_write", &[0, 1, -1, 1], 400),
        ("crypto_sha256", &[65535, 2], 400),
        ("crypto_sha512", &[-1, i32::MAX], 400),
        ("random_bytes", &[-1], 403),
    ] {
        let import = FORGE_FFI_IMPORTS
            .iter()
            .find(|row| row.name == name)
            .unwrap();
        let args = args
            .iter()
            .map(|arg| format!("(i32.const {arg})"))
            .collect::<Vec<_>>()
            .join(" ");
        let module = wat::parse_str(format!(
            r#"(module
            {}
            (memory (export "memory") 1)
            (global (export "BUMP_PTR") (mut i32) (i32.const 1024))
            (data (i32.const 0) "https://denied.org")
            (func (export "tool__tool_main") (param i64 i64) (result i64) (call $i0 {})))"#,
            import_declarations(&[*import]),
            args
        ))
        .unwrap();
        let err =
            sigil_runtime::execute_ephemeral(&module, b"", 4096, &IoGrants::none()).unwrap_err();
        assert!(
            err.to_string()
                .contains(&format!("tool returned error ({code})")),
            "{name} {args} got {err}"
        );
    }
}
