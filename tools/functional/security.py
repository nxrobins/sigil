"""Run the independent security regression lane and record the exact tests run."""

import argparse
import json
import os
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

SUITES = {
    "compiler": (
        "sigil-compiler",
        "--test formal_security --test formal_flow_instantiation "
        "--test formal_v9_declarations --test taint_call_boundaries --test taint_constant_time "
        "--test taint_ct_audit --test refinement_cross_module_parity --test cap_aggregate_smuggle "
        "--test ring_cap_aggregate_smuggle --test actor_state_cap_borrow --test effect_handlers",
    ),
    "host": (
        "sigil-runtime",
        "--test claims_ledger --test host_profile_binding --test runtime_import_contract",
    ),
    "certificates": ("sigil", "--bin sigil -- cert_gate::"),
    "selfhost": ("sigil-runtime", "--test air_differential -- byte_equality"),
    "resources": ("sigil-runtime", "--test forge_resource_bounds"),
    "entry_runtime": (
        "sigil-runtime",
        "--lib -- --exact "
        "ephemeral::tests::entry_capability_parameters_need_grants_and_receive_inert_handles "
        "grants::entry_caps_tests::entry_caps_are_matched_by_type_name_in_both_directions "
        "grants::entry_caps_tests::a_type_taken_twice_needs_one_grant",
    ),
    "entry_cli": (
        "sigil",
        "--test json_output -- --exact "
        "forge_refuses_an_entry_capability_nobody_granted "
        "forge_runs_an_entry_whose_capabilities_the_host_granted "
        "forge_refuses_a_grant_the_entry_does_not_take "
        "check_json_reports_the_entry_capabilities "
        "check_refuses_a_tool_main_the_forge_cannot_call "
        "forge_gates_the_capability_types_of_the_entry_not_of_a_decoy "
        "forge_refuses_an_entry_declared_above_public "
        "forge_refuses_a_grant_root_that_does_not_resolve",
    ),
    "mcp_ceiling": (
        "sigil-mcp",
        "--test protocol -- --exact "
        "a_server_without_a_ceiling_runs_a_tool_and_grants_nothing "
        "a_ceiling_grants_what_is_within_it_and_refuses_the_rest "
        "a_grant_policy_the_server_cannot_honour_stops_it_starting "
        "a_ceiling_file_rewritten_after_the_server_started_widens_nothing",
    ),
}


def run(out, suite, capture, pilot):
    package, flags = SUITES[suite]
    features = "solver"
    if pilot:
        features += (
            ","
            + {
                "sigil-compiler": "functional-capture",
                "sigil-runtime": "functional-pilot",
                "sigil": "functional-pilot",
                "sigil-mcp": "functional-pilot",
            }[package]
        )
    elif capture:
        features += (
            ",functional-capture"
            if package == "sigil-compiler"
            else ",sigil-compiler/functional-capture"
        )
    cmd = [
        "cargo",
        "test",
        "--locked",
        "--release",
        "-p",
        package,
        "--features",
        features,
        *flags.split(),
        *(["--"] if "--" not in flags.split() else []),
        "--test-threads=1",
    ]
    start = time.monotonic()
    with (out / f"{suite}.log").open("w") as log:
        proc = subprocess.run(
            cmd,
            stdout=log,
            stderr=subprocess.STDOUT,
            timeout=2400,
            env={**os.environ, "SIGIL_Z3_CACHE_VERIFY": "always"},
        )
    text = (out / f"{suite}.log").read_text()
    cases = re.findall(r"^test (\S+) \.\.\. (ok|FAILED|ignored)\b", text, re.M)
    counts = re.findall(r"test result: ok\. (\d+) passed", text)
    manifest = json.loads(Path("docs/formal/functional/security.json").read_text())
    require_cases = sorted(map(tuple, manifest[suite]))
    expected = max(1, flags.split().count("--test"))
    ok = (
        sorted(cases) == require_cases
        and proc.returncode == 0
        and len(counts) == expected
        and all(int(n) for n in counts)
        and sum(map(int, counts)) == sum(state == "ok" for _, state in cases)
    )
    report = {
        "command": cmd,
        "exit": proc.returncode,
        "cases": sorted(cases),
        "ok": ok,
        "seconds": time.monotonic() - start,
        "cumulative_peak_rss_bytes": resource.getrusage(
            resource.RUSAGE_CHILDREN
        ).ru_maxrss
        * (1 if sys.platform == "darwin" else 1024),
    }
    (out / f"{suite}.json").write_text(json.dumps(report, indent=2) + "\n")
    print(suite, len(cases), "ok" if ok else "FAILED", flush=True)
    if not ok:
        print("changed cases", set(cases) ^ set(require_cases))
        print(text[-1800:])
    return ok


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--pilot", action="store_true", help="include the opt-in launcher"
    )
    mode.add_argument(
        "--capture", action="store_true", help="enable compiler artifact capture"
    )
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    output = args.output
    output.mkdir(parents=True, exist_ok=False)
    manifest = json.loads(Path("docs/formal/functional/security.json").read_text())
    if manifest.keys() != SUITES.keys():
        raise SystemExit("security suite inventory changed")
    results = [run(output, key, args.capture, args.pilot) for key in SUITES]
    sys.exit(0 if all(results) else 1)
