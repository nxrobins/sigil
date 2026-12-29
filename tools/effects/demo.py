"""Run the SIGIL permission demo with the local solver build and synthetic data."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / "target/release" / ("sigil.exe" if sys.platform == "win32" else "sigil")
TOOL = "tools/task036_csv_header.sigil"


def run(*args: str | Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [CLI, *args], cwd=ROOT, capture_output=True, text=True, check=False
    )


def main() -> None:
    if (
        not CLI.is_file()
        or not json.loads(run("--version", "--json").stdout)["data"]["solver"]
    ):
        raise SystemExit(
            "Build from the repo root with cargo build --locked --release -p sigil --bin sigil --features solver"
        )
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        inbox, other = base / "inbox", base / "other"
        inbox.mkdir()
        other.mkdir()
        csv = inbox / "items.csv"
        csv.write_bytes(b"id,name,qty\n1,apple,3\n")
        cert = base / "tool.json"
        check = run("check", TOOL, "--cert", cert)
        if check.returncode:
            raise SystemExit(check.stderr or check.stdout)
        effects = json.loads(cert.read_text())["effects_required"]
        print(f"{TOOL}  |  {', '.join(effects)}")
        if set(effects) & {"FsIO", "NetIO"} != {"FsIO"}:
            raise SystemExit(
                "Unexpected file or network effects. Review the demo before presenting."
            )

        # Cert validation compares effect categories. The host checks the actual path.
        cases = [
            ("No grant", [], "R816", "FsIO"),
            ("Unrelated directory", ["--fs", other], "R803", "403"),
            ("Input directory", ["--fs", inbox], None, "id,name,qty"),
            (
                "Extra network grant",
                ["--fs", inbox, "--net", "example.invalid"],
                "R816",
                "NetIO",
            ),
            ("Parent directory", ["--fs", base], None, "id,name,qty"),
        ]
        for label, grants, code, expected in cases:
            attempt = run(
                "forge", TOOL, "--cert", cert, "--input", csv, *grants, "--json"
            )
            result = json.loads(attempt.stdout)
            if code:
                errors = result.get("diagnostics", [])
                ok = (
                    attempt.returncode == 1
                    and result["status"] == "error"
                    and [d["code"] for d in errors] == [code]
                    and expected in errors[0]["message"]
                )
            else:
                ok = (
                    attempt.returncode == 0
                    and result["status"] == "ok"
                    and result["data"]["output_text"] == expected
                )
            if not ok:
                raise SystemExit(
                    f"Unexpected result for {label}\n{attempt.stdout}{attempt.stderr}"
                )
            print(f"{label:22}  {code or 'OK':5}  {expected}")


if __name__ == "__main__":
    main()
