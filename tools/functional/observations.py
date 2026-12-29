"""Rebuild the offline M3 observers. Their projections grant no execution authority."""

import base64
import json
import lzma
import re
import subprocess
import tempfile
from pathlib import Path

import model
from baseline import digest, require

# The historical comparisons use only this header and the original replay
# digests. Never execute a saved observer or replace any bytes of the fresh files.
PREVIOUS = b"sha256:c95f2362739f8193ee32ce4d2ced88b7d5e44cbe3f848f14fc0fa27e77614a7d"
SOURCES = "6a783689cc0caa2343babe5c11c13b4a4b4663c6909ad43b70510f59e3814a69"
FAMILIES = {
    "BufferCore": ("reverse", "upper", "sort"),
    "Codec": ("encode", "stream_encode", "decode", "stream_decode"),
    "Expressions": ("interpret", "compile"),
    "RecursiveCalls": ("parity",),
    "Fallible": ("pair",),
}

# T, D, and one row per function for each of A0, A1 and A2.
LENGTHS = {
    "reverse": (72, 72, 118, 118, 123),
    "upper": (115, 115, 190, 190, 195),
    "sort": (361, 361, 738, 738, 758),
    "encode": (1505, 1505, 179, 957, 179, 957, 179, 1007),
    "stream_encode": (763, 763, 155, 435, 155, 435, 155, 455),
    "decode": (1214, 1214, 287, 942, 287, 942, 287, 967),
    "stream_decode": (972, 972, 275, 573, 275, 573, 275, 583),
    "interpret": (1598, 1598, 1164, 1164, 1199),
    "compile": (1703, 1703, 1787, 1787, 1802),
    "parity": (88, 88, 59, 59, 78, 59, 59, 78, 64, 64, 83),
    "pair": (167, 167, 356, 404, 412),
}
CAPTURES = {
    "reverse": "119651618bdf6be65193335fbaa647136709db9fee581c6498bbdc01cf3f5402",
    "upper": "39026a7a0a0817965b91a321e29f73b78c6548793ee94486363ca69b6b3118b1",
    "sort": "b6d753a496de382c7a4cf8b1c3ebb9c6da63f1e72f1668a6e6c65d58ca9b5845",
    "encode": "928da90121952aeaec2e0309ac9188adb2d12b82fb0d44be940d8c73942210ea",
    "stream_encode": "c727e0ab8eb336cbf912d7c5f60b92e42419346c98e4ddb90b989b3973e4d8e3",
    "decode": "9e3a39b5677e9b0072e9766bd611a03c1229c56e87984b643e8fa0db780d20af",
    "stream_decode": "23d0313b1141771af04979d2b7d9a0838693e416838b054d84d483f1b22294a1",
    "interpret": "0662eac32ce2f0097e3c58aab21cce49af9230b2c0c50606a9098e6187fa85d5",
    "compile": "7d12e5dd55d1435026f09aef7cc253f952e457356304e824f1a07d142b2fd58f",
    "parity": "03ec2ca919e405f07b5541c977394265b1808f8a28a36ac5637f5944f3b523db",
    "pair": "40e098535a0940d3b1a2125960ac057f5fa465dd914bfb8f3e21a8afee19d481",
}
# Two families prepend T and D to an earlier AIR-only record. Retain both pins.
LOWER = {
    "reverse": "20719942b697b9135b9dd01f2f6feb49ae4751ea6f38d74a5ec9bac594647dac",
    "upper": "298102dae201a34f373b0f999043340cc97e5dc62345d02c330f988e3e4a771b",
    "sort": "8060f5a42b82b1ee3c5c82582a936a70586145e7de697328c6c2fa7b66e0471a",
    "interpret": "6bfd24cbede0621034fbc60e0474be0327d50b7ca846c4b4f17a7439011ca137",
    "compile": "3a94c2385d3b8ab5a94192fa2f00591d212e21ae89c6dee655f8a18f74f1301f",
}


def decode(name, data, compiler):
    """Check the fresh bytes and return (projection rows, CSIR v9, inner Wasm) per subject."""
    require(name in CAPTURES, "invalid capture")
    return _decode(name, data, compiler, CAPTURES[name])


def historical_pair(current):
    """Retain the two pre-LT-01 failures as separate, non-executable proof inputs."""
    src = model.LEAN / "ResultLowering/fixtures/PreLT01.b64.in"
    with src.open("rb") as file:
        raw = file.read(65537)
    require(
        digest(raw)
        == "57c3875ec04c26cc1b470f158132f00f639702f594b9fe88ba403c0aa39ffd10",
        "historical pair encoding",
    )
    compressed = base64.b64decode(b"".join(raw.splitlines()), validate=True)
    decoder = lzma.LZMADecompressor(memlimit=64 << 20)
    data = decoder.decompress(compressed, max_length=1 << 20)
    require(decoder.eof and not decoder.unused_data, "historical pair framing")
    old = _decode(
        "pair",
        data,
        "sha256:69b2cc76e97c4339fff6edd0eca54dfc80a2b751e3086d768d426323fd52b665",
        "a2e37a3e788cce97dbc8e6299974dedde655eceae16e0142341b3c97b54086a7",
    )
    for (before, v9, wasm), (after, current_v9, current_wasm) in zip(
        old, current, strict=True
    ):
        # The historical typed theorem still matches both current typed rows.
        # Its negative lowering result applies only to the old AIR and guest.
        require(
            before[:2] == after[:2]
            and all(a != b for a, b in zip(before[2:], after[2:], strict=True))
            and v9 != current_v9
            and wasm != current_wasm,
            "Result lowering comparison",
        )
    return old


def _decode(name, data, compiler, expected):
    require(0 < len(data) <= 1 << 20, "invalid capture")
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", compiler), "compiler identity")
    prefix = 2 if name in LOWER else 0
    *typed, header, body = data.split(b"\n", prefix + 1)
    require(header == compiler.encode("ascii"), f"{name} compiler drift")
    historical = PREVIOUS + b"\n" + body
    if prefix:
        require(digest(historical) == LOWER[name], f"{name} AIR capture drift")
        historical = b"\n".join([*typed, historical])
    require(digest(historical) == expected, f"{name} capture drift")

    sizes = LENGTHS[name]
    subjects = []
    for label in (b"tool.sigil ", b"<inline> ") if name == "pair" else (b"",):
        fingerprint, *raw, body = body.split(b"\n", 1 + len(sizes) - prefix)
        rows = []
        for line, count in zip([*typed, *raw], sizes, strict=True):
            require(len(line) <= 22 * count, f"{name} row size")
            words = json.loads(line)
            require(
                type(words) is list
                and len(words) == count
                and all(type(x) is int and 0 <= x < 2**64 for x in words),
                f"{name} invalid projection",
            )
            rows.append(words)
        require(rows[0] == rows[1], f"{name} desugaring changed")
        width = (len(rows) - 2) // 3
        if name == "pair":
            require(len(set(raw[2:])) == 3, "expected three distinct AIR stages")
        else:
            require(
                rows[2 : 2 + width] == rows[2 + width : 2 + 2 * width], "AIR changed"
            )
        frames = []
        for _ in range(2):
            size = int.from_bytes(body[:4], "little")
            require(0 < size <= len(body) - 4, f"{name} frame length")
            frames.append(body[4 : 4 + size])
            body = body[4 + size :]
        csir, wasm = frames
        require(
            fingerprint == label + digest(csir).encode(), f"{name} CSIR fingerprint"
        )
        require(wasm.startswith(b"\0asm"), f"{name} Wasm")
        subjects.append((rows, csir, wasm))
    require(not body, f"{name} trailing data")
    if name == "pair":
        require(
            all(a != b for a, b in zip(*subjects, strict=True)), "merged identities"
        )
    return subjects


def sources(work):
    """Check the exact files that rustc and the offline observers will read."""
    paths = [
        model.HOST,
        Path("tools/task002_reverse.sigil"),
        Path("tools/task004_uppercase.sigil"),
        Path("tools/task012_sort_bytes.sigil"),
        Path("tools/task017_base64.sigil"),
        *(model.LEAN / family / "observe.rs" for family in FAMILIES),
        *(
            model.LEAN / family / "typed.rs"
            for family in ("BufferTyped", "Codec", "ExpressionTyped")
        ),
        *(model.LEAN / "Codec" / f"{name}.sigil" for name in FAMILIES["Codec"][1:]),
        *(
            model.LEAN / "Expressions" / f"{name}.sigil"
            for name in FAMILIES["Expressions"]
        ),
        model.LEAN / "RecursiveCalls/parity.sigil",
        model.LEAN / "Fallible/pair.sigil",
    ]
    manifest = []
    for path in sorted(paths):
        data = path.read_bytes()
        manifest.append(f"{digest(data)}  {path.as_posix()}\n")
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    require(
        digest("".join(manifest).encode()) == SOURCES, "unreviewed M3 observer sources"
    )


def libraries():
    # Link only the compiler and bridge selected by this build, even when
    # the target directory contains other profiles and feature combinations.
    output = subprocess.check_output(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--release",
            "--lib",
            "-p",
            "sigil-compiler",
            "--features",
            "solver,json,functional-capture",
            "--message-format=json-render-diagnostics",
        ],
        timeout=2400,
    )
    libs = {}
    for record in map(json.loads, output.splitlines()):
        if record["reason"] != "compiler-artifact":
            continue
        name = record["target"]["name"]
        if name not in ("sigil_compiler", "sigil_formal_bridge"):
            continue
        if name == "sigil_compiler":
            require(
                {"solver", "json", model.FEATURE} <= set(record["features"]),
                "observer compiler feature selection",
            )
        (path,) = [Path(p) for p in record["filenames"] if p.endswith(".rlib")]
        require(name not in libs, f"ambiguous {name}")
        libs[name] = path
    compiler, bridge = libs["sigil_compiler"], libs["sigil_formal_bridge"]
    require(bridge.parent == compiler.parent / "deps", "dependency layout")
    return [
        "-L",
        f"dependency={bridge.parent}",
        "--extern",
        f"sigil_compiler={compiler}",
        "--extern",
        f"sigil_formal_bridge={bridge}",
    ]


def stale_control(observer, work):
    # Reusing a refinement of scale across its assignment must fail before
    # the first projection byte. Alter only a disposable copy of the fixture.
    path = work / model.LEAN / "Codec/stream_decode.sigil"
    old = (
        path.read_text()
        .replace("let divisor = scale / 4;", "scale = scale / 4;")
        .replace("next / divisor;", "next / scale;")
        .replace(
            "carry = next - octet * divisor;\n                scale = divisor;",
            "carry = next - octet * scale;",
        )
    )
    require(old != path.read_text() and "divisor" not in old, "stale control shape")
    path.write_text(old)
    # Ordinary compilation must now drop the invalidated bound. Reinsert
    # the former stale fact in an observer-only copy and require refusal.
    current = subprocess.check_output([observer, "stream_decode"], cwd=work, timeout=90)
    require(current.startswith(b"sha256:"), "assignment probe was not observed")
    result = subprocess.run(
        [observer, "stream_decode", "--stale-fact"],
        cwd=work,
        timeout=90,
        capture_output=True,
    )
    require(
        result.returncode != 0
        and not result.stdout
        and b"stale local path refinement" in result.stderr,
        "stale assignment refinement control",
    )


def run(out: Path, compiler: str):
    """Save only verified, fresh captures and return their current digests."""
    out = out.resolve()
    hashes = {}
    with tempfile.TemporaryDirectory(dir=out) as temp:
        work = Path(temp)
        sources(work)
        args = libraries()
        for family, names in FAMILIES.items():
            observer = work / family
            subprocess.run(
                [
                    "rustc",
                    "--edition=2024",
                    "-Dwarnings",
                    *args,
                    work / model.LEAN / family / "observe.rs",
                    "-o",
                    observer,
                ],
                check=True,
                timeout=180,
            )
            for name in names:
                data = subprocess.check_output([observer, name], cwd=work, timeout=90)
                decode(name, data, compiler)
                with (out / f"{name}.capture").open("xb") as destination:
                    destination.write(data)
                hashes[name] = digest(data)
            if family == "Codec":
                stale_control(observer, work)
    require(hashes.keys() == CAPTURES.keys(), "M3 capture inventory")
    return hashes
