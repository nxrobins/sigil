"""Bind the restricted source proof to fresh M2 compiler captures."""

from pathlib import Path

from baseline import digest, require
from model import EXPECTED, fields, literal

POSITIVES = ("echo", "line", "advance")
NEGATIVES = ("omit", "stuck", "empty")
GENERATED = {
    "SourceCore/Witnesses.lean": "51d8620feb5cc2f3d4d8b6b7499aba82227150e11278754e4d6b6f23128758b1",
    "SourceTests.lean": "c113a7c273dcf2094c5829f5dc1c00a9cba17285d575f8c44c65c17afdaca6c1",
}


def generate(out: Path) -> dict[str, bytes]:
    """Generate only numeric literals from the reviewed, bounded bundle bytes."""
    rows = [
        "import SourceCore.Record",
        "namespace SourceCore",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 8000000",
    ]
    negatives = []
    for name in (*POSITIVES, *NEGATIVES):
        filename = f"{name}.bundle"
        with (out / filename).open("rb") as handle:
            data = handle.read(32769)
        require(len(data) <= 32768 and digest(data) == EXPECTED[filename], filename)
        parts = fields(data)
        if name in NEGATIVES:
            negatives.append(list(parts[2]))
            continue
        rows.append(literal(f"bundle_{name}", data))
        names = []
        for tag in range(1, 14):
            key = f"section_{name}_{tag}"
            rows.append(literal(key, parts[tag]))
            names.append(key)
        rows.append(f"def record_{name} : Record := ⟨{','.join(names)}⟩")
        rows.append(
            f"theorem frame_{name} : record_{name}.encode = bundle_{name} := by rfl"
        )
    rows.append("end SourceCore")
    controls = (
        "import SourceCore.Audit\n"
        f"def main : IO Unit := SourceCore.Controls.run {negatives}\n"
    )
    files = {
        "SourceCore/Witnesses.lean": ("\n".join(rows) + "\n").encode(),
        "SourceTests.lean": controls.encode(),
    }
    require(
        {path: digest(data) for path, data in files.items()} == GENERATED,
        "source witness or control drift",
    )
    return files
