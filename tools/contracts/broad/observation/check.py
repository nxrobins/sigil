"""Fixed E2 logical observation regressions, including two false candidates."""

import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import observe  # noqa: E402
from observe import BROAD, ROOT, c  # noqa: E402

BASE = BROAD / "qualification/stability"


def positive(name):
    evidence = observe.check(
        BASE,
        name,
        [
            BASE / "Stable.lean.in",
            BASE / "Reach.lean.in",
            BASE / f"{name}.lean.in",
            HERE / "Records.lean.in",
            HERE / f"{name}.lean.in",
        ],
        [
            "Stable.agree",
            "Stable.preserved",
            "Stable.capacity",
            f"Stable.{name}_run",
            f"Records.{name}_correct",
        ],
    )
    c.need(len(evidence["capture"]["modules"]) == 2, "projection dependency")


def counterexample(directory, variant):
    """Give each false guest its *own* exact reference and fresh binding."""
    spec = c.decode(c.read(BASE / "insertion.contract.json"))
    states = spec["states"]
    if variant == "wrong":
        compare = states["shift"]["body"][2][2][3][3]
        c.need(compare[1] == ["<=", "prev", "k"], "shift guard")
        compare[1] = [
            "or",
            ["<", "prev", "k"],
            ["and", ["==", "prev", "k"], ["<=", "v", "b"]],
        ]
    else:
        outer = states["outer"]["body"][2]
        dst = ["+", "p", "n"]

        def load(i):
            return ["load", ["-", ["+", dst, "i"], i]]

        repeat = ["and", ["==", load(4), load(2)], ["==", load(3), load(1)]]
        outer[3] = [
            "if",
            [">=", "i", 4],
            ["if", repeat, ["slice", dst, ["-", "i", 2]], outer[3]],
            outer[3],
        ]

    def path(end):
        return directory / f"{variant}.{end}"

    path("source").write_bytes(c.read(BASE.parent / f"E2/{variant}.source"))
    path("contract.json").write_bytes(c.canonical(spec))
    path("hints.json").write_bytes(c.read(BASE / "insertion.hints.json"))
    review = subprocess.check_output(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            path("source"),
            path("contract.json"),
            path("hints.json"),
            "--entry",
            "tool__tool_main",
            "--propose",
        ],
        cwd=ROOT,
        timeout=180,
    )
    path("review.json").write_bytes(review)


def negative(directory, name, root):
    counterexample(directory, name)
    observe.check(
        directory,
        name,
        [
            BASE / "Stable.lean.in",
            BASE / "Reach.lean.in",
            HERE / "Samples.lean.in",
            HERE / "Records.lean.in",
            HERE / "Negative.lean.in",
            HERE / f"{name}.lean.in",
        ],
        ["Stable.agree", "Stable.preserved", "Stable.capacity", root],
    )


def restrictions():
    spec = c.decode(c.read(BASE / "insertion.contract.json"))
    hints = c.decode(c.read(BASE / "insertion.hints.json"))
    hints["heads"][0]["steps"] = 2
    for message in (
        "one step per head",
        "all charges must precede stores within a segment",
    ):
        try:
            observe.generate(spec, hints)
        except c.Refused as exc:
            c.need(str(exc) == message, "unexpected observation refusal")
        else:
            raise c.Refused("unsupported observation shape was accepted")
        hints["heads"][0]["steps"] = 1
        spec["body"] = ["store", 1024, 0, ["charge", 1, ["slice", 0, 0]]]


def main():
    from qualification.stability.check import trials

    restrictions()
    for name in ("insertion", "scatter"):
        positive(name)
    with tempfile.TemporaryDirectory() as tmp:
        negative(Path(tmp), "wrong", "Records.reversedTie")
        negative(Path(tmp), "boundary", "Records.lostDuplicate")
    trials()
    print("E2 observation proofs, counterexamples and no-grant runtime controls passed")


if __name__ == "__main__":
    main()
