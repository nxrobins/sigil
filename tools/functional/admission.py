"""Expected observations at the common required-call API in the Public pilot."""

from baseline import require

ROUTES = ("forge", "mcp", "serve", "library")
IMAGES = ("echo", "line", "advance")


def calls(name, route):
    """Predict all outcomes independently of the Lean and Rust evaluators."""
    require(name in IMAGES and route in ROUTES, "unknown admission subject")
    sample = b"\xff\n\x00"
    echo = name == "echo"

    def success(data):
        out, fuel = data, 0
        if not echo:
            before, lf, _ = data.partition(b"\n")
            out, fuel = before + lf, len(before) + 1
        return f"ok {fuel} [{','.join(map(str, out))}]"

    def row(case, result="rejected"):
        return f"Call {name} {route} {case} {result}"

    rows = [
        row("through", success(sample)),
        row("empty", success(b"")),
        row("noLF", success(b"\0\r\xff")),
        row("limit", success(b"A" * 64)),
        row("excess"),
        row("huge"),
    ]
    for case, budget in (("minimum", 4), ("short", 3), ("zero", 0)):
        ok = route != "serve" and (echo or budget >= len(sample) + 1)
        rows.append(row(case, success(sample) if ok else "rejected"))
    rows.extend(
        row(case)
        for case in (
            "over",
            "maximum",
            "presence",
            "emptySource",
            "newline",
            "largeSource",
            *(f"grant{i}" for i in range(10)),
            "zeroSeed",
            "otherValue",
            "atCap",
            "aboveCap",
            "combined",
        )
    )
    rows.extend(
        [
            row("alive", success(sample)),
            row("loss", "assumptions_unmet"),
            row("stillLost", "assumptions_unmet"),
            row("beforeLease"),
            row(
                "afterLease",
                "assumptions_unmet" if route in ("mcp", "library") else "rejected",
            ),
            row("retired"),
        ]
    )
    return rows


def check(log):
    target = []
    for image in IMAGES:
        target.append(f"Admission {image} checked 24 faults")
        for route in ROUTES:
            target.extend(calls(image, route))
    seen = [s for s in log.splitlines() if s.startswith(("Call ", "Admission "))]
    require(
        len(target) == len(set(target)) == 435 and seen == target, "admission history"
    )
    return [row for row in seen if row.startswith("Call ")]
