"""Check an offline Public read transcript against a separately reviewed script."""

import argparse
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit
from audit import HERE, c


def array(xs, lo, hi):
    c.need(type(xs) is list and lo <= len(xs) <= hi, "array bounds")
    return xs


def nat(x, bound=2**31 - 1):
    c.need(type(x) is int and 0 <= x <= bound, "unsigned integer")
    return str(x)


def record(*fields):
    return "⟨" + ",".join(fields) + "⟩"


def sequence(items, render, size=32):
    return "[" + ",".join(render(x) for x in array(items, 0, size)) + "]"


def octets(items):
    return sequence(items, lambda x: nat(x, 255), 256)


def request(q):
    return record(*map(nat, array(q, 7, 7)))


def state(s):
    data, ticket, fuel = array(s, 3, 3)
    return record(octets(data), nat(ticket), nat(fuel))


def answer(r):
    tag, data = array(r, 2, 2)
    nat(tag, 5)
    if tag < 3:
        array(data, 0, 0)
        return [".denied", ".exhausted", ".eof"][tag]
    status = [".delivered", ".cancelled", ".failed"][tag - 3]
    return f".data {status} {octets(data)}"


def event(e):
    q, t, r = array(e, 3, 3)
    return record(request(q), state(t), answer(r))


def script(raw):
    spec = c.decode(raw)
    c.exact(spec, ("version", "policy", "fuel", "requests"))
    c.need(spec["version"] == "public-read-v1", "contract version")
    owner, resource, generation, invocation, data, cap, grant = array(
        spec["policy"], 7, 7
    )
    nat(grant, 1)
    policy = record(
        nat(owner),
        nat(resource),
        nat(generation),
        nat(invocation),
        octets(data),
        nat(cap, 256),
        "true" if grant else "false",
    )
    qs = sequence(array(spec["requests"], 1, 32), request)
    return f"{policy} {nat(spec['fuel'])} {qs}"


def transcript(raw):
    trace = c.decode(raw)
    c.exact(trace, ("version", "events", "final", "replies"))
    c.need(trace["version"] == "public-read-trace-v1", "trace version")
    return " ".join(
        [
            sequence(trace["events"], event),
            state(trace["final"]),
            sequence(trace["replies"], answer),
        ]
    )


def identity(raw):
    return dict(
        contract=c.sha(raw),
        scope="conditional-public-read-v1",
        authority=False,
        imports=c.sha(audit.source(audit.STREAM)),
        renderer=c.sha(c.read(HERE / "check.py")),
        checker=c.sha(c.read(HERE / "audit.py")),
        codec=c.sha(c.read(c.HERE / "contract.py")),
        lean=audit.derive.REVISION,
    )


def process(a):
    raw = c.read(a.contract)
    fixed = script(raw)
    review = c.canonical(identity(raw))
    if a.propose:
        c.need(not a.trace and not a.review, "proposal takes contract only")
        return review
    c.need(
        a.review and a.trace and c.read(a.review) == review + b"\n", "review mismatch"
    )
    data = c.read(a.trace)
    supplied = transcript(data)
    # No strings, paths or proof terms from input reach Lean. Acceptance
    # requires a kernel proof of the positive verdict on these exact values.
    proof = (
        audit.source(audit.STREAM)
        + f"""
namespace ServiceRead
theorem transcript : verifies {fixed} {supplied} = true := by decide +kernel
#print axioms transcript
end ServiceRead
""".encode()
    )
    result = audit.check(proof, [*audit.REPLAY_ROOTS, "ServiceRead.transcript"])
    c.need(review == c.canonical(identity(raw)), "checker changed")
    evidence = c.canonical(
        dict(
            checked=True,
            authority=False,
            review=c.sha(review),
            trace=c.sha(data),
            proof=result,
        )
    )
    if a.evidence:
        c.need(c.read(a.evidence) == evidence + b"\n", "stale evidence")
    return evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("contract", type=Path)
    parser.add_argument("review", type=Path, nargs="?")
    parser.add_argument("trace", type=Path, nargs="?")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--propose", action="store_true")
    mode.add_argument("--evidence", type=Path)
    sys.stdout.buffer.write(process(parser.parse_args()) + b"\n")


if __name__ == "__main__":
    try:
        main()
    except (
        c.Refused,
        OSError,
        ValueError,
        RecursionError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(
            "Refused: "
            + (
                str(error)
                if isinstance(error, c.Refused)
                else "input or checker failure"
            )
        )
