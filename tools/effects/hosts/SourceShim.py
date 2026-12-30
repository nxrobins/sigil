"""Offline SourceShim witness generation and cross-checks."""

import itertools
import json

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "6c66d31a7033d64e819a0f9209f78c3c4634fa41bbf27d171f6c10667c1db594",
    "Evidence.lean": "15ba1917e8d2d4880a5deea32d3ba10254173f8f65c58adc36bcef7e53c1ff9b",
    "live.jsonl": "f9909eec100651c9f5f4dbec7d7373a30ea8e16a4446499512d327a55ba204ea",
    "paths.jsonl": "06c478f33425a714fa25aa05b781ac6f9a210ca376eff7d05e8153278f993187",
    "program.json": "379f6399576b5d032814af36fc11cca548cd6adc6fe6371757af42b29ec171b0",
    "source-shim-closures.jsonl": "dc46b250aa994941185ba0013c8187300484ff5bbd79e25ce2664d6b9e76b045",
    "source-shim-dependencies.jsonl": "aa85657b0d3fbc5f878cba77207969da80f196a123b1e2a4982b16983887b75c",
    "source-shim-statements.jsonl": "a83c9ae3cf194706bb54fd882d986db2a1bfd6ddffbc47ee3d4e615c1fb8d65e",
}

LOGS = {
    "audit.log": b"Audited 1303 theorems and 17110 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_source_shim [planted, propext, Quot.sound]\n",
    "controls.log": b"516 compatible guest calls, 516 profile refusals, 16 paths, 376 visits, 25 scenarios, 928 cuts, 186 graph changes, one parent, eight preparation and five disclosure checks matched\n",
}


def render(graph):
    def row(op, edge, *args):
        if edge in ("branch", "whenTrue"):
            args = ["." + args[0], *args[1:]]
        return f"(.{op},." + " ".join([edge, *map(str, args)]) + ")"

    return (
        "[\n  "
        + ",\n  ".join(
            "["
            + ",\n   ".join(
                ",".join(row(*x) for x in fn[j : j + 4]) for j in range(0, len(fn), 4)
            )
            + "]"
            for fn in graph
        )
        + "]"
    )


def literal(data):
    graph = json.loads(data["program.json"])["graph"]
    return (
        f"""import SourceShim.Controls

namespace SourceShim.Witness

def subject : Package := ⟨KvShim.Witness.subject,
  {render(graph)}⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same
theorem guest : HostSources.Meets (images subject) ∧ HostSources.Required (images subject) ∧
    ∀ t g i p n w u v, execute subject t g i p n w u v =
      HostSources.call (images subject) t g i p n w u v :=
  required accepted

theorem prefixCheck {{i h x}} (ok : inspect subject i h x = true) :
    i.run subject = some i.expected ∧ Safe i x ∧ Within (x.port == .clock) x.seen ∧
    Within false x.prior ∧ (x.reply.isSome = true ↔ x.seen = path i x.port) :=
  safety ok

end SourceShim.Witness
"""
    ).encode()


RUN = (
    b"import Evidence\n#eval SourceShim.Controls.controls SourceShim.Witness.subject\n"
)


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_source_shim : SourceShim.linked SourceShim.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `SourceShim.Witness.accepted then `false_source_shim else n
  let statements""",
        )
        .replace(b'"source-shim-', b'"negative-')
    )


def native(work):
    # Select disambiguated Cargo artifacts even when multiple features are cached.
    live = bytearray()
    # The subscriber is also used to check silence in uninstrumented runs.
    # Pair each runtime with the trace library from its matching solver build.
    subscribers = {}
    for features in (["solver", "trace"], ["solver"], ["trace"], []):
        name = "-".join(features) or "ordinary"
        args = [
            "cargo",
            "build",
            "--offline",
            "--locked",
            "--release",
            "--quiet",
            "--lib",
            "-p",
            "sigil-runtime",
            "--message-format=json",
        ]
        if features:
            args += ["--features", ",".join(features)]
        table = list(map(json.loads, command(args).splitlines()))
        runtime = library(table, "sigil_runtime", set([*features, "default"]))
        solver = "solver" in features
        if "trace" in features:
            subscribers[solver] = library(table, "tracing")
        tracing = subscribers[solver]
        folder = work / name
        folder.mkdir(mode=0o700)
        binary = work / ("probe-" + name)
        build = [
            "rustc",
            "--edition=2024",
            "-O",
            "-Dwarnings",
            "-L",
            f"dependency={CLI.parent / 'deps'}",
            "--extern",
            f"sigil_runtime={runtime}",
            "--extern",
            f"tracing={tracing}",
        ]
        require(
            not command([*build, work / "probe.rs", "-o", binary]),
            "unexpected probe build output",
        )
        observed = command([binary], folder)
        require(len(observed.splitlines()) == 258, "wrong case count")
        live.extend(observed)
    return bytes(live)


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "source shim projection")
    data = {"program.json": program, "live.jsonl": native(work)}
    data["Evidence.lean"] = literal(data)
    return data


def fill(state, n):
    out = bytearray()
    mask = (1 << 64) - 1
    for _ in range((n + 7) // 8):
        state ^= state << 13 & mask
        state ^= state >> 7
        state ^= state << 17 & mask
        out += (state * 2685821657736338717 & mask).to_bytes(8, "little")
    return state, list(out[:n])


def samples():
    yield from itertools.product(
        range(3), range(7), [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 127], [65536]
    )
    for g in range(5):
        yield 0, g, 64512, 65536
    for m in (1, 2):
        for n, b in [
            (32255, 65536),
            (32256, 65536),
            (32257, 65536),
            (32257, 65539),
            (32257, 131071),
            (32257, 131072),
            (64512, 65536),
            (64512, 131072),
            (65535, 131072),
            (65536, 196608),
            (65537, 196608),
        ]:
            yield m, 1, n, b


def observe(m, g, n, limit):
    base = [m, g, n, limit]
    if g >= 5:
        return [*base, 2, [], []]
    allowed = g != 0
    ptr = n + 1024

    def space(size):
        return ((ptr + size + 65535) // 65536) * 65536 <= limit

    require(space(0), "initial pages")
    if m == 0:
        t = [-403, -403, 0, -(1 << 63), (1 << 63) - 1][g]
        return [
            *base,
            0 if space(8) else 3,
            list(t.to_bytes(8, "little", signed=True)) if space(8) else [],
            [allowed, [t, 0]],
        ]
    seed = [0, 1, 33, (1 << 64) - 1, 7][g]
    trace = []
    for size in [1, n] if m == 2 else [n]:
        trace.append(allowed)
        value = []
        if not allowed:
            status = -403
        elif not 1 <= size <= 65536:
            status = -400
        else:
            seed, data = fill(seed, size)
            if space(size):
                trace.append([ptr << 32 | size, size])
                status = 0
                value = data
                ptr += size
            else:
                status = -500
    return [*base, status, value, trace]


def runtime(rows):
    for mode in range(4):
        for row in rows:
            yield (
                [*row[:4], 1, [], []] if mode >= 2 else [*row[:-1], []] if mode else row
            )


def native_lines(rows):
    # Match Rust's debug formatting of the output bytes, without
    # normalizing any whitespace in the recorded observations.
    for m, g, n, b, status, data, events in runtime(rows):
        yield f"[{m},{g},{n},{b},{status},{data},".encode() + encode(events) + b"]\n"


def paths(program):
    g = json.loads(program)["graph"]
    for r in range(16):
        bits = dict(
            preferred=r in [1, 5, 7, 10, 12, 14],
            allowed=r not in [0, 4],
            low=r in [5, 6],
            high=r in [7, 8],
            failed=r == 9,
            exports=r in [10, 11],
            outputErr=r in [12, 13],
            named=True,
            duration=r == 3,
        )
        f, n = (0 if r < 4 else 2), 0
        result = []
        stack = []
        for _ in range(64):
            result.append([f, n])
            _op, e, *args = g[f][n]
            if e == "next":
                n = args[0]
            elif e == "branch":
                n = args[1 + bits[args[0]]]
            elif e == "call" or (e == "whenTrue" and bits[args[0]]):
                stack.append((f, args[-1]))
                f, n = args[-2], 0
            elif e == "whenTrue":
                n = args[-1]
            else:
                require(e == "ret", "impossible edge")
                if not stack:
                    break
                f, n = stack.pop()
        else:
            raise ValueError("path budget")
        yield result


def histories():
    # Index, route, signed reply, successful exit count, effects in the
    # write helper. A failed copy can leave a bump update in the log.
    def packed(ptr, n):
        return ptr << 32 | n

    for ix, r, c in [
        (0, 0, -403),
        (1, 1, -403),
        (2, 2, 0),
        (3, 3, -(1 << 63)),
        (4, 3, 7),
        (5, 4, -403),
        (6, 5, -400),
        (7, 6, -400),
        (8, 7, -400),
        (9, 8, -400),
        (10, 9, -500),
        (11, 9, -500),
        (12, 9, -500),
        (13, 12, -500),
        (14, 13, -500),
        (15, 14, packed(1027, 3)),
        (16, 15, packed(1027, 3)),
        (17, 12, -500),
    ]:
        yield ix, r, c, 3 if r >= 14 else 0, 2 if r >= 14 else int(ix == 14)
    for ix, first, last in [
        (18, 4, 4),
        (19, 14, 14),
        (20, 12, 14),
        (21, 9, 15),
        (22, 15, 9),
        (23, 15, 15),
        (24, 13, 15),
    ]:
        ptr = 1027
        for r, n in [(first, 1), (last, 3)]:
            ok = r >= 14
            code = packed(ptr, n) if ok else -403 if r == 4 else -500
            yield ix, r, code, n if ok else 0, 2 if ok else int(r in (12, 13))
            ptr += n if ok or r in (12, 13) else 0


def expected(program):
    g = json.loads(program)["graph"]
    routes = list(paths(program))
    require(
        len(routes) == 16
        and sum(map(len, routes)) == 376
        and max(map(len, routes)) == 42
        and {tuple(pc) for path in routes for pc in path}
        == {
            (i, j)
            for i, fn in enumerate(g)
            for j, v in enumerate(fn)
            if v[1] != "impossible"
        },
        "path coverage",
    )
    for r, pcs in enumerate(routes):
        yield [r, pcs]
    name = None
    for ix, r, code, count, changes in histories():
        if name != ix:
            prior_length, total, sites = 0, 0, []
            name = ix
        cuts = [[total, len(sites)]]
        for f, pc in routes[r]:
            op = g[f][pc][0]
            if op == "entry":
                sites.append(r not in (0, 4))
            if op == "exitSite":
                sites.append([code, count])
            total += int(
                op
                in {
                    "entry",
                    "exitSite",
                    "sample",
                    "elapsed",
                    "request",
                    "response",
                    "fill",
                    "exports",
                }
            )
            total += int(op == "returned" and r >= 4)
            if op == "output":
                total += changes
            cuts.append([total, len(sites)])
        masks = [
            [x for x in sites if k & 4 and k & (1 if isinstance(x, list) else 2)]
            for k in range(8)
        ]
        yield [ix, r, prior_length, code, cuts, masks]
        prior_length = len(routes[r])
    yield [186, 1, 8, 5]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 307, "probe count")
    require(len(live.splitlines()) == 1032, "runtime count")
    rows = [observe(*case) for case in samples()]
    require(live == b"".join(native_lines(rows)), "runtime mismatch")
    require(
        paths == b"".join(encode(x) + b"\n" for x in rows + list(expected(program))),
        "model mismatch",
    )


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        negative(inputs["Audit.lean"]) == data["Bad.lean"]
        and literal(data) == data["Evidence.lean"],
        "witness drift",
    )
    compare(data["paths.jsonl"], data["live.jsonl"], data["program.json"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "SourceShim." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guest",
        "SourceShim.Witness.accepted SourceShim.required SourceShim.refinement SourceShim.inherited KvShim.exact_package HostSources.sound HostSources.sufficient",
    )
    connected(
        "Witness.prefixCheck",
        "SourceShim.safety SourceShim.authorized SourceShim.settled SourceShim.complete_iff SourceShim.footprint",
    )
    connected(
        "refinement",
        "SourceShim.completed SourceShim.time_complete SourceShim.recheck HostSources.single HostSources.double",
    )
    connected(
        "meaning",
        "SourceShim.generated SourceShim.delivery HostSources.consumed KvShim.room",
    )
    connected(
        "safe_cut",
        "SourceShim.after_history SourceShim.draw_cut HostSources.every_cut HostSources.session_cut HostSources.no_provider",
    )
    connected(
        "after_history",
        "SourceShim.current SourceShim.continues SourceShim.at_use SourceShim.precedence HostSources.session",
    )
    connected(
        "threaded", "SourceShim.predicts SourceShim.history_eq SourceShim.current"
    )
    connected(
        "before_draw_return",
        "SourceShim.reply_at SourceShim.terminal SourceShim.meaning",
    )
    connected("before_return", "SourceShim.time_meaning SourceShim.timeAt")
    connected(
        "compared", "SourceShim.permits SourceShim.inspect SourceShim.complete_iff"
    )
    connected("clock_signals", "SourceShim.time_meaning HostSources.clock")
    connected("diagnostic", "SourceShim.signal SourceShim.effect HostSources.visible")
    connected(
        "same_events",
        "SourceShim.diagnostic SourceShim.silent_writes SourceShim.equality_of_routes HostSources.Coupling.one_call",
    )
    connected(
        "coupled",
        "SourceShim.same_stop HostSources.Coupling.one_call HostSources.preserved",
    )
    connected(
        "fixed_debit",
        "SourceShim.Fill.full SourceShim.Fill.cost HostSources.fill_agrees",
    )
    connected(
        "Fill.interrupted",
        "HostSources.append_state HostSources.size HostSources.eight",
    )
    connected("inside", "SourceShim.draw_cut SourceShim.recorded")
    connected("carries", "SourceShim.threaded SourceShim.acceptance")
    connected(
        "time_exact", "SourceShim.budget SourceShim.time_prefix SourceShim.terminal"
    )
    connected("draw_exact", "SourceShim.budget SourceShim.meaning SourceShim.reply_at")
    connected(
        "profile",
        "HostSources.descriptor SourceShim.randomAccess SourceShim.clockAccess",
    )
