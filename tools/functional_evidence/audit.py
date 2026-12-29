"""Recompute theorem closures from the checked environment on the fixed pilot."""

import hashlib
import json

from baseline import require

SUBJECTS = ("echo", "line", "advance")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# A change in a statement, assumption, edge or root needs a new review.
# These cover the generated service declarations as well as the libraries.
STATEMENTS = "4043011fa33136ea321df0ff798259c55dc398001ef66cc14c5f55d730372c09"
GRAPH = "708980c2dee47a1f4445cb88aa66d853c655e22296b3b1c57b6b037da28f769a"
REQUIRED = {
    "WorkerStream.AtService",
    "WorkerStream.transfer",
    "WorkerStream.exchange_iff",
    "WorkerStream.secure",
    "WorkerStream.criteria",
    "WorkerStream.attainable_install",
    "WorkerStream.attainable_call",
    "WorkerStream.history_eq",
    "WorkerRequest.delivery",
    "WorkerRequest.recovered",
    "Functional.Wasm.Binding.verify",
    "Functional.Wasm.Binding.Raw",
    "Functional.Wasm.Binding.Public",
    "Functional.Wasm.Binding.SecretCT",
    "Functional.Wasm.Security.ModelSecurity",
    "Functional.Wasm.Security.authority",
    "Functional.Wasm.Security.ct_agreement",
    "Functional.Wasm.Approval.gate",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def closure(graph, root):
    todo = [root]
    found = set()
    while todo:
        name = todo.pop()
        if name not in found:
            require(name in graph, "missing declaration")
            found.add(name)
            todo.extend(graph[name])
    return found


def check_service(name, statement, reached):
    expected = (
        f"Eq.{{1}} (Functional.Wasm.Binding.verify record_{name}) Bool.true → "
        f"WorkerStream.AtService endpoint_{name} record_{name} ephemeralHost"
    )
    require(statement == expected, "changed service type")
    require(reached >= REQUIRED, "missing service dependency")
    for role in ("service", "child", "binding", "record", "bundle", "endpoint"):
        known = {f"{role}_{key}" for key in SUBJECTS}
        require(reached & known == {f"{role}_{name}"}, "mixed service subject")


def verify(statements, dependencies):
    # Check bytes before parsing. The inventories are produced by the
    # independently pinned Lean program, never supplied via a manifest path.
    require(sha(statements) == STATEMENTS, "changed theorem inventory")
    require(sha(dependencies) == GRAPH, "changed dependency inventory")
    graph, axioms = {}, set()
    for name, (axiom, edges) in map(json.loads, dependencies.splitlines()):
        require(
            name not in graph and len(set(edges)) == len(edges),
            "repeated declaration or edge",
        )
        graph[name] = edges
        if axiom:
            axioms.add(name)
    require(axioms == AXIOMS and len(graph) == 15421, "kernel inventory")
    roots, seen = {}, set()
    for root, (statement, assumptions) in map(json.loads, statements.splitlines()):
        require(root not in roots and statement, "missing or duplicate theorem")
        reached = closure(graph, root)
        seen.update(reached)
        require(reached & axioms == set(assumptions), "axiom walk disagrees with Lean")
        roots[root] = {
            "statement_sha256": sha(statement.encode()),
            "axioms": sorted(assumptions),
            "declarations": len(reached),
        }
        if root.startswith("service_"):
            check_service(root[8:], statement, reached)
    require(seen == graph.keys(), "unreachable evidence")
    require(
        len(roots) == 147 and all("service_" + key in roots for key in SUBJECTS),
        "root inventory",
    )
    return roots
