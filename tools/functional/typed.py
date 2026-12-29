"""Generate kernel witnesses only from the six fresh, pinned M2 bundles."""

import model
from baseline import digest, require

WITNESS = """
set_option maxHeartbeats 2000000 in
theorem captured :
    check typed desugared a0.toByteArray = some (echoTerm, Pilot.echo) := by
  decide +kernel

theorem result (xs : Array UInt8) (len : xs.size ≤ 4096) (fuel : Nat) :
    ∃ steps, 1 ≤ steps ∧ steps ≤ 13 ∧ ∀ extra, ∃ last v,
      run Pilot.echo (steps + extra) (initial Pilot.echo xs fuel) = .done v last ∧
      v.toNat = 1024 * 2^32 + xs.size ∧ output last v = some xs ∧
      last.memory.bytes = xs ∧ last.fuel = fuel ∧ last.trace = [.returned v] := by
  exact echo_output captured xs len fuel

#print axioms captured
#print axioms result
#eval controls typed desugared a0
"""


SIZES = {
    "echo": (77, 77, 232, 232, 232, 282, 374, 0),
    "line": (202, 202, 1136, 1136, 1176, 282, 508, 0),
    "advance": (205, 205, 992, 992, 1032, 282, 493, 0),
    "omit": (190, 190, 1040, 1040, 1080, 282, 493, 0),
    "stuck": (202, 202, 1136, 1136, 1176, 282, 508, 0),
    "empty": (27, 27, 136, 136, 136, 282, 352, 0),
}
SUBJECTS = {"echo": ".echo", "line": "(.line .normal)", "advance": "(.line .early)"}


def profile_witness(name, subject):
    if name == "echo":
        typed = "TypedCore.check echo_t echo_d echo_air.toByteArray = some (TypedCore.echoTerm,echo)"
        expand, program, decoder = "matchesImage", "echo", "echo_decodes"
    else:
        layout = {"line": "normal", "advance": "early"}[name]
        typed = f"read {name}_t = some (tool .{layout}) ∧ {name}_d = {name}_t"
        expand = "matchesImage, accepts"
        program, decoder = f"(lineCode .{layout})", f"(line_decodes .{layout})"
    return f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem captured_{name} : matchesImage {subject} image_{name} = true := by
  have syntaxOk : {typed} := by
    decide +kernel
  have air : encode {program} = {name}_air := by rfl
  have a1 : encode {program} = {name}_a1 := by rfl
  have a2 : Lowering.imageBytes (Lowering.lower {program}) = {name}_a2 := by rfl
  have entry : Wasm.entry = {name}_entry := by rfl
  have inner : Wasm.binary (Wasm.body {subject}) = {name}_wasm := by rfl
  have outer : ([] : List UInt8) = {name}_outer := by rfl
  have linked : Lowering.validate {name}_air.toByteArray
      {name}_a1.toByteArray {name}_a2.toByteArray = some {program} := by
    rw [← air, ← a1, ← a2]
    exact Lowering.validates_reference {decoder}
  simp only [{expand}, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨syntaxOk,?_⟩
  simp only [image_{name}]
  rw [← entry, ← inner, ← outer]
  exact Wasm.accepts {subject} linked

theorem certified_{name} : Secured {subject} image_{name} := secured captured_{name}
#print axioms captured_{name}
#print axioms certified_{name}
"""


def profile(root):
    rows = [
        "import TypedCore.LoopReplay",
        "open Functional Functional.Pilot TypedCore.Loop",
    ]
    stages = {6: "air", 7: "a1", 8: "a2", 11: "entry", 12: "wasm", 13: "outer"}
    tags = {4: "t", 5: "d", **stages}
    for name, sizes in SIZES.items():
        fields = model.fields((root / f"{name}.bundle").read_bytes())
        require(tuple(len(fields[k]) for k in tags) == sizes, "profile section lengths")
        args = []
        for k, suffix in tags.items():
            key = f"{name}_{suffix}"
            rows.append(model.literal(key, fields[k]))
            args.append(key + (".toByteArray" if k in stages else ""))
        rows.append(f"def image_{name} : Image := ⟨{', '.join(args)}⟩")
        if name in SUBJECTS:
            rows.append(profile_witness(name, SUBJECTS[name]))
    rows.append(
        "#eval controls image_echo image_line image_advance image_omit image_stuck image_empty\n"
    )
    return "\n".join(rows).encode()


def subject(root):
    fields = model.fields((root / "echo.bundle").read_bytes())
    require(fields[6] == (root / "echo.air").read_bytes(), "echo A0 mismatch")
    require([len(fields[k]) for k in (4, 5, 6)] == [77, 77, 232], "capture lengths")
    rows = ["import TypedCore.Replay", "open TypedCore Functional"]
    for name, tag in (("typed", 4), ("desugared", 5), ("a0", 6)):
        rows.append(model.literal(name, fields[tag]))
    return ("\n".join(rows) + "\n" + WITNESS).encode()


def generate(root):
    model.records(root)
    files = {"Captured.lean": subject(root), "Images.lean": profile(root)}
    require(
        {k: digest(v) for k, v in files.items()}
        == {
            "Captured.lean": "fe9998e81c7ab41ea981167d7ae96c37b6b676fd4ea3f881d8f4c5664e97ebcb",
            "Images.lean": "f106ca99a6fb41a8ebed648cf8273ca6e00f62721ea0b16818a6c7df46eba9af",
        },
        "typed witnesses changed",
    )
    return files
