import RecursiveCalls.Progress

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A2 executes paid calls as indivisible pairs at this boundary. The
-- decoder rejects a bare call, doubled debit or dangling debit. No
-- interleaving, external instruction cut or engine step is asserted.
def parseOps : List Op → Option (List Op)
  | [] => some []
  | .pay :: .call d i x :: tail => (.call d i x :: ·) <$> parseOps tail
  | .pay :: _ | .call .. :: _ => none
  | op :: tail => (op :: ·) <$> parseOps tail

def parseBlock (b : Block) : Option Block :=
  match b.exit with
  | .loop .. => none
  | _ => (⟨·,b.exit⟩) <$> parseOps b.ops

def parseFn (f : Fn) : Option Fn := (⟨f.slots,·⟩) <$> f.blocks.mapM parseBlock

theorem ops_sound {raw ops} (h : parseOps raw = some ops) : ops.flatMap inject = raw := by
  induction raw using parseOps.induct generalizing ops with
  | case1 => cases h; rfl
  | case2 d i x tail ih =>
    rw [parseOps] at h
    obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [inject,ih ok]
  | case3 tail hne => rw [parseOps] at h <;> first | contradiction | assumption
  | case4 => contradiction
  | case5 op tail a b c ih =>
    rw [parseOps] at h
    · obtain ⟨ys,p,rfl⟩ := Option.map_eq_some_iff.mp h
      cases op <;> first | exact (c _ _ _ rfl).elim | contradiction | simp [inject,ih p]
    all_goals assumption

theorem ops_complete {slots ops} (h : List.all ops (goodOp slots) = true) :
    parseOps (ops.flatMap inject) = some ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have step := ih h.2
    cases op <;> first | exact (Bool.false_ne_true h.1).elim | simp [inject,parseOps,step]

theorem blocks_complete {f n} (h : shape f n = true) :
    parseFn f.meter = some f := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true] at h
  have each (b) (m : b ∈ f.blocks) : parseBlock b.meter = some b := by
    have good := h.1.2 b m
    have ok := ops_complete (List.all_eq_true.mpr good.1.1.2)
    obtain ⟨ops,exit⟩ := b
    cases exit <;> first | exact (Bool.false_ne_true good.2).elim |
      simp [Block.meter,parseBlock,show parseOps (ops.flatMap inject) = some ops from ok]
  have all (bs : List Block) (ok : ∀ b ∈ bs, parseBlock b.meter = some b) :
      (bs.map Block.meter).mapM parseBlock = some bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp [List.mapM_cons,ok b (by simp),ih (fun c m => ok c (by simp [m]))]
  simp [parseFn,Fn.meter,all f.blocks each]
theorem blocks_sound {raw f} (ok : parseFn raw = some f) : f.meter = raw := by
  obtain ⟨bs,checked,rfl⟩ := Option.map_eq_some_iff.mp ok
  have all (rs xs : List Block) (h : rs.mapM parseBlock = some xs) : xs.map Block.meter = rs := by
    induction rs generalizing xs with
    | nil => cases h; rfl
    | cons b rs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at h
      obtain ⟨x,first,tail,rest,rfl⟩ := h
      have eq : x.meter = b := by
        rcases b with ⟨ops,exit⟩
        cases exit <;> first | contradiction |
          (obtain ⟨ys,p,rfl⟩ := Option.map_eq_some_iff.mp first
           simp [Block.meter,ops_sound p])
      simp [eq,ih _ rest]
  simp [Fn.meter,all _ _ checked]

-- Independently fetch the A2 function at every call. A malformed
-- debit pair fails closed, even on a path that would never execute.
def runPaid (image : List Fn) (g : Graph) : Nat → Runner
  | 0 => fun _ _ _ => .fault
  | n+1 => fun i x s =>
    match g[i]?,image[i]?.bind parseFn with
    | some d,some f => activate (runPaid image g n) {d with code := f} x s
    | _,_ => .fault

theorem payment {g r} (h : certify g r = true) (n) :
    runPaid (g.map (fun d => d.code.meter)) g n = executeGroup g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i x s
    simp only [runPaid,executeGroup,ih,List.getElem?_map]
    cases atId : g[i]? with
    | none => rfl
    | some d => simp [blocks_complete (node h atId).1]

theorem paid_correct {g r} (h : certify g r = true) {image : List Fn}
    (link : image = g.map (fun d => d.code.meter)) :
    Realizes (lookup g) (runPaid image g 4096) := by
  rw [link,payment h]
  exact realizes h

end RecursiveCalls
