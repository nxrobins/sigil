import StreamBudget.Endpoint

namespace StreamBudget.Chain
open RuntimeImports

structure Config where
  solver : Bool
  limit : Nat
  budget : Nat

structure Input where
  phase : Stage
  request : Request
  wrongKind : Bool

def call (k : Config) (s : State) (x : Input) : Call :=
  ⟨k.solver,x.phase,k.budget,k.limit,s,x.request,x.wrongKind⟩

def setup (k : Config) (s : State) :=
  Ready (call k s ⟨.start,.marker,false⟩)

instance (k s) : Decidable (setup k s) := by unfold setup; infer_instance

/-- The schedule and engine observations are independent inputs. Once a trap
    has occurred the caller can supply neither a record for a later call nor a second exit. -/
def scan (k : Config) (s : State) : List Input → List Record → Bool
  | [], rs => rs.isEmpty
  | _::_, [] => false
  | x::xs, r::rs => matchesCall (call k s x) r &&
    (if r.effect.ok then scan k r.final.state xs rs else rs.isEmpty)

def accept (p : Package) (k : Config) (s : State) (xs : List Input) (rs : List Record) :=
  linked p && decide (setup k s) && scan k s xs rs

def build (k : Config) (s : State) : List Input → List Record
  | [] => []
  | x::xs =>
    let e := step k.limit s x.request
    expected (call k s x) :: if e.ok then build k (e.next s) xs else []

def plan (xs : List Input) : Endpoint.Plan := xs.map (fun x => (x.phase,x.request))
def effects (rs : List Record) := rs.map Record.effect

variable {k : Config} {s : State} {p : Package} {xs : List Input} {rs : List Record}

theorem advance (ok : setup k s) (x : Input) : setup k (after k.limit s x.request) := by
  have fuel := (progress k.limit s x.request).1
  have cap : s.fuel ≤ k.budget := ok.2.1
  exact ⟨preserved ok.1 _,Nat.le_trans (Nat.le.intro fuel) cap,ok.2.2⟩

theorem one {x r} (ok : setup k s) :
    matchesCall (call k s x) r = true ↔ r = expected (call k s x) := by
  have link : linked canonical = true := exact_package.mpr rfl
  have h := checked (p:=canonical) (c:=call k s x) (r:=r)
  have ready : Ready (call k s x) := ok
  simpa only [verify,link,Bool.true_and,ready,true_and] using h

theorem scanned (ok : setup k s) :
    scan k s xs rs = true ↔ rs = build k s xs := by
  induction xs generalizing s rs with
  | nil => simp [scan,build]
  | cons x xs ih =>
    cases rs with
    | nil => simp [scan,build]
    | cons r rs =>
      simp only [scan,Bool.and_eq_true,one ok,build,List.cons.injEq]
      apply and_congr_right
      intro eq
      subst r
      have done := (bound (valid (c:=call k s x) ok)).2.2.2.1
      rw [done]
      change (if (step k.limit s x.request).ok then scan k (after k.limit s x.request) xs rs
        else rs.isEmpty) = true ↔ rs = if (step k.limit s x.request).ok then
          build k (after k.limit s x.request) xs else []
      split
      · exact ih (advance ok x)
      · simp

theorem exact : accept p k s xs rs = true ↔ p = canonical ∧ setup k s ∧ rs = build k s xs := by
  simp only [accept,Bool.and_eq_true,exact_package,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩; exact ⟨a,b,(scanned b).mp c⟩
  · rintro ⟨a,b,c⟩; exact ⟨⟨a,b⟩,(scanned b).mpr c⟩

theorem events (k s xs) :
    effects (build k s xs) = Endpoint.events k.limit s (plan xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change effects (build k s (x::xs)) =
      run k.limit s (x.request :: Endpoint.actions (plan xs))
    simp only [build,effects,List.map_cons,run]
    split
    · exact congrArg (List.cons _) (ih _)
    · rfl

theorem safe {α} {frame : Frame α} {pre : List Record}
    (ok : accept p k frame.state xs rs = true) (seen : pre <+: rs) :
    Safe k.limit frame.state (effects pre) ∧
    (applyAll frame (effects pre)).grants = frame.grants ∧
    (∀ i, i < frame.state.heap.size → (applyAll frame (effects pre)).bytes i = frame.bytes i) ∧
    (∀ i, frame.state.heap.size ≤ i → i < (applyAll frame (effects pre)).state.heap.size →
      (applyAll frame (effects pre)).bytes i = 0) := by
  obtain ⟨_,start,rfl⟩ := exact.mp ok
  have e : effects pre <+: effects (build k frame.state xs) := seen.map _
  rw [events] at e
  have a := isolation frame (effects pre)
  exact ⟨prefixes start.1 e,a.1,a.2.2.2⟩

theorem terminal {pre : List Record} {r : Record}
    (ok : accept p k s xs rs = true) (seen : pre ++ [r] <+: rs) (bad : r.effect.ok = false) :
    rs = pre ++ [r] := by
  obtain ⟨_,_,rfl⟩ := exact.mp ok
  have e : effects (pre ++ [r]) <+: effects (build k s xs) := seen.map _
  rw [events] at e
  have h := abort (es:=effects pre) (by simpa [effects,Endpoint.events] using e) bad
  have eq : effects (build k s xs) = effects (pre ++ [r]) := by
    rw [events]; simpa [effects,Endpoint.events] using h
  obtain ⟨rest,e2⟩ := seen
  rw [← e2] at eq ⊢
  have len := congrArg List.length eq
  simp [effects] at len
  simp [len]

theorem ledger (ok : accept p k s xs rs = true) :
    Probe.invoke k.limit k.budget s (plan xs) =
      Endpoint.render k.budget (Endpoint.first (plan xs) (effects rs))
        ((k.budget-s.fuel) + spent (effects rs)) := by
  obtain ⟨_,h,rfl⟩ := exact.mp ok
  rw [events]
  exact Endpoint.account h.1 h.2.1 _

/-- Locate the next call using its ordinal in the independent input plan.
    Recompute its starting state from the actual accepted prefix. -/
theorem focus {pre rest : List Record} {r : Record}
    (ok : accept p k s xs (pre ++ r::rest) = true) :
    ∃ x, xs[pre.length]? = some x ∧
      verify p (call k (post s (effects pre)) x) r = true := by
  induction pre generalizing s xs with
  | nil =>
    cases xs with
    | nil => simp [accept,scan] at ok
    | cons x xs =>
      simp only [accept,Bool.and_eq_true,scan,List.nil_append] at ok
      exact ⟨x,rfl,by rw [verify,Bool.and_eq_true];exact ⟨ok.1.1,ok.2.1⟩⟩
  | cons first pre ih =>
    cases xs with
    | nil => simp [accept,scan] at ok
    | cons x xs =>
      simp only [List.cons_append,accept,Bool.and_eq_true,decide_eq_true_eq,scan] at ok
      have eq := (one ok.1.2).mp ok.2.1
      subst first
      have next := ok.2.2
      split at next
      · rw [(bound (valid (c:=call k s x) ok.1.2)).2.2.2.1] at next
        obtain ⟨y,idx,check⟩ := ih (s:=after k.limit s x.request) (xs:=xs)
          (by simp only [accept,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨ok.1.1,advance ok.1.2 x⟩,next⟩)
        exact ⟨y,by simpa using idx,check⟩
      · simp at next

theorem cut {pre rest : List Record} {r : Record} {trace}
    (ok : accept p k s xs (pre ++ r::rest) = true) (part : trace <+: r.path)
    (strict : trace ≠ r.path) :
    let t := post s (effects pre)
    let u := (Listing.applyTrace t r.effect trace).state
    Listing.Change.finish ∉ trace.flatMap (Listing.changes (Listing.shape r.effect)) ∧
    u.valid k.limit ∧
    u.fuel + spent (effects pre) ≤ s.fuel ∧
    s.fuel ≤ u.fuel + spent (effects pre) + r.effect.cost ∧
    s.heap.bump ≤ u.heap.bump ∧ s.heap.size ≤ u.heap.size := by
  have preSeen : pre <+: pre ++ r::rest := ⟨_,rfl⟩
  have past := (safe (frame:=⟨(),s,fun _ => 0⟩) ok preSeen).1
  obtain ⟨x,_,proof⟩ := focus ok
  obtain ⟨pending,within,lower,upper,bump,_,size,_⟩ := interrupted proof part strict
  have charged := (bound proof).2.2.2.2.2.1
  have total := past.2.1
  simp only [call] at charged lower upper total
  exact ⟨pending,within,by omega,by omega,Nat.le_trans past.2.2.1 bump,Nat.le_trans past.2.2.2 size⟩

end StreamBudget.Chain
