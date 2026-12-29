import HostSources.Policy
import HostSources.Seeded
import KeyValue.Memory

namespace HostSources
open KeyValue (Input Resource Stage output pack grow paste)

abbrev Generator := Mode UInt64

/-- A provider either completes the whole request, or reports failure.
    A failed attempt can already have consumed entropy. Only the number
    of bytes placed into the private buffer is modeled on failure. -/
inductive Supply where
  | error (filled : Nat)
  | data (xs : Bytes)
  deriving DecidableEq, Repr

structure Service where
  entropy : Supply := .error 0
  resource : Resource := {}
  deriving Repr

/-- Internal actions exclude the seed and private buffer contents.
    A draw updates the per-execution generator before looking up exports. -/
inductive Action where
  | enter (allowed : Bool)
  | words (count : Nat)
  | request (size : Nat)
  | failed (filled : Nat)
  | received (size : Nat)
  | lookup
  | growth (size : Nat)
  | bump (endPos : Nat)
  | copy (ptr size : Nat)
  | exit (code : Int) (count : Nat)
  | reply (code : Int)
  deriving DecidableEq, Repr

structure Result where
  log : List Action
  after : Input
  next : Generator
  code : Int
  deriving DecidableEq, Repr

def failure (g : Generator) (i : Input) (code : Int) : Result :=
  ⟨[.reply code],i,g,code⟩

def record (a : List Action) (r : Result) : Result :=
  {r with log := a ++ r.log}

def stages (i : Input) (n : Nat) (s : Stage) : List Action :=
  let stop := i.bump + n
  let extra := if stop > i.memory.length then [Action.growth stop] else []
  match s with
  | .size | .reserve => []
  | .set => extra
  | .copy => extra ++ [.bump stop]
  | .delivered => extra ++ [.bump stop,.copy i.bump n,.exit (pack i.bump n) n]

def deliver (g : Generator) (i : Input) (r : Resource) (xs : Bytes) : Result :=
  if i.exports then
    let o := output i r xs
    ⟨.lookup :: (stages i xs.length o.stage ++ [.reply o.value]),o.after,g,o.value⟩
  else record [.lookup] (failure g i (-500))

def fetch (g : Generator) (i : Input) (s : Service) (n : Nat) : Result :=
  match g with
  | .denied => failure g i (-403)
  | .fixed x =>
    let z := fill (count n) x n
    record [.words (count n)] (deliver (.fixed z.1) i s.resource z.2)
  | .live =>
    match s.entropy with
    | .error k => record [.request n,.failed (min k n)] (failure g i (-500))
    | .data xs =>
      if xs.length = n then
        record [.request n,.received n] (deliver g i s.resource xs)
      else
        record [.request n,.failed (min xs.length n)] (failure g i (-500))

def draw (g : Generator) (i : Input) (s : Service) (arg : Int32) : Result :=
  if g = .denied then record [.enter false] (failure g i (-403))
  else if arg.toInt ≤ 0 ∨ arg.toInt > cap then
    record [.enter true] (failure g i (-400))
  else record [.enter true] (fetch g i s arg.toInt.toNat)

def Allowed (a : Int32) := 0 < a.toInt ∧ a.toInt ≤ cap

theorem denied (i s a) : draw .denied i s a =
    ⟨[.enter false,.reply (-403)],i,.denied,-403⟩ := by simp [draw,record,failure]

theorem invalid {g a} (yes : g ≠ .denied) (no : ¬ Allowed a) (i s) :
    draw g i s a = ⟨[.enter true,.reply (-400)],i,g,-400⟩ := by
  have bad : a.toInt ≤ 0 ∨ a.toInt > cap := by unfold Allowed at no; omega
  rw [draw,if_neg yes,if_pos bad]; rfl

theorem granted {g a} (yes : g ≠ .denied) (ok : Allowed a) (i s) :
    draw g i s a = record [.enter true] (fetch g i s a.toInt.toNat) := by
  have good : ¬ (a.toInt ≤ 0 ∨ a.toInt > cap) := by unfold Allowed at ok; omega
  rw [draw,if_neg yes,if_neg good]

theorem fixed {a} (ok : Allowed a) (x i s) :
    let n := a.toInt.toNat
    draw (.fixed x) i s a =
      record [.enter true,.words (count n)]
        (deliver (.fixed (advance (count n) x)) i s.resource (seeded x n)) := by
  rw [granted (by simp) ok,fetch,consumed]
  rfl

theorem secure {a s xs} (ok : Allowed a) (src : s.entropy = .data xs)
    (full : xs.length = a.toInt.toNat) (i) :
    draw .live i s a = record [.enter true,.request xs.length,.received xs.length]
      (deliver .live i s.resource xs) := by
  rw [granted (by simp) ok,fetch,src,← full]
  simp [record]

theorem entropy_error {a s k} (ok : Allowed a) (src : s.entropy = .error k) (i) :
    let n := a.toInt.toNat
    draw .live i s a =
      ⟨[.enter true,.request n,.failed (min k n),.reply (-500)],i,.live,-500⟩ := by
  rw [granted (by simp) ok,fetch,src]
  rfl

theorem deliver_next (g i r xs) : (deliver g i r xs).next = g := by
  rw [deliver]; split <;> rfl

def progress (g : Generator) (a : Int32) : Generator :=
  match g with
  | .fixed x =>
    if 0 < a.toInt ∧ a.toInt ≤ cap then
      .fixed (advance (count a.toInt.toNat) x)
    else g
  | _ => g

theorem progressed (g i s a) : (draw g i s a).next = progress g a := by
  by_cases no : g = .denied
  · subst g; rw [denied]; rfl
  by_cases ok : Allowed a
  · cases g with
    | denied => contradiction
    | fixed x =>
      rw [fixed ok]
      simp only [progress,if_pos (show 0 < a.toInt ∧ a.toInt ≤ cap from ok),record,deliver_next]
    | live =>
      rw [granted no ok]
      simp only [record,fetch,progress]
      split
      · rfl
      · split <;> simp [failure,deliver_next]
  · rw [invalid no ok]
    cases g <;> simp only [progress,if_neg (show ¬(0 < a.toInt ∧ a.toInt ≤ cap) from ok)]

end HostSources
