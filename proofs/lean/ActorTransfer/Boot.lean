import ActorTransfer.Start

namespace ActorTransfer
open ActorCounter

structure Origin where
  account : Ledger
  left : Nat
  fuel : Nat
  count : Nat
  queue : List Job
  stack : List Nat
  cursor : Nat
  history : List Action
  deriving DecidableEq, Repr

def extract (p : Parent) : Origin :=
  ⟨p.ledger,p.parent,p.child,p.count,p.backlog,p.stk,p.cursor,p.rev.reverse⟩

def copyPair (p x y : Nat) : List Action :=
  [.reserve p 16,.write p x,.write (p+8) y,
   .reserve (p+16) 16,.write (p+16) x,.write (p+24) y]

def startup : List Action :=
  [.split 0 5 ⟨187,some 5,true,false,none⟩,.charge 191,.reserve 65544 0,
   .moved 1 live,.init 1,.charge 190] ++ copyPair 65544 3 1 ++
  [.charge 189,.queue 3 1,.charge 188] ++ copyPair 65576 0 2 ++
  [.charge 187,.request 0 2 5,.reply 2 2,.charge 186] ++ copyPair 65608 2 1 ++
  [.charge 185,.request 2 1 2,.reply 3 0]

def readyHost : Origin := ⟨live,185,0,3,[deferred],[3],65640,startup⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem start_exact : launch.map extract = some readyHost := by decide +kernel

def ownerAfter (a : Ledger) : Action → Ledger
  | .split _ _ b | .moved _ b => b
  | _ => a

def transfers : Action → Nat
  | .moved .. => 1
  | _ => 0

def stable (a : Action) : Bool :=
  match a with
  | .write p _ => decide (base+8 ≤ p ∧ p+8 ≤ childBase ∧ p%8 = 0)
  | .reserve p n => decide (base+8 ≤ p ∧ p+n ≤ childBase ∧ p%8 = 0)
  | _ => true

def validAt (a : Ledger) (es : List Action) : Bool :=
  match es with
  | [] => decide (Conserved 192 a)
  | e::tail => decide (Conserved 192 a) && stable e && validAt (ownerAfter a e) tail

theorem before_handoff {a xs ys} (ok : validAt a (xs ++ ys) = true) :
    Conserved 192 (xs.foldl ownerAfter a) ∧ xs.all stable = true := by
  induction xs generalizing a with
  | nil =>
    cases ys <;> simp [validAt] at ok <;> simp_all
  | cons e xs ih =>
    simp only [List.cons_append,validAt,Bool.and_eq_true] at ok
    have next := ih ok.2
    simp [ok.1.2,next]

theorem startup_prefix {p xs} (run : launch = some p) (cut : xs <+: p.rev.reverse) :
    Conserved 192 (xs.foldl ownerAfter (seeded 192)) ∧ xs.all stable = true ∧
    (xs.map transfers).sum ≤ 1 := by
  have eq : extract p = readyHost := Option.some.inj (by rw [← start_exact,run]; rfl)
  have trace : p.rev.reverse = startup := congrArg Origin.history eq
  rw [trace] at cut
  obtain ⟨ys,join⟩ := cut
  have ok : validAt (seeded 192) startup = true := by decide +kernel
  have moves : (startup.map transfers).sum = 1 := by decide +kernel
  rw [← join] at ok moves
  rw [List.map_append,List.sum_append] at moves
  exact ⟨(before_handoff ok).1,(before_handoff ok).2,by omega⟩

end ActorTransfer
