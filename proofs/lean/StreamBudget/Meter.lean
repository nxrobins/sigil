import StreamBudget.Cut
import StreamBudget.Payments

namespace StreamBudget
open StreamLine

structure Call where
  ticket : Nat
  before : Nat
  chunk : Bytes
  sample : Sample
  deriving Repr, DecidableEq

structure Log where
  events : List Event
  calls : List Call
  left : Nat
  exhausted : Bool
  deriving Repr, DecidableEq

def attach (e : Event) (cs : List Call) (r : Log) :=
  Log.mk (e::r.events) (cs ++ r.calls) r.left r.exhausted

def getRead : Event → Option (Nat × Bytes)
  | .commit n (.read ..) xs => some (n,xs)
  | _ => none

abbrev Guest := Bytes → Nat → Option Sample

/-- A second pass over an already checked external history. The first
    failed invocation stops at the irreversible commit, without issuing
    another request. A cancellation leaves only settlement to replay. -/
def meter (guest : Guest) (b : Nat) : List Event → Option Log
  | [] => some ⟨[],[],b,false⟩
  | e::es => do
    if e = .cancel then return ⟨e::es,[],b,false⟩
    match getRead e with
    | none => return attach e [] (← meter guest b es)
    | some (n,xs) =>
      let z ← guest xs b
      let cs := [Call.mk n b xs z]
      if z.answer.isSome then return attach e cs (← meter guest z.remaining es)
      return ⟨[e],cs,z.remaining,true⟩

/-- Every call in a history has its own incoming balance. -/
def calls (b : Nat) : List Event → List Call
  | [] => []
  | e::es =>
    if e = .cancel then [] else
    match getRead e with
    | none => calls b es
    | some (n,xs) => ⟨n,b,xs,predict xs b⟩ :: calls (b-demand xs) es

def ledger (b : Nat) (es : List Event) : Log :=
  ⟨es,calls b es,b-price es,shortage b es⟩

def Small (es : List Event) :=
  ∀ e ∈ es, ∀ n xs, getRead e = some (n,xs) → xs.length ≤ 4096

variable {es : List Event} {e : Event} {n b : Nat} {xs : Bytes}

theorem read_iff : getRead e = some (n,xs) ↔
    ∃ id cap, e = .commit n (.read id cap) xs := by
  cases e with
  | commit k op ys => cases op <;> simp [getRead]
  | _ => simp [getRead]

theorem free (no : getRead e = none) : debit e = 0 := by
  cases e with
  | commit k op ys => cases op <;> simp_all [getRead,debit]
  | _ => rfl

theorem bounded {p s} (ok : replay p es = some s) : Small es := by
  intro item mem k ys read
  obtain ⟨id,cap,rfl⟩ := read_iff.mp read
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have safe := ((secure ok) a _ b eq).1
  have size : ys.length ≤ cap := safe.2
  have lim : cap = p.capacity := safe.1.2.2.2.1
  exact Nat.le_trans (lim ▸ size) safe.1.1.2.2.2.2

theorem rest (h : Small (e::es)) : Small es :=
  fun a m => h a (List.mem_cons_of_mem _ m)

theorem paid_read (read : getRead e = some (n,xs)) : debit e = demand xs := by
  obtain ⟨_,_,rfl⟩ := read_iff.mp read
  rfl

theorem measured {i : Image} (h : checked i = true) (engine : Engine) (b : Nat)
    (small : Small es) :
    meter (invoke i engine) b es = some (ledger b (cut b es)) := by
  induction es generalizing b with
  | nil => simp [meter,ledger,cut,calls,price,shortage]
  | cons e es ih =>
    by_cases c : e = .cancel
    · simp [c,meter,ledger,cut,calls,price,shortage]
    cases read : getRead e with
    | none =>
      simp [meter,c,read,ih b (rest small),ledger,cut,free read,price,calls,shortage,attach]
    | some pair =>
      obtain ⟨n,xs⟩ := pair
      have out := exact_guest h engine (small e List.mem_cons_self n xs read) b
      have amount := paid_read read
      by_cases ok : demand xs ≤ b
      · have recurse := ih (b-demand xs) (rest small)
        simp [meter,c,read,out,predict,ok,recurse,cut,amount,ledger,attach,calls,price,shortage]
        all_goals omega
      · simp [meter,c,read,out,predict,ok,cut,amount,ledger,calls,price,shortage,
          Nat.sub_eq_zero_of_le (Nat.le_of_not_ge ok),Nat.lt_of_not_ge ok]

end StreamBudget
