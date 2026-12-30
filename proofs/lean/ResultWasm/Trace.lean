import ResultWasm.Entry
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def expand : Event → Tape
  | .pay _ => [.pay]
  | .read p x => [.read p x]
  | .tag t => [.tag t]
  | .field x => [.field x]
  | .record t x => [.alloc 12,.putTag t,.putField x]
  | .emit x => [.alloc 1,.write (x%256)]

def signals (q : Trace) := q.flatMap expand

def observed (s : Tape) := s.filter (· != .quiet)

theorem visible_ticks (v xs) : observed (schedule v xs) = signals (predict v xs).trace := by
  match xs with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [schedule,predict,Plan.prepend,pairTicks,passTicks,stopTicks,classify,digitTicks]
    by_cases x : decimal a.val
    · have hx : ¬a.val < 48 := by unfold decimal at x; omega
      have gx : ¬57 < a.val := by unfold decimal at x; omega
      simp only [x,hx,gx,if_true,if_false]
      by_cases y : decimal b.val
      · have hy : ¬b.val < 48 := by unfold decimal at y; omega
        have gy : ¬57 < b.val := by unfold decimal at y; omega
        simp only [y,hy,gy,if_true,if_false]
        cases v <;> rfl
      by_cases hy : b.val < 48
      · simp only [y,hy,if_true,if_false,errorCode]
        cases v <;> rfl
      have gy : 57 < b.val := by unfold decimal at y; omega
      simp only [y,hy,gy,if_true,if_false,errorCode]
      cases v <;> rfl
    by_cases hx : a.val < 48
    · simp only [x,hx,if_true,if_false,errorCode]
      cases v <;> rfl
    have gx : 57 < a.val := by unfold decimal at x; omega
    simp only [x,hx,gx,if_true,if_false,errorCode]
    cases v <;> rfl

def writes : Signal → List Nat
  | .putTag t => little 4 t
  | .putField x => little 8 x
  | .write x => [x]
  | _ => []

def credits : Signal → Nat
  | .pay => 1
  | _ => 0

def reservation : Signal → Nat
  | .alloc n => n
  | _ => 0

def written (s : Tape) := s.flatMap writes
def charged (s : Tape) := (s.map credits).sum
def reserved (s : Tape) := (s.map reservation).sum

theorem accounting (q) :
    written (signals q) = heap q ∧ charged (signals q) = fuel q ∧ reserved (signals q) = size q := by
  induction q with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e q ih =>
    have head : written (expand e) = bytes e ∧ charged (expand e) = fee e ∧
        reserved (expand e) = width e := by
      cases e <;> simp [written,expand,bytes,writes,charged,credits,fee,reserved,reservation,width]
    simp only [written,charged,reserved] at head ih ⊢
    rw [show signals (e::q) = expand e ++ signals q from rfl]
    simp only [List.flatMap_append,List.map_append,List.sum_append,head.1,head.2.1,head.2.2,
      ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

def State.arena : State → Arena
  | .live _ _ a | .returned _ a | .initialized a => a

def Change (a : Arena) (e : Signal) (b : Arena) :=
  b.data = a.data ++ writes e ∧ b.bump = a.bump + reservation e

theorem unchanged (a : Arena) : Change a .quiet a := by
  simp [Change,writes,reservation]

end ResultWasm
