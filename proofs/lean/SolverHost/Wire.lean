import SolverHost.Proof

namespace SolverHost.CNF
def ascii (s : String) : Bytes := s.toUTF8.data.toList
def digit (b : Bool) : UInt8 := if b then 49 else 48
def bits (a : Atom) : Bytes := a.map digit

def literal (l : Literal) : Bytes :=
  if l.positive then [32,118] ++ bits l.atom ++ [32]
  else [32,40,110,111,116,32,118] ++ bits l.atom ++ [41]

def clause (c : Clause) : Bytes :=
  ascii "(assert (or false" ++ c.flatMap literal ++ [41,41]

def declaration (a : Atom) : Bytes :=
  ascii "(declare-const v" ++ bits a ++ ascii " Bool)"

def wire (q : Formula) : Bytes :=
  (variables q).flatMap declaration ++ 10 :: q.flatMap clause

theorem not_lf {a : Atom} : (10 : UInt8) ∉ declaration a := by
  have a1 : (10 : UInt8) ∉ ascii "(declare-const v" := by decide +kernel
  have a2 : (10 : UInt8) ∉ ascii " Bool)" := by decide +kernel
  have a3 : ∀ x, digit x ≠ 10 := by decide
  simp [declaration,bits,a1,a2,a3]

def strip : Bytes → Bytes
  | [] => []
  | x::xs => if x = 10 then xs else strip xs

theorem skip_header {xs ys : Bytes} (h : (10 : UInt8) ∉ xs) :
    strip (xs ++ 10::ys) = ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.cons_append,strip,if_neg (Ne.symm h.1),ih h.2]

theorem stripped (q) : strip (wire q) = q.flatMap clause := by
  apply skip_header
  simp [List.mem_flatMap,not_lf]

theorem bits_delimited {a b : Atom} {x y : Bytes} {d : UInt8}
    (zero : d ≠ 48) (one : d ≠ 49)
    (eq : bits a ++ d::x = bits b ++ d::y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa [bits] using eq
    | cons f bs => cases f <;> simp [bits,digit,zero,one] at eq
  | cons f as ih =>
    cases b with
    | nil => cases f <;> simp [bits,digit,Ne.symm zero,Ne.symm one] at eq
    | cons g bs =>
      change digit f :: (bits as ++ d::x) = digit g :: (bits bs ++ d::y) at eq
      obtain ⟨fg,suf⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih suf
      have same : f = g := by cases f <;> cases g <;> simp_all [digit]
      exact ⟨by rw [same],rfl⟩

end SolverHost.CNF
