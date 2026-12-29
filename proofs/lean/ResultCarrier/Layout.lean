import ResultOrigin.Audit

namespace ResultCarrier
open Fallible
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Mask where
  low : Bool
  high : Bool
  digit : Bool
  pair : Bool
  deriving DecidableEq

def bare : Mask := ⟨false,false,false,false⟩

def syntaxCodes (m : Mask) :=
  [m.low, m.high, m.digit, m.pair].map fun q => if q then 206 else 205

theorem syntax_injective {m n} (h : syntaxCodes m = syntaxCodes n) : m = n := by
  have faithful (b c : Bool) (e : (if b then 206 else 205 : Nat) =
      (if c then 206 else 205)) : b = c := by cases b <;> cases c <;> simp_all
  cases m; cases n
  simp only [syntaxCodes,List.map_cons,List.map_nil,List.cons.injEq] at h
  obtain ⟨a,b,c,d,_⟩ := h
  rw [faithful _ _ a,faithful _ _ b,faithful _ _ c,faithful _ _ d]

-- The first use fixes the raw registry row. In these programs the two
-- error literals have distinct raw types but the same normalized key.
inductive Arg where
  | hole | word | one | two
  deriving DecidableEq

def Arg.code : Arg → Nat
  | .hole => 0 | .word => 1 | .one => 2 | .two => 3

def Arg.norm : Arg → Arg
  | .hole => .hole
  | _ => .word

def Arg.width (x : Arg) := 8 * x.norm.code
abbrev Args := Arg × Arg

def normalize (p : Args) : Args := (p.1.norm,p.2.norm)
def slots (ok : Bool) : Args := if ok then (.word,.hole) else (.hole,.word)
def key (ok : Bool) := (!ok).toNat

def demands (m : Mask) : Bool → List Args
  | false => (if m.low then [(.hole,.one)] else []) ++
             (if m.high then [(.hole,.two)] else [])
  | true => (if m.digit then [(.word,.hole)] else []) ++
            (if m.pair then [(.word,.hole)] else [])

def events : List Args → List (ResultOrigin.Event Args)
  | [] => []
  | x::xs => .first (normalize x) :: xs.map fun a => .reuse (normalize a)

def resolved (m ok) := ResultOrigin.run none (events (demands m ok))

theorem registration (m ok) :
    resolved m ok = ((demands m ok).head?.map normalize) ∧
    resolved m ok = (if (demands m ok).isEmpty then none else some (slots ok)) := by
  rcases m with ⟨l,h,d,p⟩
  cases ok <;> cases l <;> cases h <;> cases d <;> cases p <;> decide +kernel

theorem layout {m ok a} (h : resolved m ok = some a) :
    a = slots ok ∧ 4 + max a.1.width a.2.width = 12 ∧
    (if ok then a.1.width else a.2.width) = 8 ∧
    (if ok then a.2.width else a.1.width) = 0 ∧
    key ok ≠ key (!ok) := by
  rw [(registration m ok).2] at h
  split at h
  · contradiction
  cases Option.some.inj h
  cases ok <;> decide +kernel

def table (m : Mask) (normalized : Bool) : List Nat :=
  let items := [false,true].filterMap fun ok =>
    let entry := if normalized then resolved m ok else (demands m ok).head?
    entry.map fun a => [key ok, a.1.code, a.2.code]
  items.length :: items.flatten

def ownerRow (o m) := ResultOrigin.expected o ++ table m true

def header (qualified ok : Bool) : List Nat :=
  if qualified then [30,key ok,key ok,(slots ok).1.code,(slots ok).2.code]
  else [9,ok.toNat]

-- Read the ordinal only in conjunction with the instance key, its
-- normalized argument pair and the previously checked registration.
def readTag (m : Mask) : List Nat → Option Bool
  | [9,0] => some false
  | [9,1] => some true
  | [30,i,k,a,b] =>
    let ok := i == 0
    if i = key ok ∧ k = i ∧ resolved m ok = some (slots ok) ∧
       a = (slots ok).1.code ∧ b = (slots ok).2.code then some ok else none
  | _ => none

theorem qualified_iff {m i k a b ok} :
    readTag m [30,i,k,a,b] = some ok ↔
      i = key ok ∧ k = i ∧ resolved m ok = some (slots ok) ∧
      a = (slots ok).1.code ∧ b = (slots ok).2.code := by
  simp only [readTag]
  split
  · rename_i h
    constructor
    · rintro he
      cases Option.some.inj he
      exact h
    · rintro ⟨e,_⟩
      rw [e]
      cases ok <;> rfl
  · rename_i h
    constructor
    · simp
    · intro e
      have hi : (i == 0) = ok := by rw [e.1]; cases ok <;> rfl
      rw [hi] at h
      contradiction

theorem sites (m : Mask) :
    readTag m (header m.low false) = some false ∧
    readTag m (header m.high false) = some false ∧
    readTag m (header m.digit true) = some true ∧
    readTag m (header m.pair true) = some true := by
  rcases m with ⟨l,h,d,p⟩
  cases l <;> cases h <;> cases d <;> cases p <;> decide +kernel

-- Only constructor nodes and the ordered registry suffix vary.
def program (o : Order) (l h d p : List Nat) : List Nat :=
  let body := [2,0,1,22,5,1,0,0,0,48,1,20] ++ l ++ [0,1,1,22,6,1,0,1,0,57,1,20] ++
    h ++ [0,2,1,20] ++ d ++ [4,1,0,2,0,48,3,1,2,3,21,3,10,8,2,1,1,0,21,4,10,8,2,1,2,0,20] ++
    p ++ [2,3,8,1,1,3,0,0,10,1,4,0] ++ entryWords
  [100,0,1] ++ match o with
    | .libraryFirst => [0,0,2,0] ++ idWords ++ [1,2,3] ++ body
    | .toolFirst => [1,0,4] ++ body ++ idWords ++ [0,5,1,0]

def typed (o) (m : Mask) := program o (header m.low false) (header m.high false)
  (header m.digit true) (header m.pair true) ++ [40] ++ table m false

def lowerHeader (m h) := (readTag m h).map (header false)

def translate (o : Order) (m : Mask) (raw : List Nat) : Option (List Nat) := do
  guard (raw = typed o m)
  return program o (← lowerHeader m (header m.low false)) (← lowerHeader m (header m.high false))
    (← lowerHeader m (header m.digit true)) (← lowerHeader m (header m.pair true))

theorem translation (o m raw) :
    translate o m raw = if raw = typed o m then some (typedWords o) else none := by
  obtain ⟨a,b,c,d⟩ := sites m
  by_cases eq : raw = typed o m
  · subst raw
    simp [translate,lowerHeader,a,b,c,d]
    cases o <;> rfl
  simp [translate,eq,guard]

end ResultCarrier
