import Std

/- The v1 observation fragment. A0 has no inserted debits. Its loop rule
   accounts for one abstract cooperative unit. All indices are zero-based. -/
namespace Functional

abbrev Word := BitVec 64

inductive Ty where
  | i64 | flag
deriving DecidableEq, Repr

inductive Op where
  | lit (dst : Nat) (value : Word)
  | move (dst src : Nat)
  | add (dst lhs rhs : Nat)
  | mul (dst lhs rhs : Nat)
  -- Only for negative witnesses. V1 never admits either operator.
  | sub (dst lhs rhs : Nat)
  | divS (dst lhs rhs : Nat)
  | lt (dst lhs rhs : Nat)
  | eq (dst lhs rhs : Nat)
  | load8 (dst ptr : Nat)
  | ret (src : Nat)
  | jump (next : Nat)
  | loop (cond body exit : Nat)
  | branch (cond yes no merge : Nat)
deriving DecidableEq, Repr

structure Program where
  types : List Ty
  blocks : List (List Op)
deriving DecidableEq, Repr

def Op.terminal : Op → Bool
  | .ret _ | .jump _ | .loop .. | .branch .. => true
  | _ => false

def Op.checked (ts : List Ty) (n : Nat) : Op → Bool
  | .sub .. | .divS .. => false
  | .lit x _ => decide (2 ≤ x ∧ ts[x]? = some .i64)
  | .move x y | .load8 x y => decide (2 ≤ x ∧ ts[x]? = some .i64 ∧ ts[y]? = some .i64)
  | .add x y z | .mul x y z =>
      decide (2 ≤ x ∧ ts[x]? = some .i64 ∧ ts[y]? = some .i64 ∧ ts[z]? = some .i64)
  | .lt x y z | .eq x y z =>
      decide (2 ≤ x ∧ ts[x]? = some .flag ∧ ts[y]? = some .i64 ∧ ts[z]? = some .i64)
  | .ret x => decide (ts[x]? = some .i64)
  | .jump x => decide (x < n)
  | .loop x y z => decide (ts[x]? = some .flag ∧ y < n ∧ z < n)
  | .branch x y z m => decide (ts[x]? = some .flag ∧ y < n ∧ z < n ∧ m ≤ n)

/-- Exactly one terminator at the end. No implicit fallthrough. -/
def terminated : List Op → Bool
  | [] => false
  | [op] => op.terminal
  | op :: next :: rest => !op.terminal && terminated (next :: rest)

def Program.wf (p : Program) : Bool :=
  decide (p.types.take 2 = [.i64,.i64] ∧ p.types.length ≤ 256 ∧
    0 < p.blocks.length ∧ p.blocks.length ≤ 64 ∧ (p.blocks.map List.length).sum ≤ 1024) &&
    p.blocks.all (fun b => terminated b && b.all (Op.checked p.types p.blocks.length))

theorem entry_exists {p : Program} (h : p.wf = true) :
    2 ≤ p.types.length ∧ ∃ first rest, p.blocks = first :: rest ∧ terminated first = true := by
  simp only [Program.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨ht, _, hb, _⟩, hw⟩ := h
  have hl := congrArg List.length ht
  simp only [List.length_take, List.length_cons, List.length_nil] at hl
  refine ⟨by omega, ?_⟩
  cases he : p.blocks with
  | nil => simp [he] at hb
  | cons b bs => exact ⟨b, bs, rfl, (hw b (by simp [he])).1⟩

theorem checked_operation {p : Program} (h : p.wf = true) {block : List Op}
    (hb : block ∈ p.blocks) {op : Op} (ho : op ∈ block) :
    op.checked p.types p.blocks.length = true := by
  simp only [Program.wf, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.2 block hb).2 op ho

def Op.words : Op → List Nat
  | .lit x v => [0,x,v.toNat,0,0]
  | .move x y => [1,x,y,0,0]
  | .add x y z => [2,x,y,z,0]
  | .mul x y z => [3,x,y,z,0]
  | .lt x y z => [4,x,y,z,0]
  | .eq x y z => [5,x,y,z,0]
  | .load8 x y => [6,x,y,0,0]
  | .ret x => [7,x,0,0,0]
  | .jump x => [8,x,0,0,0]
  | .loop x y z => [9,x,y,z,0]
  | .branch x y z m => [10,x,y,z,m]
  | .sub x y z => [12,x,y,z,0]
  | .divS x y z => [13,x,y,z,0]

def little (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (n / 256^i)

def encode (p : Program) : List UInt8 :=
  let ts := p.types.map fun t => if t = .i64 then 0 else 1
  let bs := p.blocks.flatMap fun b => b.length :: b.flatMap Op.words
  ([1,ts.length] ++ ts ++ [p.blocks.length] ++ bs).flatMap little

-- parse checks byte alignment before unpacking. A sequential traversal
-- also keeps kernel evaluation from repeatedly indexing byte zero onward.
def unpack : List UInt8 → List Nat
  | a::b::c::d::e::f::g::h::rest =>
    (a.toNat + b.toNat * 256 + c.toNat * 256^2 + d.toNat * 256^3 +
     e.toNat * 256^4 + f.toNat * 256^5 + g.toNat * 256^6 + h.toNat * 256^7) :: unpack rest
  | _ => []

def parseOp : List Nat → Option Op
  | [0,x,v,0,0] => some (.lit x (BitVec.ofNat 64 v))
  | [1,x,y,0,0] => some (.move x y)
  | [2,x,y,z,0] => some (.add x y z)
  | [3,x,y,z,0] => some (.mul x y z)
  | [4,x,y,z,0] => some (.lt x y z)
  | [5,x,y,z,0] => some (.eq x y z)
  | [6,x,y,0,0] => some (.load8 x y)
  | [7,x,0,0,0] => some (.ret x)
  | [8,x,0,0,0] => some (.jump x)
  | [9,x,y,z,0] => some (.loop x y z)
  | [10,x,y,z,m] => some (.branch x y z m)
  | _ => none

def parseBlocks : Nat → List Nat → Option (List (List Op))
  | 0, [] => some []
  | n+1, len :: rest => do
      guard (len > 0 && len ≤ 1024 && 5*len ≤ rest.length)
      let mut ops := []
      let mut ws := rest
      for _ in [:len] do
        ops := (← parseOp (ws.take 5)) :: ops
        ws := ws.drop 5
      return ops.reverse :: (← parseBlocks n ws)
  | _, _ => none

def parseWords (words : List Nat) : Option Program := do
  let 1 :: n :: rest := words | none
  guard (2 ≤ n && n ≤ 256)
  let ts ← (rest.take n).mapM fun t => match t with
    | 0 => some Ty.i64
    | 1 => some Ty.flag
    | _ => none
  let count :: ws := rest.drop n | none
  guard (count ≤ 64)
  return ⟨ts, ← parseBlocks count ws⟩

def parse (raw : ByteArray) : Option Program :=
  if raw.size ≤ 43544 ∧ raw.size % 8 = 0 then parseWords (unpack raw.data.toList) else none

/-- A decoder failure is never a guest result. No unverified parse is used. -/
def decode (raw : ByteArray) : Option Program :=
  match parse raw with
  | none => none
  | some p => if p.wf && encode p == raw.data.toList then some p else none

theorem decoder_sound {raw : ByteArray} {p : Program} (h : decode raw = some p) :
    p.wf = true ∧ encode p = raw.data.toList := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · cases h
      simp_all
    · contradiction

theorem decode_encoding (p : Program) (hw : p.wf = true)
    (hs : (encode p).length ≤ 43544 ∧ (encode p).length % 8 = 0)
    (hp : parseWords (unpack (encode p)) = some p) :
    decode (encode p).toByteArray = some p := by
  simp [decode, parse, hw, hs, hp]

theorem decode_unique {raw : ByteArray} {p q : Program}
    (h : decode raw = some p) (k : decode raw = some q) : p = q :=
  Option.some.inj (h.symm.trans k)

end Functional
