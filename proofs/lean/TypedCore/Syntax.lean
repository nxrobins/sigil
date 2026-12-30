import Functional.Pilot.Line

/- A typed statement language for the two scanning programs. Names, datatypes,
   mutability, place annotations, block lengths and return flags are all
   present on the wire. Acceptance additionally requires a proved body. -/
namespace TypedCore.Loop
open Functional Pilot

abbrev Wire := List UInt8

inductive Expr where
  | ptr | len | index | byte
  | lit (w : Word)
  | plus (l r : Expr)
  | times (l r : Expr)
deriving DecidableEq, Repr

inductive Operand where
  | pure (e : Expr)
  | load (address : Expr)
deriving DecidableEq, Repr

inductive Block where
  | stop
  | bindIndex (init : Expr) (rest : Block)
  | bindByte (rhs : Operand) (rest : Block)
  | assign (rhs : Expr) (rest : Block)
  | branch (l : Operand) (r : Expr) (yes no rest : Block)
  | loop (l r : Expr) (body rest : Block)
  | ret (value : Expr)
deriving DecidableEq, Repr

def name (ch : UInt8) : Wire := [1,0,0,0,ch]

def Expr.bytes : Expr → Wire
  | .ptr => [0,1] ++ name 112
  | .len => [0,1] ++ name 110
  | .index => [0,1] ++ name 105
  | .byte => [0,1] ++ name 98
  | .lit w => [0,0] ++ little w.toNat
  | .plus l r => [0,2] ++ l.bytes ++ r.bytes
  | .times l r => [0,3] ++ l.bytes ++ r.bytes

def Operand.bytes : Operand → Wire
  | .load e => [0,6] ++ e.bytes
  | .pure e => e.bytes

def Block.size : Block → Nat
  | .stop => 0
  | .ret _ => 1
  | .bindIndex _ k | .bindByte _ k | .assign _ k
  | .branch _ _ _ _ k | .loop _ _ _ k => k.size + 1

def Block.returns : Block → Bool
  | .stop => false
  | .ret _ => true
  | .branch _ _ t f k => (t.returns && f.returns) || k.returns
  | .bindIndex _ k | .bindByte _ k | .assign _ k | .loop _ _ _ k => k.returns

def Block.header (b : Block) : Wire :=
  (if b.returns then 1 else 0) :: (little b.size).take 4

-- The place of i += 1 carries the IntLit(0) annotation of the binding.
-- Its value operand uses the ordinary i64 local tag.
def place : Wire := [2] ++ little 0 ++ [1] ++ name 105

def Block.bodyBytes : Block → Wire
  | .stop => []
  | .ret v => 4 :: v.bytes
  | .bindIndex v k => [0,1] ++ name 105 ++ [0] ++ v.bytes ++ k.bodyBytes
  | .bindByte v k => [0,0] ++ name 98 ++ [0] ++ v.bytes ++ k.bodyBytes
  | .assign v k => [1] ++ place ++ v.bytes ++ k.bodyBytes
  | .branch l r yes no k => [2,1,5] ++ l.bytes ++ r.bytes ++
      yes.header ++ yes.bodyBytes ++ no.header ++ no.bodyBytes ++ k.bodyBytes
  | .loop l r b k => [3,1,4] ++ l.bytes ++ r.bytes ++ b.header ++ b.bodyBytes ++ k.bodyBytes

def prologue : Wire := [1] ++ name 112 ++ name 110

def wire (b : Block) := prologue ++ b.header ++ b.bodyBytes

def readExpr : Nat → Wire → Option (Expr × Wire)
  | 0, _ => none
  | _+1, 0::0::bs => do
    let [n] ← some (unpack (bs.take 8)) | none
    return (.lit (word n), bs.drop 8)
  | _+1, 0::1::1::0::0::0::ch::bs =>
    match ch with
    | 112 => some (.ptr,bs)
    | 110 => some (.len,bs)
    | 105 => some (.index,bs)
    | 98 => some (.byte,bs)
    | _ => none
  | k+1, 0::tag::bs => do
    guard (tag == 2 || tag == 3)
    let (l,bs) ← readExpr k bs
    let (r,bs) ← readExpr k bs
    return (if tag == 2 then .plus l r else .times l r, bs)
  | _, _ => none

def readOperand : Wire → Option (Operand × Wire)
  | 0::6::bs => do
    let (e,bs) ← readExpr 31 bs
    return (.load e,bs)
  | bs => do
    let (e,bs) ← readExpr 32 bs
    return (.pure e,bs)

-- A small cap on each block permits only the low byte of the count.
-- Re-encoding separately checks every guaranteed-return flag.
def readHeader : Wire → Option (Nat × Wire)
  | flag::n::0::0::0::bs =>
    if flag ≤ 1 && n ≤ 16 then some (n.toNat,bs) else none
  | _ => none

def readSeq : Nat → Nat → Wire → Option (Block × Wire)
  | _, 0, bs => some (.stop,bs)
  | 0, _, _ => none
  | _+1, 1, 4::bs => do
    let (e,bs) ← readExpr 32 bs
    return (.ret e,bs)
  | k+1, n+1, 0::1::1::0::0::0::105::0::bs => do
    let (e,bs) ← readExpr 32 bs
    let (rest,bs) ← readSeq k n bs
    return (.bindIndex e rest,bs)
  | k+1, n+1, 0::0::1::0::0::0::98::0::bs => do
    let (e,bs) ← readOperand bs
    let (rest,bs) ← readSeq k n bs
    return (.bindByte e rest,bs)
  | k+1, n+1, 1::bs => do
    guard (bs.take place.length = place)
    let (e,bs) ← readExpr 32 (bs.drop place.length)
    let (rest,bs) ← readSeq k n bs
    return (.assign e rest,bs)
  | k+1, n+1, 2::1::5::bs => do
    let (l,bs) ← readOperand bs
    let (r,bs) ← readExpr 32 bs
    let (m,bs) ← readHeader bs
    let (yes,bs) ← readSeq k m bs
    let (j,bs) ← readHeader bs
    let (no,bs) ← readSeq k j bs
    let (rest,bs) ← readSeq k n bs
    return (.branch l r yes no rest,bs)
  | k+1, n+1, 3::1::4::bs => do
    let (l,bs) ← readExpr 32 bs
    let (r,bs) ← readExpr 32 bs
    let (m,bs) ← readHeader bs
    let (body,bs) ← readSeq k m bs
    let (rest,bs) ← readSeq k n bs
    return (.loop l r body rest,bs)
  | _, _, _ => none

def parseBody (raw : Wire) : Option Block := do
  let (n,bs) ← readHeader (raw.drop prologue.length)
  let (b,[]) ← readSeq 32 n bs | none
  return b

def read (raw : Wire) : Option Block :=
  if raw.length ≤ 4096 then
    match parseBody raw with
    | some b => if raw = wire b then some b else none
    | none => none
  else none

theorem read_exact {raw : Wire} {b : Block} (h : read raw = some b) :
    raw.length ≤ 4096 ∧ parseBody raw = some b ∧ raw = wire b := by
  unfold read at h
  split at h
  · rename_i cap
    split at h
    · rename_i body eq
      split at h
      · rename_i exactBytes
        cases h
        exact ⟨cap,eq,exactBytes⟩
      · contradiction
    · contradiction
  · contradiction

def pack (e : Expr) := Expr.plus (.times .ptr (.lit 4294967296)) e
def inputByte := Operand.load (.plus .ptr .index)
def increment := Expr.plus .index (.lit 1)

def iteration : Layout → Block
  | .normal => .branch inputByte (.lit 10) (.ret (.plus (pack .index) (.lit 1)))
      .stop (.assign increment .stop)
  | .early => .bindByte inputByte (.assign increment
      (.branch (.pure .byte) (.lit 10) (.ret (pack .index)) .stop .stop))

def scan (l : Layout) := Block.loop .index .len (iteration l) (.ret (pack .len))

def tool (l : Layout) := Block.bindIndex (.lit 0) (scan l)

end TypedCore.Loop
