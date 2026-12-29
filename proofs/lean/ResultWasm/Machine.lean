import ResultWasm.Typing
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Each new allocation seals the previous slot. Only the newest complete
-- record can be projected in this fragment. Stores have separate ticks.
inductive Slot where
  | empty | reserved | tagged (t : Nat) | complete (t x : Nat)
  | single | written (x : Nat)

def Slot.width : Slot → Nat
  | .empty => 0
  | .single | .written _ => 1
  | _ => 12

def Slot.data : Slot → List Nat
  | .empty | .reserved | .single => []
  | .tagged t => little 4 t
  | .complete t x => bytes (.record t x)
  | .written x => [x % 256]

structure Arena where
  prior : List Nat
  ptr : Nat
  slot : Slot

def Arena.bump (a : Arena) := a.ptr + a.slot.width
def Arena.data (a : Arena) := a.prior ++ a.slot.data
def Arena.sealed (a : Arena) := a.slot.data.length = a.slot.width
def Arena.recorded (a : Arena) (t x : Nat) : Arena := ⟨a.data,a.bump,.complete t x⟩
def Arena.output (a : Arena) (x : Nat) : Arena := ⟨a.data,a.bump,.written x⟩
def fresh (xs : Input) : Arena := ⟨[],1024 + xs.length,.empty⟩

inductive Signal where
  | quiet | pay | alloc (n : Nat)
  | read (offset value : Nat)
  | putTag (t : Nat) | putField (x : Nat) | write (x : Nat)
  | tag (t : Nat) | field (value : Nat)
  deriving DecidableEq, Repr

abbrev Tape := List Signal
abbrev Registers := Nat → Nat
def regs (args : List Nat) : Registers := fun n => args[n]?.getD 0
def put (r : Registers) (i v : Nat) : Registers := fun j => if j = i then v else r j

structure Frame where
  pc : Script
  labels : List Script
  locals : Registers
  stack : List Nat

def Frame.push (f : Frame) (n : Nat) := { f with stack := n::f.stack }
def beginFn (o v r args) := Frame.mk (program o v r).code [] (regs args) []

inductive State where
  | live (f : Frame) (callers : List Frame) (mem : Arena)
  | returned (w : Nat) (mem : Arena)
  | initialized (mem : Arena)

def start (o v xs) := State.live (beginFn o v .entry [1024,List.length xs]) [] (fresh xs)

-- A tentative instruction carries the side conditions for this restricted
-- evaluator. They must hold before a transition can be taken. Unknown
-- shapes fail closed. Stack kinds and local indices are checked separately.
structure Proposal where
  signal : Signal
  dest : State
  conditions : List Prop := []

def move (s : State) (e : Signal := .quiet) (checks : List Prop := []) :
    Option Proposal := some ⟨e,s,checks⟩

def choose (t f k : Script) (labels : List Script) (r : Registers)
    (vs : List Nat) (rest : List Frame) (a : Arena) : Option Proposal := do
  let [b] := vs | none
  move (.live ⟨if b = 0 then f else t,k::labels,r,[]⟩ rest a)

def invoke (o : Order) (v : Version) (i : Nat) (k : Frame) (rest : List Frame)
    (a : Arena) : Option Proposal := do
  match i,k.stack with
  | 0,[1] => move (.live { k with stack := [] } rest a) .pay
  | 4,[n] =>
    let slot ← match n with
      | 12 => some Slot.reserved
      | 1 => some Slot.single
      | _ => none
    move (.live { k with stack := [a.bump] } rest ⟨a.data,a.bump,slot⟩)
      (.alloc n) [a.sealed, a.bump + n ≤ 65536]
  | _,args =>
    let target ← resolve o i
    guard (args.length = target.sig.args.length)
    move (.live (beginFn o v target args.reverse) ({ k with stack := [] }::rest) a)

def performAtom (o : Order) (v : Version) (xs : Input) (i : Atom)
    (k : Frame) (rest : List Frame) (a : Arena) : Option Proposal :=
  let advance := fun (s : List Nat) (e : Signal) (c : List Prop) =>
    move (.live { k with stack := s } rest a) e c
  match i,k.stack with
  | .get n,s => advance (k.locals n::s) .quiet []
  | .set n,x::s =>
    move (.live { k with locals := put k.locals n x, stack := s } rest a)
  | .i32 n,s | .i64 n,s => advance (n::s) .quiet []
  | .add,y::x::s => advance ((x+y)::s) .quiet [x+y < 2^64]
  | .mul,y::x::s => advance (scaled x y::s) .quiet [scaled x y < 2^64]
  | .sub,y::x::s => advance ((x-y)::s) .quiet [x < 2^64,y ≤ x]
  | .lt,y::x::s => advance ((decide (x < y)).toNat::s) .quiet [x < 2^63,y < 2^63]
  | .gt,y::x::s => advance ((decide (y < x)).toNat::s) .quiet [x < 2^63,y < 2^63]
  | .eq32,y::x::s => advance ((decide (x = y)).toNat::s) .quiet [x < 2^32,y < 2^32]
  | .eqz,x::s => advance ((decide (x = 0)).toNat::s) .quiet [x < 2^32]
  | .wrap,x::s | .extend,x::s => advance (x::s) .quiet [x < 2^32]
  | .read,p::s => do
    let x ← xs[p-1024]?
    advance (x.val::s) (.read (p-1024) x.val) [1024 ≤ p,p < 65536]
  | .putTag,t::p::s => do
    let .reserved := a.slot | none
    move (.live { k with stack := s } rest { a with slot := .tagged t })
      (.putTag t) [p = a.ptr,t < 2^32]
  | .putField,x::p::s => do
    let .tagged t := a.slot | none
    move (.live { k with stack := s } rest { a with slot := .complete t x })
      (.putField x) [p + 4 = a.ptr + 4,x < 2^64]
  | .write,x::p::s => do
    let .single := a.slot | none
    move (.live { k with stack := s } rest { a with slot := .written x })
      (.write (x%256)) [p = a.ptr]
  | .tag,p::s => do
    let .complete t x := a.slot | none
    advance (t::s) (.tag t) [p = a.ptr,unpack ((bytes (.record t x)).take 4) = t]
  | .field _,p::s => do
    let .complete t x := a.slot | none
    advance (x::s) (.field x)
      [p + 4 = a.ptr + 4,unpack ((bytes (.record t x)).drop 4) = x]
  | .call n,_ => invoke o v n k rest a
  | .ret,[x] =>
    match rest with
    | [] => move (.returned x a)
    | f::fs => move (.live (f.push x) fs a)
  | .ret,[] => match rest with
    | [] => move (.initialized a)
    | _ => none
  | .exitBlock,[] => do
    let pc::outer := k.labels | none
    move (.live { k with pc,labels := outer } rest a)
  | _,_ => none

def propose (o : Order) (v : Version) (xs : Input) : State → Option Proposal
  | .live ⟨pc,l,r,s⟩ rest a =>
    match pc with
    | .step i k => performAtom o v xs i ⟨k,l,r,s⟩ rest a
    | .branch t f k => choose t f k l r s rest a
    | .whenTrue t k => choose t .done k l r s rest a
    | .block b k => move (.live ⟨b,k::l,r,s⟩ rest a)
    | .done => do
      let k::outer := l | none
      move (.live ⟨k,outer,r,s⟩ rest a)
  | _ => none

def Allowed (cs : List Prop) := ∀ c ∈ cs, c

-- Exactly one accepted transition for a given source whenever one exists.
inductive Step (o : Order) (v : Version) (xs : Input) : State → Signal → State → Prop where
  | intro {s e t cs} : propose o v xs s = some ⟨e,t,cs⟩ → Allowed cs → Step o v xs s e t

inductive Path (o : Order) (v : Version) (xs : Input) : State → Tape → State → Prop where
  | nil {s} : Path o v xs s [] s
  | cons {s e t q u} : Step o v xs s e t → Path o v xs t q u → Path o v xs s (e::q) u

theorem deterministic {o v xs s e t f u} (h : Step o v xs s e t) (g : Step o v xs s f u) :
    e = f ∧ t = u := by
  cases h with
  | intro a _ =>
    cases g with
    | intro b _ =>
      rw [a] at b
      exact ⟨congrArg Proposal.signal (Option.some.inj b),congrArg Proposal.dest (Option.some.inj b)⟩

theorem Path.join {o v xs s a t b u} (h : Path o v xs s a t) (g : Path o v xs t b u) :
    Path o v xs s (a ++ b) u := by
  induction h with
  | nil => exact g
  | cons first _ ih => exact .cons first (ih g)

def trial (o : Order) (v : Version) (xs : Input) :
    Nat → State → Option (Tape × State × List Prop)
  | 0,s => some ([],s,[])
  | n+1,s => do
    let p ← propose o v xs s
    let (q,t,cs) ← trial o v xs n p.dest
    return (p.signal::q,t,p.conditions ++ cs)

theorem certified {o v xs s q t} (cs : List Prop)
    (h : trial o v xs q.length s = some (q,t,cs)) (ok : Allowed cs) :
    Path o v xs s q t := by
  induction q generalizing cs s with
  | nil =>
    simp [trial] at h
    rw [h.1]
    exact .nil
  | cons e q ih =>
    cases a : propose o v xs s with
    | none => simp [trial,a] at h
    | some p =>
      cases b : trial o v xs q.length p.dest with
      | none => simp [trial,a,b] at h
      | some z =>
        rcases z with ⟨r,u,d⟩
        simp [trial,a,b] at h
        rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
        exact .cons (.intro a (fun c hc => ok c (List.mem_append_left _ hc)))
          (ih _ b (fun c hc => ok c (List.mem_append_right _ hc)))

end ResultWasm
