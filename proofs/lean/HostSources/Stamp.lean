import HostSources.Image

namespace HostSources.Stamp

inductive Event where
  | sample
  | allocate (n : Nat)
  | store (ptr : Nat) (byte : UInt8)
  deriving DecidableEq, Repr

/-- The fixed clock code uses zero extension for narrow operands.
    Interpret address bits and record each effect in program order.
    Supply the observed time bits and allocation pointer separately. -/
structure Machine where
  atLocal : Nat → UInt64
  stack : List UInt64
  events : List Event

def start (a b : UInt64) : Machine :=
  ⟨fun n => if n = 0 then a else if n = 1 then b else 0,[],[]⟩

def signedShift (x y : UInt64) :=
  UInt64.ofBitVec (x.toBitVec.sshiftRight (y.toNat % 64))

def apply (now : UInt64) (p : UInt32) (f : Machine) (op : Op) : Option Machine :=
  match op,f.stack with
  | .ffi,s => some ⟨f.atLocal,now :: s,f.events ++ [.sample]⟩
  | .alloc,n :: s => some ⟨f.atLocal,p.toUInt64 :: s,f.events ++ [.allocate n.toUInt32.toNat]⟩
  | .get n,s => some {f with stack := f.atLocal n :: s}
  | .set n,x :: s => some
      ⟨fun m => if m = n then x else f.atLocal m,s,f.events⟩
  | .w n,s => some {f with stack := UInt64.ofNat n :: s}
  | .wrap,x :: s => some {f with stack := x.toUInt32.toUInt64 :: s}
  | .extend,x :: s => some {f with stack := x :: s}
  | .mul,x :: y :: s => some {f with stack := (y * x) :: s}
  | .add,x :: y :: s => some {f with stack := (y + x) :: s}
  | .mask,x :: y :: s => some {f with stack := (y &&& x) :: s}
  | .shr,x :: y :: s => some {f with stack := signedShift y x :: s}
  | .store,x :: y :: s => some ⟨f.atLocal,s,f.events ++ [.store y.toNat x.toUInt8]⟩
  | _,_ => none

def exec (now : UInt64) (p : UInt32) (f : Machine) : List Op → Option Machine
  | [] => some f
  | o :: os => (apply now p f o).bind (fun y => exec now p y os)

def run (a b t : UInt64) (p : UInt32) : Option (List Event × Nat) := do
  let endState ← exec t p (start a b) (code .clock)
  let [out] := endState.stack | none
  return (endState.events,out.toNat)

def address (p : UInt32) (k : Nat) :=
  (p.toUInt64 + UInt64.ofNat k).toUInt32.toNat

def octet (t : UInt64) (k : Nat) :=
  ((if k = 0 then t else signedShift t (UInt64.ofNat (k*8))) &&& 255).toUInt8

def stores (p : UInt32) (t : UInt64) :=
  (List.range 8).map fun k => Event.store (address p k) (octet t k)

def packed (p : UInt32) := (p.toUInt64 * 4294967296 + 8).toNat

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem stack (a b t p) :
    run a b t p = some ([.sample,.allocate 8] ++ stores p t,packed p) := by rfl

theorem location (p : UInt32) (k : Nat) (low : p.toNat < 2147483648) (bound : k < 8) :
    address p k = p.toNat + k := by
  rw [address,UInt64.toNat_toUInt32,UInt64.toNat_add,UInt32.toNat_toUInt64,UInt64.toNat_ofNat']
  omega

theorem packed_ok (p : UInt32) (low : p.toNat < 2147483648) :
    packed p = (KeyValue.pack p.toNat 8).toNat := by
  rw [packed,UInt64.toNat_add,UInt64.toNat_mul,UInt32.toNat_toUInt64]
  change (p.toNat * 4294967296 % 2^64 + 8) % 2^64 = (Int.ofNat (p.toNat * 4294967296 + 8)).toNat
  change _ = p.toNat * 4294967296 + 8
  omega

end HostSources.Stamp
