import DirectoryHost.Witness

namespace DigestHost
abbrev Bytes := List UInt8

inductive Kind where
  | sha256 | sha512
  deriving Repr, DecidableEq

def Kind.name : Kind → String
  | .sha256 => "crypto_sha256"
  | .sha512 => "crypto_sha512"

def Kind.octets : Kind → Nat
  | .sha256 => 4
  | .sha512 => 8

def Kind.block (k : Kind) := 16 * k.octets
def Kind.size (k : Kind) := 8 * k.octets
def Kind.rounds : Kind → Nat
  | .sha256 => 64
  | .sha512 => 80

/-- Big endian bytes of a fixed-width unsigned value. -/
def encode : Nat → Nat → Bytes
  | 0, _ => []
  | m+1, x => encode m (x / 256) ++ [x.toUInt8]

def unsigned (xs : Bytes) := xs.foldl (fun x b => x * 256 + b.toNat) 0

theorem width (m x) : (encode m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [encode,ih]

theorem roundtrip (m x : Nat) (fits : x < 256 ^ m) : unsigned (encode m x) = x := by
  induction m generalizing x with
  | zero => have : x = 0 := by simpa using fits
            subst x; rfl
  | succ m ih =>
    rw [Nat.pow_succ] at fits
    have fit : x / 256 < 256 ^ m := (Nat.div_lt_iff_lt_mul (by decide)).mpr fits
    have h := ih _ fit
    unfold unsigned at *
    rw [encode,List.foldl_append,h]
    simp [Nat.toUInt8,Nat.mul_comm]
    omega

def blocks (k : Kind) (n : Nat) := (n + 2 * k.octets) / k.block + 1

def zeros (k : Kind) (n : Nat) := blocks k n * k.block - (n + 1 + 2 * k.octets)

/-- RFC 6234 section 4 for whole bytes. The bit count is that of the
    original message, even when the suffix needs a second block. -/
def pad (k : Kind) (xs : Bytes) :=
  xs ++ [128] ++ List.replicate (zeros k xs.length) 0 ++
    encode (2*k.octets) (8*xs.length)

theorem minimal (k n) :
    zeros k n < k.block ∧ n + 1 + zeros k n + 2 * k.octets = blocks k n * k.block ∧
    (blocks k n - 1) * k.block < n + 1 + 2 * k.octets := by
  cases k <;> simp only [zeros,blocks,Kind.block,Kind.octets] <;> omega

theorem padded (k xs) : (pad k xs).length = blocks k xs.length * k.block := by
  simpa only [pad,List.length_append,List.length_replicate,width,List.length_cons,List.length_nil]
    using (minimal k xs.length).2.1

theorem preserved (k xs) : (pad k xs).take xs.length = xs := by
  simp [pad,List.append_assoc]

theorem length_field (k : Kind) {xs : Bytes} (ok : xs.length ≤ FileWrite.bodyCap) :
    unsigned ((pad k xs).drop (xs.length + 1 + zeros k xs.length)) = 8 * xs.length := by
  have len : (xs ++ [128] ++ List.replicate (zeros k xs.length) 0).length =
      xs.length + 1 + zeros k xs.length := by simp; omega
  rw [pad,List.drop_left' len]
  apply roundtrip
  unfold FileWrite.bodyCap at ok
  cases k <;> simp [Kind.octets] <;> omega

def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0,_ => []
  | b+1,xs => xs.take n :: chunks n b (xs.drop n)

theorem exact_chunks {n b : Nat} {xs : Bytes} (size : xs.length = b * n) :
    (chunks n b xs).flatten = xs ∧ (chunks n b xs).length = b ∧
    ∀ block ∈ chunks n b xs, block.length = n := by
  induction b generalizing xs with
  | zero =>
    simp at size
    simp [size,chunks]
  | succ b ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨flat,count,all⟩ := ih (xs:=xs.drop n) (by rw [List.length_drop]; omega)
    simp [chunks,flat,count,List.length_take_of_le (show n ≤ xs.length by omega)]
    exact all

/-- Tail recursion keeps the evaluator stack independent of message length. -/
def collect (n : Nat) : Nat → Bytes → List Bytes → List Bytes
  | 0, _, acc => acc.reverse
  | b+1, xs, acc => collect n b (xs.drop n) (xs.take n :: acc)

theorem collects (n b xs acc) :
    collect n b xs acc = acc.reverse ++ chunks n b xs := by
  induction b generalizing xs acc with
  | zero => simp [collect,chunks]
  | succ b ih => simp only [collect,ih,List.reverse_cons,List.append_assoc,chunks,List.cons_append,
      List.nil_append]

def message (k : Kind) (xs : Bytes) := collect k.block (blocks k xs.length) (pad k xs) []

theorem parsed (k xs) : (message k xs).flatten = pad k xs ∧
    (message k xs).length = blocks k xs.length ∧
    ∀ block ∈ message k xs, block.length = k.block := by
  simp only [message,collects,List.reverse_nil,List.nil_append]
  exact exact_chunks (padded k xs)

end DigestHost
