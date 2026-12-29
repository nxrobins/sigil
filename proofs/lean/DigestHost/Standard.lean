import DigestHost.Padding

namespace DigestHost

/- Forward byte-oriented reference. Constants and word operations follow
   RFC 6234 sections 5 and 6. Only these two standard algorithms are in scope. -/
namespace Standard

def bits (k : Kind) := 8 * k.octets
def modulus (k : Kind) := 2 ^ bits k

def narrow (k : Kind) (x : Nat) := x % modulus k

def choose (x y z : Nat) := z ^^^ (x &&& (y ^^^ z))
def majority (x y z : Nat) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def rotr (k : Kind) (x n : Nat) :=
  narrow k ((x >>> n) ||| (x <<< (bits k - n)))

def mix (k : Kind) (x a b c : Nat) :=
  rotr k x a ^^^ rotr k x b ^^^ rotr k x c

def small (k : Kind) (x a b c : Nat) :=
  rotr k x a ^^^ rotr k x b ^^^ (x >>> c)

def lower (k : Kind) (x : Nat) :=
  match k with
  | .sha256 => small k x 7 18 3
  | .sha512 => small k x 1 8 7

def upper (k : Kind) (x : Nat) :=
  match k with
  | .sha256 => small k x 17 19 10
  | .sha512 => small k x 19 61 6

def sigmaA (k : Kind) (x : Nat) :=
  match k with
  | .sha256 => mix k x 2 13 22
  | .sha512 => mix k x 28 34 39

def sigmaE (k : Kind) (x : Nat) :=
  match k with
  | .sha256 => mix k x 6 11 25
  | .sha512 => mix k x 14 18 41

/-- For SHA-256 the standard uses the high halves of the first 64 values. -/
def table : List Nat :=
  [0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,
   0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
   0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
   0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,
   0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
   0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
   0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,
   0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
   0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,
   0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
   0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,
   0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
   0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,
   0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
   0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817]

def word : Kind → Nat → Nat
  | .sha256, x => x >>> 32
  | .sha512, x => x

def constants (k : Kind) := (table.take k.rounds).map (word k)

structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def initial (k : Kind) : State :=
  ⟨word k 0x6a09e667f3bcc908,word k 0xbb67ae8584caa73b,
   word k 0x3c6ef372fe94f82b,word k 0xa54ff53a5f1d36f1,
   word k 0x510e527fade682d1,word k 0x9b05688c2b3e6c1f,
   word k 0x1f83d9abfb41bd6b,word k 0x5be0cd19137e2179⟩

def load (k : Kind) (block : Bytes) (i : Fin 16) :=
  unsigned ((block.drop (i.val * k.octets)).take k.octets)

/-- Vector indices carry bounds. Each extension reads exactly the four
    earlier words specified by the recurrence. -/
def expand (k : Kind) (block : Bytes) : (n : Nat) → Vector Nat (16+n)
  | 0 => Vector.ofFn (load k block)
  | n+1 =>
    let prev := expand k block n
    prev.push (narrow k (upper k prev[n+14] + prev[n+9] + lower k prev[n+1] + prev[n]))

def schedule (k : Kind) (block : Bytes) :=
  (expand k block (k.rounds - 16)).toList

def steps (k : Kind) (block : Bytes) := (schedule k block).zip (constants k)

def round (k : Kind) (s : State) (pair : Nat × Nat) : State :=
  let t := s.h + sigmaE k s.e + choose s.e s.f s.g + pair.2 + pair.1
  let u := sigmaA k s.a + majority s.a s.b s.c
  ⟨narrow k (t+u),s.a,s.b,s.c,narrow k (s.d+t),s.e,s.f,s.g⟩

def add (k : Kind) (x y : State) : State :=
  ⟨narrow k (x.a+y.a),narrow k (x.b+y.b),narrow k (x.c+y.c),narrow k (x.d+y.d),
   narrow k (x.e+y.e),narrow k (x.f+y.f),narrow k (x.g+y.g),narrow k (x.h+y.h)⟩

def compress (k : Kind) (s : State) (block : Bytes) :=
  add k s ((steps k block).foldl (round k) s)

def output (k : Kind) (s : State) :=
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap (encode k.octets)

def process (k : Kind) (bs : List Bytes) := bs.foldl (compress k) (initial k)

end Standard

def digest (k : Kind) (xs : Bytes) := Standard.output k (Standard.process k (message k xs))

theorem digest_size (k xs) : (digest k xs).length = k.size := by
  simp [digest,Standard.output,width,Kind.size]
  omega

end DigestHost
