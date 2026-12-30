import Std

namespace ReadRuntime

/-- Normal successors in the printed Rust MIR. The list flag is fixed to
    false at the checked call. Rust Result has two inhabited variants.
    The two other arms and unwinding are outside the interpreter. -/
inductive Block where
  | copyPath (next : Nat)
  | tryText (next : Nat)
  | testText (first second : Nat)
  | unreachable
  | canonicalize (next : Nat)
  | badPath (next : Nat)
  | mapLookup (next : Nat)
  | tryLookup (next : Nat)
  | testLookup (first second : Nat)
  | roots (next : Nat)
  | missing (next : Nat)
  | borrowPath (next : Nat)
  | grant (next : Nat)
  | testGrant (first second : Nat)
  | readArm (next : Nat)
  | deniedArm (next : Nat)
  | label (next : Nat)
  | errorCode (next : Nat)
  | logDeny (next : Nat)
  | deny (next : Nat)
  | readFile (next : Nat)
  | mapRead (next : Nat)
  | tryRead (next : Nat)
  | testRead (first second : Nat)
  | toVector (next : Nat)
  | failedRead (next : Nat)
  | length (next : Nat)
  | testLength (first second : Nat)
  | tooLarge (next : Nat)
  | asSlice (next : Nat)
  | output (next : Nat)
  | dropVec (next : Nat)
  | finishOutput (next : Nat)
  | clearPath (next : Nat)
  | clearString (next : Nat)
  | done
  | dropPath (next : Nat)
  | testDrop (first second : Nat)
  | lookupReturn (next : Nat)
  | readReturn (next : Nat)
  deriving Repr, DecidableEq

abbrev Code := Nat → Option Block

def code : Code
  | 0 => some (.copyPath 1)
  | 1 => some (.tryText 2)
  | 2 => some (.testText 4 5)
  | 3 => some (.unreachable)
  | 4 => some (.canonicalize 6)
  | 5 => some (.badPath 64)
  | 6 => some (.mapLookup 7)
  | 7 => some (.tryLookup 8)
  | 8 => some (.testLookup 9 10)
  | 9 => some (.roots 11)
  | 10 => some (.missing 79)
  | 11 => some (.borrowPath 12)
  | 12 => some (.grant 13)
  | 13 => some (.testGrant 15 14)
  | 14 => some (.readArm 22)
  | 15 => some (.deniedArm 17)
  | 17 => some (.label 18)
  | 18 => some (.errorCode 19)
  | 19 => some (.logDeny 20)
  | 20 => some (.deny 74)
  | 22 => some (.readFile 51)
  | 51 => some (.mapRead 52)
  | 52 => some (.tryRead 53)
  | 53 => some (.testRead 54 55)
  | 54 => some (.toVector 56)
  | 55 => some (.failedRead 81)
  | 56 => some (.length 57)
  | 57 => some (.testLength 59 58)
  | 58 => some (.tooLarge 74)
  | 59 => some (.asSlice 60)
  | 60 => some (.output 61)
  | 61 => some (.dropVec 62)
  | 62 => some (.finishOutput 65)
  | 63 => some (.clearPath 64)
  | 64 => some (.clearString 65)
  | 65 => some (.done)
  | 73 => some (.dropPath 63)
  | 74 => some (.testDrop 63 73)
  | 79 => some (.lookupReturn 63)
  | 81 => some (.readReturn 74)
  | _ => none

def label (n : Nat) := "bb" ++ toString n

/-- Emit every statement, move, constant, branch, drop and unwind
    annotation in each selected block. Only normal successor labels
    vary. Block bodies exclude the numbered header and closing brace. -/
def render : Block → String
  | .copyPath x =>
      "        _77 = const false;\n" ++
      "        _76 = const false;\n" ++
      "        _7 = &(*_1);\n" ++
      "        _6 = Guest::<'_>::string(move _7, copy _2, const ephemeral::MAX_FFI_STRING_BYTES) -> [return: " ++ label x ++ ", unwind continue];"
  | .tryText x =>
      "        _5 = <std::result::Result<std::string::String, u32> as std::ops::Try>::branch(move _6) -> [return: " ++ label x ++ ", unwind continue];"
  | .testText x y =>
      "        _8 = discriminant(_5);\n" ++
      "        switchInt(move _8) -> [0: " ++ label x ++ ", 1: " ++ label y ++ ", otherwise: bb3];"
  | .unreachable =>
      "        unreachable;"
  | .canonicalize x =>
      "        _10 = move ((_5 as Continue).0: std::string::String);\n" ++
      "        _77 = const true;\n" ++
      "        _4 = move _10;\n" ++
      "        _77 = const false;\n" ++
      "        _15 = move _4;\n" ++
      "        _14 = canonicalize::<std::string::String>(move _15) -> [return: " ++ label x ++ ", unwind: bb78];"
  | .badPath x =>
      "        _9 = copy ((_5 as Break).0: std::result::Result<std::convert::Infallible, u32>);\n" ++
      "        _0 = <std::result::Result<i64, u32> as FromResidual<std::result::Result<Infallible, u32>>>::from_residual(copy _9) -> [return: " ++ label x ++ ", unwind continue];"
  | .mapLookup x =>
      "        _13 = std::result::Result::<PathBuf, std::io::Error>::map_err::<u32, {closure@crates/sigil-runtime/src/ephemeral.rs:1388:56: 1388:59}>(move _14, const ZeroSized: {closure@crates/sigil-runtime/src/ephemeral.rs:1388:56: 1388:59}) -> [return: " ++ label x ++ ", unwind: bb78];"
  | .tryLookup x =>
      "        _12 = <std::result::Result<PathBuf, u32> as std::ops::Try>::branch(move _13) -> [return: " ++ label x ++ ", unwind: bb78];"
  | .testLookup x y =>
      "        _16 = discriminant(_12);\n" ++
      "        switchInt(move _16) -> [0: " ++ label x ++ ", 1: " ++ label y ++ ", otherwise: bb3];"
  | .roots x =>
      "        _18 = move ((_12 as Continue).0: std::path::PathBuf);\n" ++
      "        _76 = const true;\n" ++
      "        _11 = move _18;\n" ++
      "        _21 = &(*_1);\n" ++
      "        _20 = Guest::<'_>::grants(move _21) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .missing x =>
      "        _17 = copy ((_12 as Break).0: std::result::Result<std::convert::Infallible, u32>);\n" ++
      "        _0 = <std::result::Result<i64, u32> as FromResidual<std::result::Result<Infallible, u32>>>::from_residual(copy _17) -> [return: " ++ label x ++ ", unwind: bb78];"
  | .borrowPath x =>
      "        _23 = &_11;\n" ++
      "        _22 = <PathBuf as Deref>::deref(copy _23) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .grant x =>
      "        _19 = IoGrants::fs_read_allowed(copy _20, copy _22) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .testGrant x y =>
      "        switchInt(move _19) -> [0: " ++ label x ++ ", otherwise: " ++ label y ++ "];"
  | .readArm x =>
      "        switchInt(copy _3) -> [0: " ++ label x ++ ", otherwise: bb21];"
  | .deniedArm x =>
      "        switchInt(copy _3) -> [0: " ++ label x ++ ", otherwise: bb16];"
  | .label x =>
      "        _25 = const \"fs_read\";\n" ++
      "        goto -> " ++ label x ++ ";"
  | .errorCode x =>
      "        _26 = pack_error(const 403_u32) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .logDeny x =>
      "        _24 = shim_exit(move _25, move _26, const 0_u32) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .deny x =>
      "        _0 = std::result::Result::<i64, u32>::Err(const 403_u32);\n" ++
      "        goto -> " ++ label x ++ ";"
  | .readFile x =>
      "        _76 = const false;\n" ++
      "        _66 = move _11;\n" ++
      "        _65 = std::fs::read::<PathBuf>(move _66) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .mapRead x =>
      "        _64 = std::result::Result::<Vec<u8>, std::io::Error>::map_err::<u32, {closure@crates/sigil-runtime/src/ephemeral.rs:1408:41: 1408:44}>(move _65, const ZeroSized: {closure@crates/sigil-runtime/src/ephemeral.rs:1408:41: 1408:44}) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .tryRead x =>
      "        _63 = <std::result::Result<Vec<u8>, u32> as std::ops::Try>::branch(move _64) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .testRead x y =>
      "        _67 = discriminant(_63);\n" ++
      "        switchInt(move _67) -> [0: " ++ label x ++ ", 1: " ++ label y ++ ", otherwise: bb3];"
  | .toVector x =>
      "        _69 = move ((_63 as Continue).0: std::vec::Vec<u8>);\n" ++
      "        _27 = move _69;\n" ++
      "        goto -> " ++ label x ++ ";"
  | .failedRead x =>
      "        _68 = copy ((_63 as Break).0: std::result::Result<std::convert::Infallible, u32>);\n" ++
      "        _0 = <std::result::Result<i64, u32> as FromResidual<std::result::Result<Infallible, u32>>>::from_residual(copy _68) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .length x =>
      "        _72 = &_27;\n" ++
      "        _71 = Vec::<u8>::len(move _72) -> [return: " ++ label x ++ ", unwind: bb66];"
  | .testLength x y =>
      "        _70 = Gt(move _71, const ephemeral::MAX_FS_READ_BYTES);\n" ++
      "        switchInt(move _70) -> [0: " ++ label x ++ ", otherwise: " ++ label y ++ "];"
  | .tooLarge x =>
      "        _0 = std::result::Result::<i64, u32>::Err(const 413_u32);\n" ++
      "        drop(_27) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .asSlice x =>
      "        _74 = &_27;\n" ++
      "        _73 = <Vec<u8> as Deref>::deref(copy _74) -> [return: " ++ label x ++ ", unwind: bb66];"
  | .output x =>
      "        _75 = std::option::Option::<&str>::None;\n" ++
      "        _0 = Guest::<'_>::output(copy _1, copy _73, move _75) -> [return: " ++ label x ++ ", unwind: bb66];"
  | .dropVec x =>
      "        drop(_27) -> [return: " ++ label x ++ ", unwind: bb76];"
  | .finishOutput x =>
      "        _76 = const false;\n" ++
      "        _77 = const false;\n" ++
      "        goto -> " ++ label x ++ ";"
  | .clearPath x =>
      "        _76 = const false;\n" ++
      "        goto -> " ++ label x ++ ";"
  | .clearString x =>
      "        _77 = const false;\n" ++
      "        goto -> " ++ label x ++ ";"
  | .done =>
      "        return;"
  | .dropPath x =>
      "        drop(_11) -> [return: " ++ label x ++ ", unwind: bb78];"
  | .testDrop x y =>
      "        switchInt(copy _76) -> [0: " ++ label x ++ ", otherwise: " ++ label y ++ "];"
  | .lookupReturn x =>
      "        goto -> " ++ label x ++ ";"
  | .readReturn x =>
      "        goto -> " ++ label x ++ ";"

abbrev Listing := List (Nat × String)
def listing : Listing :=
  (List.range 82).filterMap fun n => (code n).map fun op => (n,render op)

def blockCheck (raw : Listing) : Bool := decide (raw = listing)

theorem numbered : listing.map Prod.fst = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,22,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,73,74,79,81] := by decide +kernel

theorem matches_listing {raw} : blockCheck raw = true ↔ raw = listing := by
  simp [blockCheck]

end ReadRuntime
