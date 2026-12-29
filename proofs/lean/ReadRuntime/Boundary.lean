import ReadRuntime.Link

namespace ReadRuntime
open CsvRead

/-- Normal blocks of the two fs_read closures, lookup and transfer
    error maps, root iteration and its predicate, and ABI encoders.
    Their behavior is specified at the call boundary. -/
def helpers : List Listing :=
  [[(0,"        _6 = &_3;\n" ++
          "        _7 = &_4;\n" ++
          "        _5 = {closure@crates/sigil-runtime/src/ephemeral.rs:1588:36: 1588:39} { p: move _6, n: move _7 };\n" ++
          "        _0 = Guest::<'_>::run::<{closure@crates/sigil-runtime/src/ephemeral.rs:1588:36: 1588:39}>(copy _2, move _5) -> [return: bb1, unwind continue];"),
    (1,"        return;")],
   [(0,"        _6 = no_retag copy (_1.0: &i32);\n" ++
          "        _4 = copy (*_6);\n" ++
          "        _7 = no_retag copy (_1.1: &i32);\n" ++
          "        _5 = copy (*_7);\n" ++
          "        _3 = (move _4, move _5);\n" ++
          "        _0 = Guest::<'_>::read_path(copy _2, move _3, const false) -> [return: bb1, unwind continue];"),
    (1,"        return;")],
   [(0,"        _0 = const 404_u32;\n" ++
          "        drop(_2) -> [return: bb1, unwind continue];"),
    (1,"        return;")],
   [(0,"        _0 = const 404_u32;\n" ++
          "        drop(_2) -> [return: bb1, unwind continue];"),
    (1,"        return;")],
   [(0,"        _6 = &((*_1).1: std::vec::Vec<grants::FsGrant>);\n" ++
          "        _5 = <Vec<FsGrant> as Deref>::deref(move _6) -> [return: bb1, unwind continue];"),
    (1,"        _4 = core::slice::<impl [FsGrant]>::iter(copy _5) -> [return: bb2, unwind continue];"),
    (2,"        _3 = &mut _4;\n" ++
          "        _7 = {closure@crates/sigil-runtime/src/grants.rs:273:28: 273:35} { path: copy _2 };\n" ++
          "        _0 = <std::slice::Iter<'_, FsGrant> as Iterator>::any::<{closure@crates/sigil-runtime/src/grants.rs:273:28: 273:35}>(move _3, move _7) -> [return: bb3, unwind continue];"),
    (3,"        return;")],
   [(0,"        _4 = no_retag copy ((*_1).0: &std::path::Path);\n" ++
          "        _3 = &((*_2).0: std::path::PathBuf);\n" ++
          "        _0 = Path::starts_with::<&PathBuf>(copy _4, move _3) -> [return: bb1, unwind continue];"),
    (1,"        return;")],
   [(0,"        _4 = copy _1 as i64 (IntToInt);\n" ++
          "        _5 = const 32_i32 as u32 (IntToInt);\n" ++
          "        _6 = Lt(move _5, const 64_u32);\n" ++
          "        assert(move _6, \"attempt to shift left by `{}`, which would overflow\", const 32_i32) -> [success: bb1, unwind continue];"),
    (1,"        _3 = Shl(move _4, const 32_i32);\n" ++
          "        _7 = copy _2 as i64 (IntToInt);\n" ++
          "        _0 = BitOr(move _3, move _7);\n" ++
          "        return;")],
   [(0,"        _2 = <i64 as From<u32>>::from(copy _1) -> [return: bb1, unwind continue];"),
    (1,"        _3 = Eq(copy _2, const i64::MIN);\n" ++
          "        assert(!move _3, \"attempt to negate `{}`, which would overflow\", copy _2) -> [success: bb2, unwind continue];"),
    (2,"        _0 = Neg(move _2);\n" ++
          "        return;")]]

structure Artifact where
  raw : Listing
  boundary : List Listing
  guest : Image

def check (a : Artifact) :=
  blockCheck a.raw && decide (a.boundary = helpers) && CsvRead.check a.guest

def reference : Artifact := ⟨listing,helpers,image .csv⟩

theorem exact {a} : check a = true ↔ a = reference := by
  cases a
  simp [check,matches_listing,only_original,reference,and_assoc]

/-- This returns a model observation for a supplied partial memory.
    The bridge theorem assumes the input has already been installed. -/
def verify (a : Artifact) (r : Request) (h : Host) (m : Memory) (b : Nat) :
    Option Report := do
  guard (check a)
  if !r.category then return .refused
  guard (h.arena.pages ≤ 256 ∧ r.bump ≤ h.arena.size ∧ b < 18446744073709551616)
  let some arg := copyOut m 1024 r.input.length | none
  guard (arg = r.input)
  run r h m b

theorem mismatch {a} (wrong : a ≠ reference) (r h m b) :
    verify a r h m b = none := by
  have no := Bool.eq_false_iff.mpr (mt exact.mp wrong)
  simp [verify,guard,no]

theorem category {a r} (pass : check a = true) (refuse : r.category = false) (h m b) :
    verify a r h m b = some .refused := by
  simp [verify,pass,refuse,guard]

theorem consistent {a h r m b} (pass : check a = true) (pos : Placed h.arena r m)
    (budget : b < 18446744073709551616) : verify a r h m b = run r h m b := by
  have eq := copy_prefix pos.path r.input.length (Nat.le_refl _)
  rw [List.take_length] at eq
  cases cat : r.category
  · simp [verify,pass,cat,run,guard]
  · simp [verify,pass,cat,guard,pos.limit,pos.allocated,budget,eq]

theorem agrees {a h r m b} (pass : check a = true) (pos : Placed h.arena r m)
    (budget : b < 18446744073709551616) (stable : Stable (h.world r) r) :
    verify a r h m b = replay a.guest r (h.world r) m b := by
  have eq := (only_original.mp (Bool.and_eq_true _ _ |>.mp pass).2)
  rw [consistent pass pos budget,refines pos stable,CsvRead.exact eq pos.path pos.fits budget]

end ReadRuntime
