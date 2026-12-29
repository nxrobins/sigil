import BufferWasm.Simulation

namespace BufferWasm
open BufferCore

def Witness (t : Tool) (xs : Array UInt8) (b : Nat) (w : Store) : Prop :=
  ∃ k i, let u := cut t xs b k i
         let a := BufferTyped.execute (BufferTyped.source t) xs b k
         w = memory u.world ∧ Legal xs b u.world ∧ Protected xs b u.world ∧
           ¬Failed u ∧ w.bump ≤ t.ptr xs + xs.size ∧ w.bump ≤ 10240 ∧
           ((∃ n, BufferTyped.view (BufferTyped.partialTick a n) = BufferTyped.observe u) ∨
            BufferTyped.view (BufferTyped.tick a) = BufferTyped.observe u)

theorem protected_prefix {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b n : Nat) : Witness t xs b (walk n (machine t xs b)).store := by
  obtain ⟨k,i,eq⟩ := prefix_explained air hx b n
  have safe := air.instructions xs hx b k i true
  have cap := air.allocation xs hx b k i true
  rw [eq]
  exact ⟨k,i,rfl,safe.1,safe.2.1,safe.2.2,cap.1,Nat.le_trans cap.1 cap.2,
    BufferTyped.from_air t xs hx b k i true⟩

theorem ordered (v : VM) (i j : Nat) (le : i ≤ j) :
    ∃ more, more ++ (walk i v).store.log = (walk j v).store.log := by
  have h := monotone (j-i) (walk i v)
  rw [←compose,Nat.add_sub_of_le le] at h
  rcases h with eq|lt
  · exact ⟨[],by rw [eq,List.nil_append]⟩
  exact lt.2

-- Every reachable halt is the same one. In particular no malformed
-- stack, out-of-page address, unsupported import or failed allocation
-- can occur along a prefix in this host model.
theorem unique_halt {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    {b n z w} (h : walk n (machine t xs b) = .halt z w) :
    z = finalResult t xs b ∧ w = memory (finalWorld t xs b) := by
  have done := finite air hx b (n+time t xs b (t.clock xs)) (Nat.le_add_left ..)
  rw [compose,h,halted] at done
  exact VM.halt.inj done

theorem no_trap {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b n : Nat) (w : Store) :
    walk n (machine t xs b) ≠ .halt .trap w ∧
    ∀ j, walk n (machine t xs b) ≠ .halt (.forbidden j) w := by
  constructor
  · intro h
    have eq := (unique_halt air hx h).1
    unfold finalResult at eq
    split at eq <;> contradiction
  · intro j h
    have eq := (unique_halt air hx h).1
    unfold finalResult at eq
    split at eq <;> contradiction

theorem calls {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    {b n j k ls r stack w}
    (h : walk n (machine t xs b) = .live ⟨.op (.call j) k,ls⟩ r stack w) :
    j = 0 ∨ j = 4 := by
  apply Classical.byContradiction
  intro bad
  apply (no_trap air hx b (n+1) w).2 j
  rw [compose,h]
  change action (.call j) ⟨k,ls⟩ r stack w = _
  match j with
  | 0 | 4 => omega
  | 1 | 2 | 3 | _+5 => rfl

def extract (w : Store) (v : Word) : Option (Array UInt8) := do
  guard (v.toNat < 2^63)
  let ptr := v.toNat / 2^32
  let n := v.toNat % 2^32
  if n = 0 then return #[]
  guard (n ≤ 5242880 ∧ ptr+n ≤ 65536)
  return Array.ofFn (fun i : Fin n => w.page (ptr+i.val))

theorem extract_ok {w v ys} (h : output w.heap v = some ys) :
    extract (memory w) v = some ys := by
  unfold output at h
  split at h
  · rename_i pos
    unfold slice at h
    by_cases empty : v.toNat % 2^32 = 0
    · simp [empty] at h
      simp [extract,guard,pos,empty,h]
    by_cases cap : v.toNat % 2^32 ≤ 5242880 ∧ v.toNat / 2^32 + v.toNat % 2^32 ≤ 65536
    · by_cases init : ∀ i : Fin (v.toNat % 2^32),
          (w.heap.read (v.toNat / 2^32 + i.val)).isSome
      · simp [empty,guard,cap,init] at h
        rw [←h]
        simp [extract,guard,pos,empty,cap]
        apply congrArg Array.ofFn
        funext i
        specialize init i
        simp only [memory,Heap.read] at init ⊢
        split <;> simp_all
      · simp [guard,empty,cap,init] at h; contradiction
    · simp [guard,empty,cap] at h; contradiction
  · contradiction

end BufferWasm
