import CodecWasm.Simulation

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (schedule pointer)

def explanation (t : Tool) (xs : Array Byte) (b k : Nat) (u : State) :=
  let a := run (spec t) true (entry t) k (begin xs b)
  u = a ∨ ∃ pc z, a.phase = .live pc ∧ (entry t).blocks[pc]? = some z ∧ Explained (spec t) a z u

theorem implicit_point (t xs b k i) : explanation t xs b k (point t xs b k i) := by
  have same : runAt t xs b k = run (spec t) true (entry t) k (begin xs b) := substitution ..
  unfold explanation point before cut
  cases h : (runAt t xs b k).phase with
  | live pc =>
    cases read : (entry t).blocks[pc]? with
    | none => simp only [Fn.meter,List.getElem?_map,read,Option.map_none]; exact .inl same
    | some z =>
      have meter : (entry t).meter.blocks[pc]? = some z.meter := by simp [Fn.meter,read]
      simp only [meter]
      exact .inr ⟨pc,z,by rw [←same,h],read,cuts ..⟩
  | _ => exact .inl same

theorem input_frame {w : Codec.Air.Store} {a : Nat} (low : a ≥ 1024)
    (hi : a < w.base) : (memory w).page a = w.input[a-1024]?.getD 0 := by
  simp only [memory,page,if_neg (Nat.not_lt.mpr low),if_pos hi]

def Protected (t : Tool) (xs : Array Byte) (b : Nat) (w : Store) :=
  ∃ k i, let s := point t xs b k i
         let a := Codec.Typed.observe t xs b k i
         w = memory s.world ∧ s.world = a.world ∧ explanation t xs b k s ∧
         Allowed t xs b s.world ∧ Clean s ∧ w.bump ≤ 65536 ∧
         (∀ j, j < xs.size → some (w.page (1024+j)) = xs[j]?) ∧
         ∃ tail, (lastStore t xs b).log = tail ++ w.log

theorem secure {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b n : Nat) :
    Protected t xs b (trace t xs b n).store := by
  obtain ⟨k,i,eq⟩ := prefixes hx b n
  have h := (Codec.Typed.connected t).cuts xs b k i
  have a : Allowed t xs b (point t xs b k i).world := every_prefix ..
  obtain ⟨_,space,clean⟩ := prepared hx b k i
  rw [eq]
  refine ⟨k,i,rfl,h.world.symm,implicit_point ..,a,clean,?_,?_,?_⟩
  · let u := (point t xs b k i).world
    change u.base + (u.output.map Array.size).getD 0 ≤ 65536
    cases z : u.output with
    | none => exact space.1
    | some ys => exact space.2 ys z
  · intro j small
    have hi : 1024+j < (point t xs b k i).world.base := by
      rw [Codec.Air.Store.base,a.1]; omega
    rw [input_frame (by omega) hi,a.1]
    simp [Array.getElem?_eq_getElem small]
  have endOk : Codec.Loops.Closed (stopAt t xs b) := by
    intro j; rcases terminal hx b with q|q <;> rw [q] <;> simp
  exact (Codec.Loops.cut_aligned t xs b k i _ endOk).trace

theorem ordered (f : Body) (v : VM) (i j : Nat) (le : i ≤ j) :
    ∃ more, more ++ (walk f i v).store.log = (walk f j v).store.log := by
  have h := monotone f (j-i) (walk f i v)
  rw [←compose,Nat.add_sub_of_le le] at h
  rcases h with eq|lt
  · exact ⟨[],by rw [eq,List.nil_append]⟩
  exact lt.2

theorem no_trap {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    (b n : Nat) (w : Store) :
    trace t xs b n ≠ .halt .trap w ∧
    ∀ j, trace t xs b n ≠ .halt (.forbidden j) w := by
  constructor
  · intro h; have eq := (unique hx h).1; unfold finalResult at eq; split at eq <;> contradiction
  intro j h
  have eq := (unique hx h).1
  unfold finalResult at eq
  split at eq <;> contradiction

theorem targets {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    {b n j k ls r stack w}
    (h : trace t xs b n = .live ⟨.op (.call j) k,ls⟩ r stack w) :
    j = 0 ∨ j = 4 ∨ j = 8 := by
  apply Classical.byContradiction
  intro bad
  apply (no_trap hx b (n+1) w).2 j
  unfold trace at *
  rw [compose,h]
  change action _ (.call j) ⟨k,ls⟩ r stack w = _
  match j with
  | 0 | 4 | 8 => omega
  | 1 | 2 | 3 | 5 | 6 | 7 | _+9 => rfl

end CodecWasm
