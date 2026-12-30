import CodecWasm.Span

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem segment_sound {ts o} (types : opOK ts o = true) (t p) (s : State) (space : Space s.world)
    (ok : Clean (exec t s o)) : Segment t ts o p s := by
  rcases s with ⟨ph,r,w⟩
  cases ph <;> try exact ⟨0,Nat.zero_le _,rfl⟩
  cases o <;> simp [opOK,Op.ok] at types
  · exact literal types.2.1 _ _ _ _ _ _ types.2.2
  · exact copy types.2.1 types.2.2 _ _ _ _ _ ok
  · exact scalar types.2.1 types.2.2.1 types.2.2.2 _ _ _ _ _ ok
  · exact load types.2.1 types.2.2 _ _ _ _ _ space ok
  · exact allocate types.2.1 types.2.2 _ _ _ _ _ ok
  · exact store types.1 types.2 _ _ _ _ _ space ok
  · obtain ⟨rfl,_,dst,src⟩ := types
    exact invoke dst src _ _ _ _ _ ok
  exact debit ..

def Ready (P : Store → Prop) (s : State) :=
  P (memory s.world) ∧ Space s.world ∧ Clean s

def Covers (t : Tool) (ops : List Op) (s : State) (v : VM) (m : Nat) :=
  ∀ i, ∃ j ≤ m, (walk (candidate t).auxiliary j v).store =
    memory ((ops.take i).foldl (exec t) s).world

theorem segments {P ts} (t : Tool) (ops : List Op) (types : ops.all (opOK ts) = true)
    (pc : PC) (s : State) (ready : ∀ n, Ready P ((ops.take n).foldl (exec t) s)) :
    ∃ m ≤ price ops, Span (candidate t).auxiliary P m (image ts (codeFor ops pc) s)
      (image ts pc (ops.foldl (exec t) s)) ∧ Covers t ops s (image ts (codeFor ops pc) s) m := by
  induction ops generalizing s with
  | nil =>
    refine ⟨0,Nat.zero_le _,⟨rfl,fun i hi => ?_⟩,fun i => ⟨0,Nat.zero_le _,?_⟩⟩
    · rw [Nat.eq_zero_of_le_zero hi,walk,image_store]
      exact (ready 0).1
    rw [walk,image_store,List.take_nil,List.foldl_nil]
  | cons o ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at types
    have a : Ready P s := ready 0
    have b : Ready P (exec t s o) := ready 1
    obtain ⟨n,bn,h⟩ := segment_sound types.1 t (codeFor ops pc) s a.2.1 b.2.2
    obtain ⟨m,bm,g,rest⟩ := ih types.2 _ (fun i => ready (i+1))
    have u := single (P := P) h
      (by rw [image_store,image_store]; exact op_small ..)
      (by rw [image_store]; exact a.1) (by rw [image_store]; exact b.1)
    rw [code_cons,List.foldl_cons]
    refine ⟨n+m,Nat.add_le_add bn bm,u.join g,?_⟩
    intro i
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,image_store ..⟩
    | succ j =>
      obtain ⟨q,bq,same⟩ := rest j
      exact ⟨n+q,Nat.add_le_add_left bq n,by rw [compose,h]; exact same⟩

end CodecWasm
