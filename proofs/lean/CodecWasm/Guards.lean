import CodecWasm.Outcome

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)

theorem helper_prefix {f budget k y frame} (a p r stack w)
    (done : complete budget frame = some (k,y)) (i : Nat) (lt : i < k) :
    ∃ q, walk f i (.called a frame p r stack w) = .called a q p r stack w ∧
      (reduce q).isSome = true := by
  induction budget generalizing frame k i with
  | zero => contradiction
  | succ n ih =>
    cases h : reduce frame with
    | none => simp [complete,h] at done
    | some next =>
      cases i with
      | zero => exact ⟨_,rfl,by simp [h]⟩
      | succ j =>
        cases next with
        | inl v => simp [complete,h] at done; omega
        | inr q =>
          cases z : complete n q with
          | none => simp [complete,h,z] at done
          | some res =>
            obtain ⟨m,v⟩ := res
            simp [complete,h,z] at done
            obtain ⟨rfl,rfl⟩ := done
            rw [walk,step,h]
            exact ih z j (by omega)

theorem eventually {f m a q pc r s w z v}
    (endRun : walk f m (.called a q pc r s w) = .halt z v)
    (clean : z ≠ .trap) :
    ∃ y, Event.call a.toNat y ∈ v.log := by
  induction m generalizing q with
  | zero => contradiction
  | succ m ih =>
    cases h : reduce q with
    | none =>
      simp [walk,step,h,halted] at endRun
      exact False.elim (clean endRun.1.symm)
    | some next =>
      rw [walk,step,h] at endRun
      cases next with
      | inr q' => exact ih endRun
      | inl y =>
        let u := VM.live pc r (.i64 y :: s) {w with log := .call a.toNat y.toNat::w.log}
        change walk f m u = _ at endRun
        obtain ⟨more,eq⟩ := ordered f u 0 m (Nat.zero_le _)
        rw [endRun] at eq
        change more ++ (.call a.toNat y.toNat::w.log) = v.log at eq
        exact ⟨_,eq ▸ List.mem_append_right _ List.mem_cons_self⟩

theorem frame_safe {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    {b n a q pc r s w} (atCall : trace t xs b n = .called a q pc r s w) :
    a.toNat < domain t ∧ (reduce q).isSome = true := by
  have done := finite hx b (n+bound t xs) (Nat.le_add_left ..)
  unfold trace at done atCall
  rw [compose,atCall] at done
  obtain ⟨y,event⟩ := eventually done (by unfold finalResult; split <;> simp)
  have ok := every_prefix t xs b (Codec.Typed.schedule t xs).ticks 0
  change Allowed t xs b (point t xs b (Codec.Typed.schedule t xs).ticks 0).world at ok
  rw [origin] at ok
  refine ⟨(ok.2.2.2 _ event).1,?_⟩
  cases h : reduce q with
  | none =>
    refine False.elim ((no_trap hx b (n+1) w).1 ?_)
    rw [trace,compose,atCall]
    simp [walk,step,h]
  | some => rfl

def Parameters (t : Tool) (w : Store) : Nat → Stack → Prop
  | 0,.i32 x::_ => x = 1
  | 4,.i32 n::_ => n.toNat < 2^31 ∧ w.bump + n.toNat ≤ 65536
  | 8,.i64 x::_ => x.toNat < domain t
  | _,_ => False

theorem arguments {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    {b n j k ls r stack w}
    (h : trace t xs b n = .live ⟨.op (.call j) k,ls⟩ r stack w) : Parameters t w j stack := by
  have trap := (no_trap hx b (n+1) w).1
  have forbid := (no_trap hx b (n+1) w).2 j
  have allowed := targets hx h
  unfold trace at h trap forbid
  rw [compose,h] at trap forbid
  rcases allowed with rfl|rfl|rfl <;> rcases stack with _ | ⟨x,tail⟩ <;>
    try exact False.elim (forbid rfl)
  all_goals cases x <;> try exact False.elim (forbid rfl)
  · rename_i x
    by_cases ok : x = 1
    · exact ok
    exact False.elim (trap (by simp only [walk,step,action,if_pos ok]))
  · rename_i x
    by_cases ok : x.toNat < 2^31 ∧ w.bump + x.toNat ≤ 65536
    · exact ok
    exact False.elim (trap (by simp [walk,step,action,ok]))
  · rename_i x
    have start : trace t xs b (n+1) =
        .called x (enter (callee t) x) ⟨k,ls⟩ r tail w := by rw [trace,compose,h]; rfl
    exact (frame_safe hx start).1

end CodecWasm
