import HttpShim.Contract

namespace HttpShim
open HttpHost HttpWatch HttpExchange
open HttpExchange.Listing (walk)

theorem missing {p g c} (e : (plan p g c).1 = .exports) : c.input.exports = false := by
  cases h : c.input.exports with
  | false => rfl
  | true =>
    simp only [plan,h,if_true] at e
    (repeat' split at e) <;> try contradiction
    unfold load at e
    (repeat' split at e) <;> try contradiction
    simp only [headers] at e
    (repeat' split at e) <;> contradiction

theorem sound {pkg p g c v r fmt h outer inner t view}
    (ok : verify pkg p g c v r fmt h outer inner = some (t,view)) :
    let z := serve p g c v (h.schedule t) r
    pkg = canonical ∧ z.visible = view ∧
    (∃ xs, outer = 0 :: xs ∧ walk pkg.runner 0 xs 14) ∧
    ((c.input.exports = false ∧ inner = []) ∨
      ∃ xs, inner = 0 :: xs ∧ walk pkg.inner 0 xs 102) ∧
    (63 ∈ inner ↔ ∃ q, prepare p g c = .pass q) ∧
    (68 ∈ inner ↔ z.delivery.isSome = true) := by
  intro z
  obtain ⟨rfl,exec,paths⟩ := verified.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj paths
  have touched := Listing.touches c.data.method (plan p g c).1 z.delivery.isSome
  refine ⟨rfl,visible exec,Listing.caller _,?_,touched.1.trans fetch_iff,touched.2.1.trans ?_⟩
  · rcases Listing.compiled c.data.method (plan p g c).1 z.delivery.isSome with ⟨e,empty⟩|walked
    · exact .inl ⟨missing e,empty⟩
    · exact .inr walked
  · refine ⟨And.right,fun delivery => ⟨fetch_iff.mpr ?_,delivery⟩⟩
    cases d : prepare p g c with
    | pass => exact ⟨_,rfl⟩
    | deny =>
      unfold z at delivery
      rw [HttpHost.refused d] at delivery
      cases delivery

theorem refusal {p g c code} (d : prepare p g c = .deny code) (v r fmt) :
    ∃ outer inner, verify canonical p g c v r fmt .localError outer inner =
      some (0,⟨code,c.input⟩) ∧ 63 ∉ inner ∧ 68 ∉ inner := by
  obtain ⟨o,i,ok⟩ := complete (p:=p) (g:=g) (c:=c) (v:=v) (r:=r) (fmt:=fmt)
    ((local_only (view:=⟨code,c.input⟩) (t:=0)).mpr ⟨rfl,d,rfl⟩)
  obtain ⟨_,_,_,_,a,b⟩ := sound ok
  exact ⟨o,i,ok,by simp [a,d],by simp [b,HttpHost.refused d,reject]⟩

theorem no_effect {pkg p g c v r fmt h outer inner t view e}
    (ok : verify pkg p g c v r fmt h outer inner = some (t,view))
    (d : prepare p g c = .deny e) :
    h = .localError ∧ t = 0 ∧ view = ⟨e,c.input⟩ ∧ 63 ∉ inner ∧ 68 ∉ inner ∧
      ∀ v' sch r', serve p g c v' sch r' = reject c.input e := by
  obtain ⟨_,exec,_⟩ := verified.mp ok
  obtain ⟨_,eq,_,_,a,b⟩ := sound ok
  rw [HttpHost.refused d] at eq b
  refine ⟨?_,?_,eq.symm,by simp [a,d],by simp [b,reject],HttpHost.refused d⟩
  all_goals cases h with
  | localError => first | rfl | exact (local_only.mp exec).1
  | remote =>
    obtain ⟨_,_,_,_,_,ready,_⟩ := HttpBody.sound (remote_iff.mp exec)
    rw [d] at ready
    contradiction

theorem paired {pkg p net s₁ s₂ i ptr n v r f₁ f₂ h k os is' ot it t u x y}
    (left : verify pkg p ⟨net,s₁⟩ (call .secret i ptr n) v r f₁ h os is' = some (t,x))
    (right : verify pkg p ⟨net,s₂⟩ (call .secret i ptr n) v r f₂ k ot it = some (u,y))
    (timing : h.schedule t = k.schedule u)
    (same : let blob := FileWrite.Slice.mk (ptr+24) (n-24)
       shape (readFields i.memory blob s₁ true) = shape (readFields i.memory blob s₂ true))
    (peer : SameResponse v) : x = y ∧ diagnostic x = diagnostic y := by
  have a := (sound left).2.1
  have b := (sound right).2.1
  rw [timing] at a
  have e := a.symm.trans ((coupled same peer).trans b)
  exact ⟨e,congrArg diagnostic e⟩

theorem compared {pkg p g c v r fmt h outer inner policy view}
    (ok : HttpWatch.compare policy (verify pkg p g c v r fmt h outer inner) = some view) :
    policy = ⟨.allow,.allow,.allow,.allow,.allow⟩ ∧ pkg = canonical ∧
      ∃ t, (serve p g c v (h.schedule t) r).visible = view := by
  unfold HttpWatch.compare at ok
  split at ok
  · rename_i h
    obtain ⟨⟨n,w⟩,raw,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h,(sound raw).1,n,(sound raw).2.1⟩
  · contradiction

end HttpShim
