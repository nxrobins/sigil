import HttpShim.Footprint
import HttpShim.Stable
import HttpShim.Status

namespace HttpShim
open HttpHost

def path (p g) (c : Call) (out) := Listing.inner c.data.method (plan p g c).1 out

theorem denied {p} {g : Policy} {c e} (h : destination p g.net c = .deny e) (out)
    {xs} (sub : xs <+: path p g c out) : Listing.sites xs = [] := by
  apply Listing.early _ _ _ _ sub
  unfold destination at h
  unfold plan
  split
  · rename_i ok
    rw [if_pos ok] at h
    split
    · exact Or.inr (.inl rfl)
    · rename_i v hv
      rw [hv] at h
      simp only at h
      rw [h]
      exact Or.inr (.inr rfl)
  · exact .inl rfl

theorem authorized {p g c out xs} (sub : xs <+: path p g c out)
    (read : Listing.sites xs ≠ []) :
    ∃ v u, c.input.exports = true ∧ readText c.input.memory FileWrite.pathCap c.url = .pass v ∧
      p.parse v = some u ∧ Authorized g.net u c.data.method ∧
      (plan p g c) = load c.input.memory g.secrets u c.data := by
  cases h : destination p g.net c with
  | deny => exact False.elim (read (denied h out sub))
  | pass u =>
    unfold destination at h
    (repeat' split at h) <;> try contradiction
    rename_i exp _ v read
    exact ⟨v,u,exp,read,(validated.mp h).1,(validated.mp h).2,by simp [plan,exp,read,h]⟩

theorem size_first {p} {g : Policy} {i url b} {x : FileWrite.Slice} {k u bs}
    (d : destination p g.net ⟨i,url,.fields b x k⟩ = .pass u)
    (copied : FileWrite.copy i.memory FileWrite.bodyCap b = .ok bs)
    (large : x.len.toInt < 0 ∨ 8192 < x.len.toInt) :
    plan p g ⟨i,url,.fields b x k⟩ = (.size k,.deny (-431)) := by
  simp only [destination] at d
  (repeat' split at d) <;> try contradiction
  simp_all [plan,load,headers,submit]

theorem body_first {p} {g : Policy} {i url b} {x : FileWrite.Slice} {k u f}
    (d : destination p g.net ⟨i,url,.fields b x k⟩ = .pass u)
    (bad : FileWrite.copy i.memory FileWrite.bodyCap b = .error f) :
    plan p g ⟨i,url,.fields b x k⟩ = (.body,.deny f.code) := by
  simp only [destination] at d
  (repeat' split at d) <;> try contradiction
  simp_all [plan,load]

def Expanded (e : Stop) := e = .expand ∨ ∃ n ok, e = .loop true n ok

theorem expansion {m x s sec} (hit : Expanded (headers m x s sec).1) :
    sec = true ∧ 0 ≤ x.len.toInt ∧ x.len.toInt ≤ 8192 ∧
    ∃ blob, readText m 8192 x = .pass blob := by
  unfold headers at hit
  (repeat' split at hit) <;> simp [Expanded,collect] at hit
  all_goals exact ⟨by assumption,by omega,by omega,_,by assumption⟩

theorem guarded {p g c out xs} (sub : xs <+: path p g c out) (hit : 36 ∈ xs) :
    ∃ u b x bs blob, destination p g.net c = .pass u ∧ Authorized g.net u .post ∧
      c.data = .fields b x true ∧ FileWrite.copy c.input.memory FileWrite.bodyCap b = .ok bs ∧
      0 ≤ x.len.toInt ∧ x.len.toInt ≤ 8192 ∧ readText c.input.memory 8192 x = .pass blob := by
  have ne : Listing.sites xs ≠ [] := by
    have mem : 36 ∈ Listing.sites xs := List.mem_filter.mpr ⟨hit,rfl⟩
    exact List.ne_nil_of_mem mem
  obtain ⟨v,u,exp,read,parsed,auth,loadEq⟩ := authorized sub ne
  have d : destination p g.net c = .pass u := by
    simp [destination,exp,read,validated,parsed,auth]
  have e : Expanded (plan p g c).1 := (Listing.touches ..).2.2.mp (sub.subset hit)
  rw [loadEq] at e
  unfold load at e
  (repeat' split at e) <;> try solve | simp [Expanded] at e
  obtain ⟨rfl,lo,hi,blob,text⟩ := expansion e
  rename_i b x _ bs hb eq
  rw [eq] at auth
  exact ⟨u,b,x,_,blob,d,auth,eq,hb,lo,hi,text⟩

end HttpShim
