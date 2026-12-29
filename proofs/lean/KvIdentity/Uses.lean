import KvIdentity.Settlement
import KvIdentity.Roots

namespace KvIdentity
open KeyValue

/-- Addresses in the private evidence. These include both endpoints
    of a requested rename and the temporary handle's settlement. -/
def roles : Act → List Role
  | .requestRead | .readEnd .. | .remove | .deleted => [.value]
  | .openTemp | .truncate | .handle _ | .cleanup | .cleaned => [.temp]
  | .rename | .publish => [.temp,.value]
  | .growTo _ | .bumpTo _ | .copyTo .. => []

def method : Act → Kind
  | .requestRead | .readEnd .. | .growTo _ | .bumpTo _ | .copyTo .. => .get
  | .remove | .deleted => .delete
  | _ => .put

def which : Op → Kind
  | .get => .get
  | .delete => .delete
  | .put _ => .put

theorem service {i s v c op a} (h : a ∈ (perform i s v c op).events) :
    method a = which op := by
  cases op with
  | get =>
    have all : ∀ b ∈ (KeyValue.read i v c).events, method b = .get := by
      unfold KeyValue.read
      split
      · simp [method]
      · split
        · simp [method]
        · simp only [receive]
          split <;> simp [method]
    exact all _ h
  | delete =>
    simp only [perform,delete] at h
    (repeat' split at h) <;> simp at h
    all_goals first | subst a; rfl | rcases h with rfl | rfl <;> rfl
  | put xs =>
    simp only [perform,put] at h
    split at h
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
      rcases h with ((rfl | rfl) | ⟨_,_,rfl⟩) | tail <;> try rfl
      unfold ending at tail
      (repeat' split at tail) <;> simp at tail
      all_goals first | rcases tail with rfl | rfl | rfl <;> rfl
                      | rcases tail with rfl | rfl <;> rfl
    · simp at h; subst a; rfl

theorem serves {i s v c op a} (h : a ∈ (perform i s v c op).events)
    {r} (mem : r ∈ roles a) : needed op r = true := by
  have same := service h
  cases op <;> cases a <;> simp [which,method] at same <;>
    simp [roles] at mem <;> subst_vars <;> rfl

variable {x : Context} {c : Call} {v : Service} {d : Disk} {j : Journal}
    {s : Slot} {a : Act}

theorem authorized (ok : ready x c = true)
    (sub : j <+: (run x.policy c v (view d)).journal)
    (hit : Entry.action s a ∈ j) :
    ∃ i g, Permitted x.policy c i s ∧ choose x i = some g ∧
      s = ⟨g.id,stem (x.digest i.key)⟩ ∧ Located x.dirs g s i.op ∧
      a ∈ (perform c.input s v (view d s) i.op).events ∧
      [.enter,.grant i (some s)] <+: j := by
  have all := sub.subset hit
  unfold run at all sub
  cases dec : gate x.policy c with
  | early f => simp [dec] at all
  | denied i => simp [dec] at all
  | selected i t =>
    have perm := selected_iff.mp dec
    obtain ⟨_,g,chosen,site⟩ := permission.mp perm
    simp [ready,dec,chosen] at ok
    simp [dec,granted] at all
    obtain ⟨mem,eq⟩ := all
    subst s
    refine ⟨i,g,perm,chosen,site,located ok,mem,?_⟩
    rw [dec] at sub
    simp only [granted] at sub
    have first : [Entry.enter,.grant i (some t)] <+: (granted i t
        (perform c.input t v (view d t) i.op)).journal :=
      (List.prefix_append _ _).trans (List.prefix_append _ _)
    rcases List.prefix_or_prefix_of_prefix sub first with short | done
    · have bad := short.subset hit
      simp at bad
    · exact done

end KvIdentity
