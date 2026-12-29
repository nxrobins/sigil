import KeyValue.Safety

namespace KeyValue

variable {p : Policy} {c : Call} {v : Service} {db : Store} {i : Intent} {s : Slot} {xs : Bytes}

def after (p : Policy) (c : Call) (v : Service) (db : Store) : Store :=
  observe db (run p c v db).journal

theorem put_success (perm : Permitted p c i s) (op : i.op = .put xs)
    (ok : (run p c v db).code = 0) :
    after p c v db = replace db s ⟨some xs,none⟩ := by
  obtain ⟨_,store,_⟩ := complete perm v db
  have code := (selected_effect perm v db).1
  simp only [op,perform] at code store
  rw [after,store,publish (code.symm.trans ok)]

theorem delete_success (perm : Permitted p c i s) (op : i.op = .delete)
    (ok : (run p c v db).code = 0) :
    (db s).published ≠ none ∧ after p c v db = replace db s ⟨none,(db s).temporary⟩ := by
  obtain ⟨_,store,_⟩ := complete perm v db
  have code := (selected_effect perm v db).1
  rw [op,perform] at store code
  rw [after,store]
  rw [code] at ok
  unfold delete at ok ⊢
  (repeat' split at ok) <;> simp_all
  exact ⟨fun eq => by simp_all,rfl⟩

theorem read_only (perm : Permitted p c i s) (op : i.op = .get) (v db) :
    after p c v db = db := by
  obtain ⟨_,store,_⟩ := complete perm v db
  rw [op,perform] at store
  rw [after,store,read_cut (List.prefix_refl _)]
  funext k
  by_cases eq : k = s <;> simp [replace,eq]

theorem publish_iff (perm : Permitted p c i s) (op : i.op = .put xs) :
    (run p c v db).code = 0 ↔
      v.openOK = true ∧ (stage s v xs).status = .ok ∧ v.renameOK = true := by
  rw [(selected_effect perm v db).1,op,perform,put_ok]

/-- Failure never publishes. The same statement for temporary contents
    would be false even when a later cleanup is attempted. -/
theorem failed_at_cut (bad : (run p c v db).code < 0) {j}
    (h : j <+: (run p c v db).journal) (k) :
    (observe db j k).published = (db k).published := by
  rcases every_cut h with ⟨_,store,_⟩ | ⟨intent,t,a,au,_,_,store,_,safe⟩
  · rw [store]
  rw [store,replace]
  split
  · rename_i eq
    subst k
    have code := (selected_effect au v db).1
    rw [code] at bad
    cases op : intent.op with
    | get =>
      rw [op,Within] at safe
      rw [safe]
    | put bs =>
      rw [op,perform] at bad
      rw [op,Within] at safe
      rcases safe.2 with left | right
      · exact left.1
      · rw [right.2] at bad; contradiction
    | delete =>
      rw [op,perform] at bad
      rw [op,Within] at safe
      rcases safe.2 with left | right
      · rw [left]
      · rw [right.2] at bad; contradiction
  · rfl

theorem complete_read (perm : Permitted p c i s) (op : i.op = .get)
    (stored : (db s).published = some xs) (served : v.readFailure = none)
    (ok : Enough c.input v.resource xs) :
    (run p c v db).code = pack c.input.bump xs.length ∧
    guest c.input (run p c v db).journal = (output c.input v.resource xs).after := by
  obtain ⟨code,_,mem⟩ := selected_effect perm v db
  rw [op,perform] at code mem
  obtain ⟨_,response,effect⟩ := read_effect (i:=c.input) stored served
  exact ⟨by rw [code,response,delivered ok],mem.trans effect⟩

end KeyValue
