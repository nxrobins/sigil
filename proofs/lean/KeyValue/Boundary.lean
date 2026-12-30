import KeyValue.Contract

namespace KeyValue

/-- Successful exit instrumentation is a function of the import and
    result for get/delete, plus only the byte count for put. This is
    intentionally weaker than secrecy of lengths or of the result. -/
def observeEntry : Receipt → Option (Int × Nat)
  | ⟨j,_⟩ => match j.getLast? with
    | some (.reply code (some n)) => some (code,n)
    | _ => none

theorem trace_exit {p c v db i s} (h : Permitted p c i s) :
    let r := run p c v db
    observeEntry r = (count i.op r.code).map (fun n => (r.code,n)) := by
  have eq := (complete h v db).1
  dsimp only
  rw [eq]
  dsimp only [observeEntry,granted]
  rw [List.getLast?_append]
  cases count i.op (perform c.input s v (db s) i.op).code <;> rfl

theorem quiet_error {p c v db i s} (h : Permitted p c i s)
    (err : (run p c v db).code < 0) :
    observeEntry (run p c v db) = none := by
  rw [trace_exit h]; simp [count,err]

theorem put_count {p c v db i s xs} (h : Permitted p c i s) (op : i.op = .put xs)
    (ok : (run p c v db).code = 0) :
    observeEntry (run p c v db) = some (0,xs.length) := by
  rw [trace_exit h,ok,op]; rfl

theorem bad_call {p c f} (h : decode c = .error f) (v db) :
    let r := run p c v db
    r.code = f.code ∧ observeEntry r = none ∧
      ∀ j, j <+: r.journal → effects j = [] ∧ observe db j = db ∧ guest c.input j = c.input := by
  rw [run,gate,h]
  exact ⟨rfl,rfl,fun _ cut => silent rfl cut db c.input⟩

theorem read_failed_copy {p c v db i s xs}
    (h : Permitted p c i s) (op : i.op = .get) (found : (db s).published = some xs)
    (received : v.readFailure = none) (size : xs.length ≤ valueCap)
    (space : Space c.input v.resource (c.input.bump + xs.length))
    (allocated : v.resource.canBump = true) (fail : v.resource.canCopy = false) :
    let r := run p c v db
    r.code = -500 ∧ observeEntry r = none ∧ after p c v db = db ∧
      (guest c.input r.journal).bump = c.input.bump + xs.length ∧
      (guest c.input r.journal).memory = grow c.input (c.input.bump + xs.length) := by
  obtain ⟨code,_,post⟩ := selected_effect h v db
  rw [op,perform] at code post
  have data := read_effect (i:=c.input) found received
  rw [data.2.1] at code
  rw [data.2.2] at post
  simp [output,Nat.not_lt.mpr size,space,allocated,fail] at code post
  exact ⟨code,quiet_error h (by rw [code]; decide),read_only h op ..,
    by rw [post],by rw [post]⟩

theorem not_published {s v xs} (bad : (put s v xs).code ≠ 0) :
    Act.publish ∉ (put s v xs).events := by
  dsimp only [put,ending] at bad ⊢
  (repeat' split at bad) <;> simp_all

end KeyValue
