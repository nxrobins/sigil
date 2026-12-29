import KvIdentity.Sequence

namespace KvIdentity
open KeyValue

def visible (r : Receipt) := (r.code,observeEntry r)

theorem output_code {a b : Bytes} (same : a.length = b.length) (m r) :
    (output m r a).value = (output m r b).value := by
  simp only [output,same]
  (repeat' split) <;> rfl

theorem read_shape {c c' : Cell}
    (same : c.published.map List.length = c'.published.map List.length) (m v) :
    (KeyValue.read m v c).code = (KeyValue.read m v c').code := by
  cases l : c.published <;> cases r : c'.published <;> simp [l,r] at same
  · simp [KeyValue.read,l,r]
  · cases fail : v.readFailure <;> simp [KeyValue.read,l,r,fail,output_code same]

theorem get_hidden {p c i s} (ok : Permitted p c i s) (op : i.op = .get)
    (v : Service) {a b : Disk}
    (same : (payloadAt a (site s .value)).map List.length =
      (payloadAt b (site s .value)).map List.length) :
    visible (run p c v (view a)) = visible (run p c v (view b)) := by
  have shape := read_shape (c:=view a s) (c':=view b s) same c.input v
  simp only [visible,trace_exit ok,(selected_effect ok v _).1,op,perform,shape]

theorem put_shape (s v) {xs ys : Octets} (eq : xs.length = ys.length) :
    (put s v xs).code = (put s v ys).code := by
  have status := WriteShim.same_status (handle s) xs ys v.turns eq
  simp only [put,stage,ending,WriteShim.reassemble,WriteShim.Transfer.finish,status]
  (repeat' split) <;> rfl

theorem put_hidden {p c c' i i' s xs ys} (ok : Permitted p c i s)
    (ok' : Permitted p c' i' s) (op : i.op = .put xs) (op' : i'.op = .put ys)
    (same : xs.length = ys.length) (v a b) :
    visible (run p c v a) = visible (run p c' v b) := by
  rw [visible,visible,trace_exit ok,trace_exit ok',(selected_effect ok v _).1,
    (selected_effect ok' v _).1,op,op',perform,perform,put_shape s v same]
  simp [count,same]

theorem delete_hidden {p c i s} (ok : Permitted p c i s) (op : i.op = .delete)
    (v : Service) {a b : Disk}
    (same : (view a s).published.isSome = (view b s).published.isSome) :
    visible (run p c v (view a)) = visible (run p c v (view b)) := by
  have eq : (delete v (view a s)).code = (delete v (view b s)).code := by
    simp only [delete,same]
  rw [visible,visible,trace_exit ok,trace_exit ok,(selected_effect ok v (view a)).1,
    (selected_effect ok v (view b)).1,op,perform,perform,eq]

/-- A hypothetical comparison policy, separate from all execution
    gates. The raw internal files and log are never part of this view. -/
structure Review where
  sharing : ReadDisclosure.Decision := .pending
  errors : ReadDisclosure.Decision := .pending
  sizes : ReadDisclosure.Decision := .pending
  residual : ReadDisclosure.Decision := .pending
  tracing : ReadDisclosure.Decision := .pending

def permits (p : Review) :=
  p.sharing == .allow && p.errors == .allow && p.sizes == .allow &&
    p.residual == .allow && p.tracing == .allow

def compare (b : Package) (p : Review) (i : Session) (log : List Ticket) := do
  guard (permits p)
  let out ← inspect b i log
  let code ← out.returned
  return (code,observeEntry i.result)

theorem pending (b i log) : compare b {} i log = none := rfl

theorem compared {b p i log answer} : compare b p i log = some answer ↔
    permits p = true ∧ b = canonical ∧ ready i.context i.request = true ∧
      log = i.tickets ∧ answer = visible i.result := by
  constructor
  · intro h
    simp only [compare,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,yes,y,ok,code,done,eq⟩ := h
    have full := Classical.byContradiction (fun ne => (show False by
      have nope := (settled ok).2.mpr ne
      rw [done] at nope; contradiction))
    have same := (settled ok).1.mpr full
    rw [done] at same
    cases same
    cases eq
    exact ⟨by simpa [guard] using yes,(acceptance.mp ok).1,(acceptance.mp ok).2.1,full,rfl⟩
  · rintro ⟨yes,rfl,rdy,rfl,rfl⟩
    have pass := complete (exact_package.mpr rfl) rdy
    simp [compare,guard,yes,pass.1,pass.2.2,visible]

end KvIdentity
