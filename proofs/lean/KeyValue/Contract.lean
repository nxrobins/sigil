import KeyValue.Packet

namespace KeyValue

structure Series where
  write : Receipt
  read : Receipt
  remove : Receipt
  missing : Receipt
  deriving DecidableEq, Repr

def enter (t : Trio) (q : Packet) (p : Policy) (v : Service) (k : Kind) (db : Store) :=
  invoke (t.image k) k (q.input k) 1024 (q.len k) p v db

/-- Fresh guest state on each entry. Only disk state is threaded. -/
def series (t : Trio) (q : Packet) (p : Policy) (v : Service) (db : Store) :
    Option Series := do
  let write ← enter t q p v .put db
  let d1 := observe db write.journal
  let read ← enter t q p v .get d1
  let d2 := observe d1 read.journal
  let remove ← enter t q p v .delete d2
  let missing ← enter t q p v .get (observe d2 remove.journal)
  return ⟨write,read,remove,missing⟩

def Expected (q : Packet) (db : Store) (s : Slot) (r : Series) : Prop :=
  let d1 := observe db r.write.journal
  let d2 := observe d1 r.read.journal
  let d3 := observe d2 r.remove.journal
  r.write.code = 0 ∧ d1 = replace db s ⟨some q.value,none⟩ ∧
    r.read.code = pack (q.input .get).bump q.value.length ∧
    returned (q.request .get) r.read = q.value ∧ d2 = d1 ∧ r.remove.code = 0 ∧
    d3 = replace db s {} ∧ r.missing.code = -404 ∧ observe d3 r.missing.journal = d3

theorem holds {t : Trio} (ok : check t = true) {q label p root v}
    (h : Packet.Valid q label)
    (r : first label (Policy.reads p) = some root)
    (w : first label p.writes = some root)
    (reliable : Reliable v (q.input .get) q.value) (db) :
    ∃ result, series t q p v db = some result ∧
      Expected q db ⟨root,p.naming q.key⟩ result := by
  have triple := roundtrip (Packet.authorized h (p:=p) .put w) rfl
    (Packet.authorized h (p:=p) .get r) rfl
    (Packet.authorized h (p:=p) .delete w) rfl reliable db
  have guest : ∀ k d, enter t q p v k d = some (run p (q.request k) v d) :=
    fun k d => exact_result ok k _ _ _ p v d
  simp only [series,guest,Option.bind_eq_bind,Option.bind,pure]
  exact ⟨_,rfl,triple⟩

/-- A certificate for the fixed three images must cover each invocation,
    including invalid inputs, as well as a nonvacuous cross-run result. -/
def Meets (t : Trio) : Prop :=
  (∀ k m ptr n p v db, let c := call k m ptr n
    ∃ receipt, invoke (t.image k) k m ptr n p v db = some receipt ∧
      receipt = run p c v db ∧
      (∀ j, j <+: receipt.journal →
        Safe p c v db j ∧
        (∀ s, (¬ ∃ i, Permitted p c i s) → atSlot s j = [] ∧ observe db j s = db s) ∧
        (receipt.code < 0 → ∀ s, (observe db j s).published = (db s).published)) ∧
      (∀ i, gate p c = .denied i →
        receipt.code = -403 ∧ effects receipt.journal = [])) ∧
  (∀ q label p root v db, Packet.Valid q label →
    first label (Policy.reads p) = some root → first label p.writes = some root →
    Reliable v (q.input .get) q.value →
    ∃ result, series t q p v db = some result ∧ Expected q db ⟨root,p.naming q.key⟩ result)

theorem sound {t} (ok : check t = true) : Meets t := by
  constructor
  · intro k m ptr n p v db c
    refine ⟨_,exact_result ok k m ptr n p v db,rfl,
      fun j part => ⟨every_cut part,fun s => untouched part s,fun bad => failed_at_cut bad part⟩,?_⟩
    intro i d
    change (run p c v db).code = -403 ∧ effects (run p c v db).journal = []
    rw [(denied d v db).1]
    exact ⟨rfl,rfl⟩
  · intro q label p root v db h r w reliable
    exact holds ok h r w reliable db

end KeyValue
