import KvShim.Contract

namespace KvShim
open KeyValue
open KvIdentity (Session Context Disk start stamp snapshot Separated Exclusive)

/-- Each new caller sees the actual modeled post-call disk, independent
    of which result the previous guest returned. -/
def Checked (b : Package) (i : Session) (h : WriteShim.Hooks) :=
  execute b.program i h bound = some (expected i h) ∧
  KvIdentity.Verified b.parent i ∧
  (∀ vs, vs <+: path i → inspect b i vs (stamp i.disk (current i vs)) =
    some (snapshot i (current i vs)))

def SeriesChecked (b : Package) (x : Context) (q : Packet) (v : Service) (d : Disk) h :=
  let a := start x q v d .put
  let g := start x q v a.finish .get
  let e := start x q v g.finish .delete
  let m := start x q v e.finish .get
  Checked b a h ∧ Checked b g h ∧ Checked b e h ∧ Checked b m h

theorem series_checked {b} (ok : linked b = true) {x q v d}
    (valid : ∀ k, prepared (start x q v d k) = true)
    (unique : Exclusive d) (separate : Separated x.dirs d) (h) :
    SeriesChecked b x q v d h := by
  have previous := (Bool.and_eq_true_iff.mp ok).1
  have ready : ∀ k, KvIdentity.ready x (q.request k) = true :=
    fun k => (Bool.and_eq_true_iff.mp (valid k)).1
  have priorChecks := KvIdentity.chain previous ready unique separate v
  have each (disk k) (old : KvIdentity.Verified b.parent (start x q v disk k)) :
      Checked b (start x q v disk k) h := by
    have p : prepared (start x q v disk k) = true := valid k
    exact ⟨(progress ok p h).1,old,fun _ sub =>
      acceptance.mpr ⟨exact_package.mp ok,p,sub,rfl,rfl⟩⟩
  exact ⟨each _ _ priorChecks.1,each _ _ priorChecks.2.1,
    each _ _ priorChecks.2.2.1,each _ _ priorChecks.2.2.2⟩

theorem required {b} (ok : linked b = true) {x : Context} {q : Packet} {v d label root}
    (valid : ∀ k, prepared (start x q v d k) = true)
    (unique : Exclusive d) (separate : Separated x.dirs d)
    (packet : q.Valid label)
    (reads : first label x.policy.reads = some root)
    (writes : first label x.policy.writes = some root)
    (service : Reliable v (q.input .get) q.value) (h) :
    SeriesChecked b x q v d h ∧
    Expected q (KvIdentity.view d) ⟨root,KvIdentity.stem (x.digest q.key)⟩
      (KvIdentity.trace x q v d) :=
  ⟨series_checked ok valid unique separate h,
   KvIdentity.required (Bool.and_eq_true_iff.mp ok).1 packet reads writes service d⟩

end KvShim
