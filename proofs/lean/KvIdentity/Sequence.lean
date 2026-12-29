import KvIdentity.Outcome

namespace KvIdentity
open KeyValue

def start (x : Context) (q : Packet) (v : Service) (d : Disk) (k : Kind) : Session :=
  ⟨x,d,k,q.input k,1024,q.len k,v⟩

/-- Only disk state is threaded. Each guest has its own memory. -/
def trace (x : Context) (q : Packet) (v : Service) (d : Disk) : Series :=
  let a := start x q v d .put
  let b := start x q v a.finish .get
  let c := start x q v b.finish .delete
  let e := start x q v c.finish .get
  ⟨a.result,b.result,c.result,e.result⟩

theorem threaded (i : Session) :
    view i.finish = observe (view i.disk) i.result.journal := physical ..

theorem paired {b} (ok : bound b = true) (x q v d) :
    series (trio b) q x.policy v (view d) = some (trace x q v d) := by
  have exactGuest (k db) : enter (trio b) q x.policy v k db =
      some (run x.policy (q.request k) v db) := exact_result (checked ok) ..
  have lifted (disk k) : (start x q v disk k).result =
      run x.policy (q.request k) v (view disk) := rfl
  have next (disk k) : view (start x q v disk k).finish =
      observe (view disk) (run x.policy (q.request k) v (view disk)).journal :=
    threaded _
  simp only [trace,series,exactGuest,Option.bind_eq_bind,Option.bind,pure,lifted,next]

theorem required {b : Package} (ok : bound b = true) {x : Context} {q : Packet}
    {v : Service} {label : String} {root : Nat} (h : Packet.Valid q label)
    (reads : first label x.policy.reads = some root)
    (writes : first label x.policy.writes = some root)
    (reliable : Reliable v (q.input .get) q.value) (d) :
    Expected q (view d) ⟨root,stem (x.digest q.key)⟩ (trace x q v d) := by
  obtain ⟨_,eq,result⟩ := holds (checked ok) h reads writes reliable (view d)
  rw [paired ok] at eq
  cases eq
  exact result

theorem series_checks {b} (ok : bound b = true) {x : Context} {q : Packet}
    (valid : ∀ k, ready x (q.request k) = true) (d v) :
    ∀ k, let i := start x q v d k
      inspect b i i.tickets = some (snapshot i i.result.journal) ∧
      i.guestRun b = some i.result := by
  intro k
  have h := complete (i:=start x q v d k) ok (valid k)
  exact ⟨h.1,h.2.1⟩


def Verified (b : Package) (i : Session) :=
  i.guestRun b = some i.result ∧
  (∀ j, j <+: i.result.journal → inspect b i (stamp i.disk j) = some (snapshot i j)) ∧
  Exclusive i.finish ∧ Separated i.context.dirs i.finish

theorem chain {b} (ok : bound b = true) {x : Context} {q : Packet}
    (valid : ∀ k, ready x (q.request k) = true) {d} (safe : Exclusive d)
    (dirs : Separated x.dirs d) (v) :
    let a := start x q v d .put
    let g := start x q v a.finish .get
    let e := start x q v g.finish .delete
    let m := start x q v e.finish .get
    Verified b a ∧ Verified b g ∧ Verified b e ∧ Verified b m := by
  have step (k disk) (h : Exclusive disk) (hd : Separated x.dirs disk) :
      Verified b (start x q v disk k) := by
    have pass := series_checks ok valid disk v k
    have guards := safety pass.1 h hd
    exact ⟨pass.2,fun j sub => acceptance.mpr
      ⟨exact_package.mp ok,valid k,j,sub,rfl,rfl⟩,guards.2.1,guards.2.2.1⟩
  have a := step .put d safe dirs
  have g := step .get _ a.2.2.1 a.2.2.2
  have e := step .delete _ g.2.2.1 g.2.2.2
  exact ⟨a,g,e,step .get _ e.2.2.1 e.2.2.2⟩

end KvIdentity
