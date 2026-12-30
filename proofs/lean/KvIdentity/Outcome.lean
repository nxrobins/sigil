import KvIdentity.Contract

namespace KvIdentity
open KeyValue

variable {i : Session} {q : Intent} {s : Slot} {xs : Octets}

theorem input_eq (i : Session) : i.request.input = i.input := by
  cases m : i.method <;> simp [Session.request,call,m]

def Session.finish (i : Session) := applyLog i.disk i.result.journal

theorem selected_run (perm : Permitted i.context.policy i.request q s) :
    let service := perform i.input s i.service (view i.disk s) q.op
    i.result.code = service.code ∧ i.finish = applyActs i.disk s service.events := by
  have eq := (KeyValue.complete perm i.service (view i.disk)).1
  simp only [Session.finish,Session.result,eq,input_eq]
  exact ⟨rfl,from_effects i.disk (projection ..)⟩

theorem published (perm : Permitted i.context.policy i.request q s)
    (write : q.op = .put xs) (ok : i.result.code = 0) :
    i.finish.files (site s .value) =
      some ⟨((i.disk.files (site s .temp)).map File.id).getD i.disk.next,xs⟩ ∧
    i.finish.files (site s .temp) = none ∧
    (∀ f, i.disk.files (site s .temp) = some f →
      i.finish.files (site s .value) = some {f with bytes := xs}) := by
  obtain ⟨result,store⟩ := selected_run perm
  rw [write,perform] at result store
  rw [store]
  obtain ⟨p,t,_⟩ := on_success (result.symm.trans ok) i.disk
  exact ⟨p,t,fun f eq => by rw [p,eq]; rfl⟩

theorem partial_write (perm : Permitted i.context.policy i.request q s)
    (write : q.op = .put xs) (opened : i.service.openOK = true)
    (bad : (stage s i.service xs).status ≠ .ok) :
    i.result.code = -500 ∧ observeEntry i.result = none ∧
    i.finish.files (site s .value) = i.disk.files (site s .value) ∧
    ∃ part, part <+: xs ∧ part ≠ xs ∧ i.finish.files (site s .temp) =
      some ⟨((i.disk.files (site s .temp)).map File.id).getD i.disk.next,part⟩ := by
  obtain ⟨result,store⟩ := selected_run perm
  rw [write,perform] at result store
  obtain ⟨code,sub,ne,eq⟩ := uncommitted opened bad i.disk
  have err := result.trans code
  rw [store,eq]
  exact ⟨err,quiet_error perm (show i.result.code < 0 by rw [err]; decide),
    (staged_at ..).2.1,_,sub,ne,(staged_at ..).1⟩

theorem cleanup (perm : Permitted i.context.policy i.request q s)
    (write : q.op = .put xs) (opened : i.service.openOK = true)
    (done : (stage s i.service xs).status = .ok) (err : i.service.renameOK = false) :
    i.result.code = -500 ∧ observeEntry i.result = none ∧
    i.finish.files (site s .value) = i.disk.files (site s .value) ∧
    i.finish.files (site s .temp) = if i.service.cleanupOK then none else
      some ⟨((i.disk.files (site s .temp)).map File.id).getD i.disk.next,xs⟩ := by
  obtain ⟨result,store⟩ := selected_run perm
  rw [write,perform] at result store
  obtain ⟨code,eq⟩ := rename_failure opened done err i.disk
  have fail := result.trans code
  refine ⟨fail,quiet_error perm (show i.result.code < 0 by rw [fail]; decide),?_⟩
  rw [store,eq]
  split <;> simp [assign,site_eq,(staged_at ..).1,(staged_at ..).2.1]

theorem read_back (perm : Permitted i.context.policy i.request q s)
    (op : q.op = .get) (stored : payloadAt i.disk (site s .value) = some xs)
    (good : Reliable i.service i.input xs) :
    i.finish = i.disk ∧ i.result.code = pack i.input.bump xs.length ∧
    returned i.request i.result = xs := by
  have file := (selected_run perm).2
  rw [op,perform] at file
  obtain ⟨code,mem⟩ := complete_read (db:=view i.disk) perm op stored good.readable (by rw [input_eq]; exact good.enough)
  rw [input_eq] at code
  obtain ⟨_,_,ptr,len⟩ := unpack good.low good.enough.1
  refine ⟨file.trans (get_frame (List.prefix_refl _)),code,?_⟩
  rw [returned,Session.result,mem,code,input_eq]
  change ((output i.input i.service.resource xs).after.memory.drop ((pack i.input.bump xs.length).toNat / word)).take
    ((pack i.input.bump xs.length).toNat % word) = xs
  rw [ptr,len]
  exact (placement good.enough good.pointer).2.1

theorem removal (perm : Permitted i.context.policy i.request q s)
    (op : q.op = .delete) (ok : i.result.code = 0) :
    i.finish = assign i.disk (site s .value) none ∧
    i.finish.files (site s .temp) = i.disk.files (site s .temp) := by
  obtain ⟨result,store⟩ := selected_run perm
  rw [op,perform] at result store
  rw [store,erased (result.symm.trans ok)]
  simp [assign,site_eq]

end KvIdentity
