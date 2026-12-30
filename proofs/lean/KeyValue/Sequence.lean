import KeyValue.Store

namespace KeyValue

def returned (c : Call) (r : Receipt) :=
  ((guest c.input r.journal).memory.drop (r.code.toNat / word)).take (r.code.toNat % word)

/-- Distinct ephemeral guests, one backing store. The conditions on the
    selected slots are essential even when the namespace labels match. -/
def RoundTrip (p : Policy) (putCall getCall deleteCall : Call) (v : Service) (db : Store)
    (s : Slot) (xs : Bytes) : Prop :=
  let written := after p putCall v db
  let got := run p getCall v written
  let seen := after p getCall v written
  let removed := after p deleteCall v seen
  (run p putCall v db).code = 0 ∧ written = replace db s ⟨some xs,none⟩ ∧
    got.code = pack getCall.input.bump xs.length ∧ returned getCall got = xs ∧
    seen = written ∧ (run p deleteCall v seen).code = 0 ∧
    removed = replace db s {} ∧ (run p getCall v removed).code = -404 ∧
    after p getCall v removed = removed

structure Reliable (v : Service) (input : Input) (xs : Bytes) : Prop where
  openOK : v.openOK = true
  transfers : FileWrite.Progressing v.turns
  publish : v.renameOK = true
  readable : v.readFailure = none
  enough : Enough input v.resource xs
  pointer : input.bump ≤ input.memory.length
  low : input.bump < 2147483648
  deleteOK : v.deleteOK = true

theorem roundtrip {p a b d putIntent getIntent deleteIntent s v xs}
    (writeGrant : Permitted p a putIntent s) (putOp : putIntent.op = .put xs)
    (readGrant : Permitted p b getIntent s) (getOp : getIntent.op = .get)
    (removeGrant : Permitted p d deleteIntent s) (deleteOp : deleteIntent.op = .delete)
    (good : Reliable v b.input xs) (db) : RoundTrip p a b d v db s xs := by
  have putOK : (run p a v db).code = 0 :=
    (publish_iff writeGrant putOp).mpr
      ⟨good.openOK,FileWrite.completes good.transfers ..,good.publish⟩
  have written := put_success writeGrant putOp putOK
  have stored : (after p a v db s).published = some xs := by
    rw [written,replace,if_pos rfl]
  obtain ⟨code,mem⟩ := complete_read readGrant getOp stored good.readable good.enough
  have value : returned b (run p b v (after p a v db)) = xs := by
    obtain ⟨_,_,ptr,len⟩ := unpack good.low good.enough.1
    rw [returned,code,mem,ptr,len]
    exact (placement good.enough good.pointer).2.1
  have deleteOK : (run p d v (after p a v db)).code = 0 := by
    rw [(selected_effect removeGrant ..).1,deleteOp,perform]
    simp [delete,good.deleteOK,stored]
  have erased : after p d v (after p a v db) = replace db s {} := by
    rw [(delete_success removeGrant deleteOp deleteOK).2,written]
    funext k
    by_cases eq : k = s <;> simp [replace,eq]
  have missing : (run p b v (after p d v (after p a v db))).code = -404 := by
    rw [(selected_effect readGrant ..).1,getOp,perform,erased]
    simp [read,replace]
  unfold RoundTrip
  dsimp only
  rw [read_only readGrant getOp]
  exact ⟨putOK,written,code,value,rfl,deleteOK,erased,missing,read_only readGrant getOp ..⟩

theorem previous_value {p a b i k s v u db xs}
    (failure : (run p a v db).code < 0)
    (grantedRead : Permitted p b i s) (op : i.op = .get)
    (old : (db s).published = some xs) (good : Reliable u b.input xs)
    (part : k <+: (run p a v db).journal) :
    let readBack := run p b u (observe db k)
    readBack.code = pack b.input.bump xs.length ∧ returned b readBack = xs := by
  have still : (observe db k s).published = some xs := (failed_at_cut failure part s).trans old
  obtain ⟨code,mem⟩ := complete_read grantedRead op still good.readable good.enough
  obtain ⟨_,_,ptr,len⟩ := unpack good.low good.enough.1
  refine ⟨code,?_⟩
  rw [returned,code,mem,ptr,len]
  exact (placement good.enough good.pointer).2.1

end KeyValue
