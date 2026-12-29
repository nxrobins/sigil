import WorkerReply.Codec

namespace WorkerReply
open Functional.Wasm hiding Bytes
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Deployment

/-- Only call frames. The operation byte is always one. The caller's
    route and presentation do not travel to the child. -/
structure Request where
  nonce : Digest
  companion : Bytes
  name : Bytes
  source : Bytes
  record : Bytes
  certificate : Bytes
  budget : Nat
  input : Bytes

def field (bs tail : Bytes) : Bytes := be 4 bs.length ++ (bs ++ tail)

def frame (r : Request) : Bytes :=
  version ++ Approval.put r.nonce (1 :: (r.companion ++
    field r.name (field r.source (field r.record (field r.certificate
      (be 8 r.budget ++ field r.input []))))))

def Fits (r : Request) : Prop :=
  r.companion.length = 189 ∧ r.name.length ≤ 1024 ∧ r.source.length ≤ 65536 ∧
  r.record.length ≤ 4194304 ∧ r.certificate.length ≤ 65536 ∧
  r.budget < 256^8 ∧ r.input.length ≤ 4096

theorem frame_size {r : Request} (ok : Fits r) : (frame r).length ≤ 4330754 := by
  unfold Fits at ok
  simp only [frame,field,List.length_append,List.length_cons,List.length_nil,
    Approval.put_length,be_length,show version.length = 8 from rfl]
  omega

theorem word_split {n m k : Nat} {a b : Bytes}
    (left : n < 256^k) (right : m < 256^k) (eq : be k n ++ a = be k m ++ b) :
    n = m ∧ a = b := by
  have x := (word_iff k n _ a).mpr ⟨left,eq.symm⟩
  have y := (word_iff k m (be k m ++ b) b).mpr ⟨right,rfl⟩
  exact Prod.mk.inj (Option.some.inj (x.symm.trans y))

theorem field_split {x y a b : Bytes} (left : x.length < 256^4) (right : y.length < 256^4)
    (h : field x a = field y b) : x = y ∧ a = b := by
  have p := word_split left right h
  exact List.append_inj p.2 p.1

/-- Equality of the sent bytes also fixes the encoded certificate and
    complete record. This is a statement before hashing. -/
theorem request_unique {r s : Request} (left : Fits r) (right : Fits s)
    (eq : frame r = frame s) : r = s := by
  unfold Fits at left right
  unfold frame at eq
  obtain ⟨n,rest⟩ := Approval.put_eq.mp (List.append_cancel_left eq)
  obtain ⟨cp,rest⟩ := List.append_inj (List.cons.inj rest).2 (left.1.trans right.1.symm)
  obtain ⟨name,rest⟩ := field_split (by omega) (by omega) rest
  obtain ⟨source,rest⟩ := field_split (by omega) (by omega) rest
  obtain ⟨record,rest⟩ := field_split (by omega) (by omega) rest
  obtain ⟨cert,rest⟩ := field_split (by omega) (by omega) rest
  obtain ⟨budget,rest⟩ := word_split (by omega) (by omega) rest
  obtain ⟨input,_⟩ := field_split (by omega) (by omega) rest
  cases r; cases s
  simp only [Request.mk.injEq]
  exact ⟨n,cp,name,source,record,cert,budget,input⟩

variable {α : Type}

/-- The trusted binding supplies the actual stable certificate encoding.
    The record, companion, name and text come from the protected publication. -/
structure Link (α : Type) where
  hash : HashFrame
  stable : α → Bytes
  nonce : Digest

def request (d : Publication α) (c : Call) (link : Link α) : Request :=
  ⟨link.nonce,d.frozen.original.companion,d.frozen.name,d.frozen.text,d.held.record,
    link.stable d.held.evidence,c.budget,c.input.toList⟩

def Bounded (d : Publication α) (link : Link α) : Prop :=
  d.frozen.name.length ≤ 1024 ∧ d.frozen.text.length ≤ 65536 ∧
  d.held.record.length ≤ 4194304 ∧ (link.stable d.held.evidence).length ≤ 65536

theorem ready_size {d : Publication α} {c : Call} {link : Link α} {g e}
    (ok : d.frozen.Valid) (sizes : Bounded d link) (begun : Ready d c g e) :
    Fits (request d c link) := by
  have term := ((dispatch_iff ok _ _ _).mp begun).2.2.2.1
  exact ⟨companion_length ok,sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,
    lt_of_le_of_lt term.2.2.2.1 ok.1.2.2.2.2,
    by simp only [request,Array.length_toList]; exact Nat.le_trans term.2.1 ok.1.2.2.1⟩
end WorkerReply
