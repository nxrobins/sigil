import ResultCarrier.Layout

namespace ResultCarrier
open Fallible
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- At the continuation after evaluating any payload, a fresh tag local
-- must not overwrite its value. The result points into the new arena.
theorem construct {m node ok} (accepted : readTag m node = some ok)
    (xs last rest r p dst tag src) (fresh : src ≠ tag) :
    operations xs last (.bit tag (readTag m node).get! :: .wrap dst tag src :: rest) r p =
      .event (.pay .record) (.event (.record ok.toNat (r src).word)
        (operations xs last rest
          (assign (assign r tag (.scalar ok.toNat)) dst (.ref p ok.toNat (r src).word))
          (p + 12))) := by
  rw [accepted]
  simp [operations,assign,Value.word,fresh]

theorem round_trip {m node ok} (accepted : readTag m node = some ok)
    {v} (fits : v < 2^64) (prior : List Nat) (q r : Trace) :
    let e := Fallible.Event.record (readTag m node).get!.toNat v
    let out := prior ++ heap (q ++ e :: r)
    let obj := (out.drop (prior.length + size q)).take 12
    out.take (prior.length + size q) = prior ++ heap q ∧
      unpack (obj.take 4) = ok.toNat ∧ unpack (obj.drop 4) = v := by
  rw [accepted]
  have h := isolated prior q r (.record ok.toNat v)
  refine ⟨h.1,?_⟩
  have eq : ((prior ++ heap (q ++ .record ok.toNat v :: r)).drop
    (prior.length + size q)).take 12 = bytes (.record ok.toNat v) := h.2
  change unpack (((prior ++ heap (q ++ .record ok.toNat v :: r)).drop
    (prior.length + size q)).take 12 |>.take 4) = _ ∧ _
  simp only [Option.get!_some,eq]
  exact fields (by cases ok <;> decide) fits

-- Failure inside payload evaluation precludes any later effect, in
-- particular reservation or partial initialization of a result record.
theorem refused_payload {q b m} (bad : ¬ Fits b m q) (r : Trace) :
    settle b m (q ++ r) = settle b m q := by
  induction q generalizing b m with
  | nil => simp [Fits,fuel,size] at bad
  | cons e q ih =>
    simp only [List.cons_append,settle]
    split
    · rename_i ok
      rw [ih (fun fit => bad (fits_cons.mpr ⟨ok.1,ok.2,fit⟩))]
    rfl

theorem debit (q : Trace) (tag v extra) (tail : Trace) :
    settle (fuel q) (size q + extra) (q ++ .pay .record :: .record tag v :: tail) =
      ⟨q, some (.pay .record)⟩ := by
  rw [resume (show Fits (fuel q) (size q + extra) q from ⟨Nat.le_refl _,by omega⟩)]
  simp [settle,fee]

theorem space (q : Trace) (tag v b) {extra : Nat} (short : extra < 12) (tail : Trace) :
    settle (fuel q + 1 + b) (size q + extra) (q ++ .pay .record :: .record tag v :: tail) =
      ⟨q ++ [.pay .record], some (.record tag v)⟩ := by
  rw [resume (show Fits (fuel q + 1 + b) (size q + extra) q from ⟨by omega,by omega⟩)]
  simp [settle,fee,width,Nat.not_le.mpr short,show 1 ≤ fuel q + 1 + b - fuel q by omega]

-- Interpret the four headers independently. The digit payment is before
-- either comparison. The identity call belongs to the final payload.
def make (ok : Bool) (p n : Nat) (q : Trace) : Attempt :=
  ⟨q ++ [.pay .record,.record ok.toNat n], if ok then .pass n else .stop p n⟩

def scan (m : Mask) (p x : Nat) :=
  if x < 48 then make (readTag m (header m.low false)).get! p 1 [.pay .digit]
  else if x > 57 then make (readTag m (header m.high false)).get! p 2 [.pay .digit]
  else make (readTag m (header m.digit true)).get! p (x-48) [.pay .digit]

theorem scan_eq (m p x) : scan m p x = ascii.run p x := by
  obtain ⟨a,b,c,_⟩ := sites m
  unfold scan
  rw [a,b,c]
  unfold Scan.run
  split <;> first | rfl | split <;> rfl

def pair (m : Mask) (a b : Nat) :=
  (scan m 0 a).next fun x =>
    (scan m 12 b).next fun y =>
      make (readTag m (header m.pair true)).get! 24 (id x * 10 + y) [.pay .identity]

theorem pair_eq (m a b) : pair m a b = typedPair ascii 10 a b := by
  unfold pair
  simp only [scan_eq,(sites m).2.2.2]
  rfl

def interpret (m : Mask) : Input → Plan
  | a::b::_ =>
    let r := pair m a.val b.val
    (typedFinish r.result).prepend (enter a.val b.val ++ r.trace)
  | _ => ⟨[],[]⟩

theorem same_trace (m xs) : interpret m xs = typedRun xs := by
  match xs with
  | [] | [_] => rfl
  | _::_::_ => simp only [interpret,pair_eq,typedRun]

end ResultCarrier
