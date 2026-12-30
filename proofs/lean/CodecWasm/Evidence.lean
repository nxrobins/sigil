import CodecWasm.Invocation
import CodecWasm.Guards

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (Observed schedule)
open Functional.Wasm (Bytes)

def accepts (t : Tool) (c : Observed) (raw : Bytes) :=
  Codec.Typed.accepts t c && decide (parse raw = some (candidate t))

theorem exact_image {t c raw} (ok : accepts t c raw = true) :
    Codec.Typed.accepts t c = true ∧ raw = binary (candidate t) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,(parse_exact ok.2).2.symm⟩

theorem invalidate {t c raw} (ok : accepts t c raw = true) {d other}
    (change : c ≠ d ∨ raw ≠ other) : accepts t d other = false := by
  cases h : accepts t d other with
  | false => rfl
  | true =>
    obtain ⟨a,rfl⟩ := exact_image ok
    obtain ⟨k,rfl⟩ := exact_image h
    rcases change with left|right
    · rw [Codec.Typed.invalidate a left] at k
      contradiction
    contradiction

theorem nonmatching {t : Tool} {raw} (bad : raw ≠ binary (candidate t)) (q xs b) :
    launch t raw q xs b = none := by
  cases parsed : parse raw with
  | none =>
    unfold launch
    by_cases h : bindEntry q ∧ xs.size ≤ t.limit <;> simp [guard,h,parsed] <;> rfl
  | some m =>
    have ne : m ≠ candidate t := by
      rintro rfl
      exact bad (parse_exact parsed).2.symm
    unfold launch
    by_cases h : bindEntry q ∧ xs.size ≤ t.limit <;> simp [guard,h,parsed,ne] <;> rfl

structure Execution (t : Tool) (xs : Array Byte) (b : Nat) : Prop where
  prefixes : ∀ n, Protected t xs b (trace t xs b n).store
  sameRun : ∀ n, Link t xs b (trace t xs b n).store (sync t xs b n)
  initial : sync t xs b 0 = (0,0)
  monotone : ∀ i j, i ≤ j → Earlier (sync t xs b i) (sync t xs b j)
  ordered : ∀ i j, i ≤ j → ∃ more, more ++ (trace t xs b i).store.log = (trace t xs b j).store.log
  backward : ∀ k i, ∃ n ≤ limit t * (k+1),
    (trace t xs b n).store = memory (point t xs b k i).world
  direct : ∀ n j k ls r s w, trace t xs b n = .live ⟨.op (.call j) k,ls⟩ r s w →
    j = 0 ∨ j = 4 ∨ j = 8
  parameters : ∀ n j k ls r s w, trace t xs b n = .live ⟨.op (.call j) k,ls⟩ r s w →
    Parameters t w j s
  nested : ∀ n a q pc r s w, trace t xs b n = .called a q pc r s w →
    a.toNat < domain t ∧ (reduce q).isSome = true
  safe : ∀ n w, trace t xs b n ≠ .halt .trap w ∧
    ∀ j, trace t xs b n ≠ .halt (.forbidden j) w
  outcome : ∀ n z w, trace t xs b n = .halt z w →
    Contract t xs b z w ∧ sync t xs b n = last t xs
  result : ∀ ys, (∃ n, observe (trace t xs b n) = some ys) ↔
    (schedule t xs).fee ≤ b ∧ ys = t.compute xs.toList
  ticks : bound t xs ≤ ceiling t
  complete : ∀ n, bound t xs ≤ n →
    trace t xs b n = .halt (finalResult t xs b) (lastStore t xs b)

theorem execution {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b : Nat) :
    Execution t xs b :=
  ⟨secure hx b,link_at hx b,rfl,coherent hx b,ordered _ _,reverse_cut hx b,
    fun _ _ _ _ _ _ _ => targets hx,fun _ _ _ _ _ _ _ => arguments hx,
    fun _ _ _ _ _ _ _ => frame_safe hx,no_trap hx b,fun _ _ _ h => ⟨outcome hx h,sync_end h⟩,
    visible hx b,duration hx,finite hx b⟩

structure Verified (t : Tool) (c : Observed) (raw : Bytes) : Prop where
  earlier : Codec.Typed.Verified t c
  exactBytes : raw = binary (candidate t)
  decoded : readModule raw = some (candidate t)
  grammar : Module (candidate t) raw
  typed : Validated (candidate t)
  launchAt : ∀ q xs b, launch t raw q xs b =
      if q = expected ∧ xs.size ≤ t.limit then some (callee t,machine t xs b) else none
  execute : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b, Execution t xs b
  changed : ∀ d other, c ≠ d ∨ raw ≠ other → accepts t d other = false
  stale : ∀ other, raw ≠ other → ∀ q xs b, launch t other q xs b = none

theorem sound {t c raw} (ok : accepts t c raw = true) : Verified t c raw := by
  obtain ⟨typed,rfl⟩ := exact_image ok
  have decoded := round_trip t
  exact ⟨Codec.Typed.verify typed,rfl,(parse_exact decoded).1,module_bytes t,validation (typed_tools t),
    launch_exact decoded,fun _ hx => execution hx,fun _ _ => invalidate ok,
    fun _ ne => nonmatching (Ne.symm ne)⟩

-- Two fresh instances. Only extracted bytes of a returned invocation can
-- be used as input to the next one.
def delivered (t : Tool) (xs : Array Byte) (b : Nat) (ys : Codec.Bytes) :=
  ∃ n, observe (trace t xs b n) = some ys

def roundTrip (e d : Codec.Loops.Kind) (xs : Array Byte) (b gas : Nat) (z : Codec.Bytes) :=
  ∃ y, delivered e.tool xs b y ∧ delivered (Codec.Decoders.tool d) y.toArray gas z

theorem paired {e d : Codec.Loops.Kind} {a c u v}
    (enc : Verified e.tool a u) (dec : Verified (Codec.Decoders.tool d) c v)
    (xs : Array Byte) (hx : xs.size ≤ 4096) (b gas : Nat) (z : Codec.Bytes) :
    let p := schedule e.tool xs
    let q := schedule (Codec.Decoders.tool d) (Codec.format xs.toList).toArray
    roundTrip e d xs b gas z ↔ p.fee ≤ b ∧ q.fee ≤ gas ∧ z = 0::xs.toList := by
  have he := (enc.execute xs (by cases e <;> exact hx) b).result
  have hd := dec.execute (Codec.format xs.toList).toArray (by
    rw [List.size_toArray,Codec.length,Array.length_toList]
    cases d <;> change _ ≤ 5464 <;> omega) gas
  obtain ⟨alg,_,inv⟩ := Codec.Decoders.contractResult d (Codec.format xs.toList).toArray
  have back := (inv xs.toList).mpr (by simp)
  simp only [roundTrip,delivered,he,Codec.Loops.implements_format]
  constructor
  · rintro ⟨_,⟨paid,rfl⟩,ok⟩
    rw [hd.result,alg,back] at ok
    exact ⟨paid,ok⟩
  rintro ⟨paid,ok⟩
  refine ⟨_,⟨paid,rfl⟩,?_⟩
  rw [hd.result,alg,back]
  exact ok
def exposure (t : Tool) (raw : Bytes) (q : Request) (xs : Array Byte) (b : Nat)
    (ys : Codec.Bytes) :=
  ∃ f v n, launch t raw q xs b = some (f,v) ∧ observe (walk f n v) = some ys

theorem exact_launch (t : Tool) (raw : Bytes) (q : Request) (xs : Array Byte) (b : Nat)
    (ys : Codec.Bytes) :
    exposure t raw q xs b ys ↔
      raw = binary (candidate t) ∧ q = expected ∧ xs.size ≤ t.limit ∧
      (schedule t xs).fee ≤ b ∧ ys = t.compute xs.toList := by
  by_cases right : raw = binary (candidate t)
  · subst raw
    unfold exposure
    simp only [launch_exact (round_trip t)]
    by_cases ok : q = expected ∧ xs.size ≤ t.limit
    · rw [if_pos ok]
      simp only [Option.some.injEq,Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨_,_,n,⟨rfl,rfl⟩,view⟩
        exact ⟨ok.1,ok.2,(visible ok.2 b ys).mp ⟨n,view⟩⟩
      rintro ⟨_,_,fee,res⟩
      obtain ⟨n,view⟩ := (visible ok.2 b ys).mpr ⟨fee,res⟩
      exact ⟨_,_,n,⟨rfl,rfl⟩,view⟩
    rw [if_neg ok]
    simp only [reduceCtorEq,false_and,exists_false,true_and,false_iff]
    exact fun h => ok ⟨h.1,h.2.1⟩
  simp [exposure,nonmatching right,right]
end CodecWasm
