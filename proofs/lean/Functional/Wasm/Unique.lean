import Functional.Wasm.Module

/- A successful derivation must determine both its abstract value and
   the exact position where the next nonterminal begins. In particular
   this argument permits nonminimal integer encodings. SIGIL still
   separately binds the complete byte string, including custom data. -/
namespace Functional.Wasm.Spec
open Equation

def PrefixUnique (P : α → Bytes → Prop) : Prop :=
  ∀ {x y : α} {a b : Bytes}, P x a → P y b → ∀ {r s : Bytes},
    a ++ r = b ++ s → x = y ∧ r = s

def Precise (P : α → Bytes → Prop) : Prop :=
  ∀ {x y bs}, P x bs → P y bs → x = y

theorem precise {P : α → Bytes → Prop} (h : PrefixUnique P) : Precise P :=
  fun p q => (h p q (r := []) (s := []) rfl).1

theorem groups_unique {stop next : Clause} {residual : Expr}
    (low : ∀ (w n : Nat) (b : UInt8), stop.apply w b.toNat 0 = some n → b.toNat < 128)
    (high : ∀ (w n v : Nat) (b : UInt8), next.apply w b.toNat n = some v → 128 ≤ b.toNat)
    (w : Nat) : PrefixUnique (Groups stop residual next w) := by
  intro x y a b p
  induction p generalizing y b with
  | last h =>
    intro q r s e
    cases q with
    | last k =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      exact ⟨Int.natCast_inj.mp (Option.some.inj (h.symm.trans k)),he⟩
    | more _ k =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact absurd (low _ _ _ h) (Nat.not_lt.mpr (high _ _ _ _ k))
  | more _ h ih =>
    intro q r s e
    cases q with
    | last k =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact absurd (low _ _ _ k) (Nat.not_lt.mpr (high _ _ _ _ h))
    | more tail k =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      obtain ⟨rfl,hs⟩ := ih tail he
      exact ⟨Int.natCast_inj.mp (Option.some.inj (h.symm.trans k)),hs⟩

theorem unsigned_unique (w : Nat) : PrefixUnique (BU w) := by
  apply groups_unique
  · intro _ _ _ h
    simp [Clause.apply,unsignedLast,Test.run,Expr.run] at h
    omega
  · intro _ _ _ _ h
    simp [Clause.apply,unsignedMore,Test.run,Expr.run] at h
    omega

theorem integer_unique (w : Nat) : PrefixUnique (BI w) := by
  have hb : PrefixUnique (BS w) := by
    apply groups_unique
    · intro _ _ _ h
      simp [Clause.apply,signedLast,Test.run,Expr.run] at h
      omega
    · intro _ _ _ _ h
      simp [Clause.apply,signedMore,Test.run,Expr.run] at h
      omega
  intro x y a b p q r s e
  exact hb p.1 q.1 e

theorem sized_unique {P : α → Bytes → Prop} (h : Precise P) :
    PrefixUnique (fun x => Sized (P x)) := by
  intro x y a b p q r s e
  cases p with
  | intro len payload =>
    cases q with
    | intro len' payload' =>
      simp only [List.append_assoc] at e
      obtain ⟨n,tail⟩ := unsigned_unique 32 len len' e
      obtain ⟨rfl,hs⟩ := List.append_inj tail n
      exact ⟨h payload payload',hs⟩

theorem section_unique (tag : UInt8) {P : α → Bytes → Prop} (h : PrefixUnique P) :
    PrefixUnique (fun x => Section tag (P x)) := by
  intro x y a b p q r s e
  cases p with
  | present hp =>
    cases q with
    | present hq => exact sized_unique (P := P) (precise h) hp hq (List.cons.inj e).2

theorem series_unique {P : α → Bytes → Prop} (h : PrefixUnique P)
    {xs ys a b} (p : Series P xs a) (q : Series P ys b) (n : xs.length = ys.length)
    {r s : Bytes} (e : a ++ r = b ++ s) : xs = ys ∧ r = s := by
  induction p generalizing ys b with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,e⟩
    | cons => simp at n
  | cons x rest ih =>
    cases q with
    | nil => simp at n
    | cons y more =>
      simp only [List.append_assoc] at e
      obtain ⟨rfl,tail⟩ := h x y e
      obtain ⟨rfl,hs⟩ := ih more (by simpa using n) tail
      exact ⟨rfl,hs⟩

theorem vector_unique {P : α → Bytes → Prop} (h : PrefixUnique P) :
    PrefixUnique (VectorOf P) := by
  intro x y a b p q r s e
  cases p with
  | intro n body =>
    cases q with
    | intro m body' =>
      simp only [List.append_assoc] at e
      obtain ⟨count,tail⟩ := unsigned_unique 32 n m e
      exact series_unique h body body' count tail

theorem equal_map {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {xs ys : List α} (e : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using e.symm
  | cons _ _ ih =>
    cases ys with
    | nil => simp at e
    | cons =>
      obtain ⟨a,b⟩ := List.cons.inj e
      rw [hf _ _ a,ih b]

theorem name_unique : PrefixUnique Bname := by
  intro x y a b p q r s e
  exact sized_unique (P := fun (t : String) bs => NameOK t ∧ bs = t.toUTF8.data.toList) (by
    rintro u v bs ⟨hu,rfl⟩ ⟨hv,e⟩
    apply String.toList_inj.mp
    apply equal_map (f := Char.toNat) (fun _ _ => Char.toNat_inj.mp)
    rw [hu.2.1,hv.2.1,e]) p q e

theorem type_byte_unique (t u : Kind) : typeByte t = typeByte u → t = u := by
  cases t <;> cases u <;> decide

theorem result_unique : PrefixUnique Bresult := by
  apply sized_unique (P := fun (ts : List Kind) bs => bs = ts.map typeByte)
  rintro x y bs rfl e
  exact equal_map type_byte_unique e

theorem type_unique : PrefixUnique Btype := by
  intro x y a b p q r s e
  cases x; cases y
  cases p with
  | func t u =>
    cases q with
    | func t' u' =>
      simp only [List.cons_append,List.cons.injEq,List.append_assoc,true_and] at e
      obtain ⟨rfl,tail⟩ := result_unique t t' e
      obtain ⟨rfl,hs⟩ := result_unique u u' tail
      exact ⟨rfl,hs⟩

theorem import_unique : PrefixUnique Bimport := by
  intro x y a b p q r s e
  cases p with
  | func m f i =>
    cases q with
    | func m' f' i' =>
      simp only [List.append_assoc] at e
      obtain ⟨rfl,tail⟩ := name_unique m m' e
      obtain ⟨rfl,last⟩ := name_unique f f' tail
      obtain ⟨rfl,hs⟩ := unsigned_unique 32 i i' (List.cons.inj last).2
      exact ⟨rfl,hs⟩

theorem external_unique : PrefixUnique ExternIdx := by
  intro x y a b p q r s e
  cases p <;> cases q <;> rename_i i _ _ j
  all_goals obtain ⟨tag,tail⟩ := List.cons.inj e
  all_goals try exact absurd tag (by decide)
  all_goals
    obtain ⟨rfl,hs⟩ := unsigned_unique 32 i j tail
    exact ⟨rfl,hs⟩

theorem export_unique : PrefixUnique Bexport := by
  intro x y a b p q r s e
  cases p with
  | intro n i =>
    cases q with
    | intro n' i' =>
      simp only [List.append_assoc] at e
      obtain ⟨rfl,tail⟩ := name_unique n n' e
      obtain ⟨rfl,hs⟩ := external_unique i i' tail
      exact ⟨rfl,hs⟩


theorem table_unique : PrefixUnique Btable := by
  intro x y a b p q r s e
  cases p with
  | funcref lo hi =>
    cases q with
    | funcref lo' hi' =>
      simp only [List.append_assoc,List.append_cancel_left_eq] at e
      obtain ⟨rfl,tail⟩ := unsigned_unique 64 lo lo' e
      obtain ⟨rfl,hs⟩ := unsigned_unique 64 hi hi' tail
      exact ⟨rfl,hs⟩

theorem memory_unique : PrefixUnique Bmem := by
  intro x y a b p q r s e
  cases p with
  | memory32 n =>
    cases q with
    | memory32 m => exact unsigned_unique 64 n m (List.cons.inj e).2

theorem global_unique : PrefixUnique Bglobal := by
  intro x y a b p q r s e
  cases p with
  | mut32 n =>
    cases q with
    | mut32 m =>
      simp only [opcode,List.append_assoc,List.append_cancel_left_eq] at e
      obtain ⟨rfl,tail⟩ := integer_unique 32 n m e
      exact ⟨rfl,(List.cons.inj tail).2⟩

theorem element_unique : PrefixUnique Belem := by
  intro x y a b p q r s e
  cases p with
  | active mode idx off elems =>
    cases q with
    | active mode' idx' off' elems' =>
      simp only [List.append_assoc] at e
      obtain ⟨_,tail⟩ := unsigned_unique 32 mode mode' e
      obtain ⟨rfl,exp⟩ := unsigned_unique 32 idx idx' tail
      obtain ⟨rfl,last⟩ := integer_unique 32 off off' (List.cons.inj exp).2
      obtain ⟨rfl,hs⟩ := vector_unique (unsigned_unique 32) elems elems'
        (List.append_cancel_left last)
      exact ⟨rfl,hs⟩

theorem vector_section_unique {P : α → Bytes → Prop} (h : PrefixUnique P)
    (tag : UInt8) : PrefixUnique (fun xs => Section tag (VectorOf P xs)) :=
  section_unique tag (P := VectorOf P) (vector_unique h)

theorem header_unique : PrefixUnique Header := by
  intro x y a b p q r s e
  cases x; cases y
  cases p with
  | intro t i f a m g ex l =>
    cases q with
    | intro t' i' f' a' m' g' ex' l' =>
      simp only [List.append_assoc,List.append_cancel_left_eq] at e
      obtain ⟨rfl,e⟩ := vector_section_unique type_unique _ t t' e
      obtain ⟨rfl,e⟩ := vector_section_unique import_unique _ i i' e
      obtain ⟨ef,e⟩ := vector_section_unique (unsigned_unique 32) _ f f' e
      obtain ⟨ea,e⟩ := vector_section_unique table_unique _ a a' e
      obtain ⟨em,e⟩ := vector_section_unique memory_unique _ m m' e
      obtain ⟨eg,e⟩ := vector_section_unique global_unique _ g g' e
      obtain ⟨rfl,e⟩ := vector_section_unique export_unique _ ex ex' e
      obtain ⟨el,hs⟩ := vector_section_unique element_unique _ l l' e
      simp only [List.cons.injEq,Prod.mk.injEq,and_true] at ef ea em eg el
      obtain ⟨rfl,rfl⟩ := ea
      obtain ⟨rfl,rfl,rfl⟩ := el
      cases ef; cases em; cases eg
      exact ⟨rfl,hs⟩

theorem local_unique : PrefixUnique Local := by
  intro x y a b p q r s e
  cases p with
  | one n =>
    cases q with
    | one m =>
      simp only [List.append_assoc] at e
      obtain ⟨_,tail⟩ := unsigned_unique 32 n m e
      obtain ⟨t,hs⟩ := List.cons.inj tail
      exact ⟨type_byte_unique _ _ t,hs⟩


set_option maxRecDepth 2048 in
theorem immediate_unique {i j : Inst} {a b : Bytes} (p : Immediate i a)
    (q : Immediate j b) (h : opcode i = opcode j) {r s : Bytes} (e : a ++ r = b ++ s) :
    i = j ∧ r = s := by
  cases i <;> cases j <;> simp only [opcode] at h <;> try exact absurd h (by decide)
  all_goals simp only [Immediate] at p q
  all_goals first
    | obtain ⟨rfl,hs⟩ := unsigned_unique 32 p q e
      exact ⟨rfl,hs⟩
    | obtain ⟨rfl,hs⟩ := integer_unique _ p q e
      exact ⟨rfl,hs⟩
    | subst a; subst b; exact ⟨rfl,e⟩
    | obtain ⟨_,_,u,v,_,rfl⟩ := p
      obtain ⟨_,_,u',v',_,rfl⟩ := q
      simp only [List.append_assoc] at e
      obtain ⟨_,tail⟩ := unsigned_unique 32 u u' e
      exact ⟨rfl,(unsigned_unique 64 v v' tail).2⟩

inductive Lead where
  | stop | atom | block | loop | cond
deriving DecidableEq

def lead (b : UInt8) : Lead :=
  if b = endByte ∨ b = elseByte then .stop
  else if b = blockByte then .block
  else if b = loopByte then .loop
  else if b = ifByte then .cond
  else .atom

def form : Code → Lead
  | .stop => .stop
  | .op .. => .atom
  | .block .. => .block
  | .loop .. => .loop
  | .cond .. => .cond

def Delimiter (b : UInt8) := b = endByte ∨ b = elseByte

theorem stream_lead {c bs} (p : Stream c bs) {d : UInt8} (hd : Delimiter d)
    (r : Bytes) : (bs ++ d :: r).head?.map lead = some (form c) := by
  cases p with
  | nil => rcases hd with rfl | rfl <;> rfl
  | @cons i _ _ _ _ _ => cases i <;> rfl
  | block | loop | cond => rfl


theorem same_form {x y a b} (p : Stream x a) (q : Stream y b)
    {d f : UInt8} (hd : Delimiter d) (hf : Delimiter f) {r s : Bytes}
    (e : a ++ d :: r = b ++ f :: s) : form x = form y := by
  have h := stream_lead p hd r
  rw [e,stream_lead q hf] at h
  exact Option.some.inj h.symm

/-- A nested expression is self-delimiting even when followed by more
    instructions. The two derivations need not assume the same delimiter. -/
theorem stream_unique {x y a b} (p : Stream x a) (q : Stream y b)
    {d f : UInt8} (hd : Delimiter d) (hf : Delimiter f) {r s : Bytes}
    (e : a ++ d :: r = b ++ f :: s) : x = y ∧ d = f ∧ r = s := by
  have same := same_form p q hd hf e
  induction p generalizing y b d f r s with
  | nil =>
    cases q <;> simp only [form] at same <;> try contradiction
    exact ⟨rfl,List.cons.inj e⟩
  | cons arg c ih =>
    cases q <;> simp only [form] at same <;> try contradiction
    rename_i arg' rest'
    simp only [List.cons_append,List.cons.injEq,List.append_assoc] at e
    obtain ⟨rfl,tail⟩ := immediate_unique arg arg' e.1 e.2
    obtain ⟨rfl,hs⟩ := ih rest' hd hf tail (same_form c rest' hd hf tail)
    exact ⟨rfl,hs⟩
  | block b c inner rest | loop b c inner rest =>
    cases q <;> simp only [form] at same <;> try contradiction
    rename_i inner' rest'
    simp only [List.append_assoc,List.append_cancel_left_eq,List.singleton_append] at e
    obtain ⟨rfl,_,tail⟩ := inner inner' (.inl rfl) (.inl rfl) e (same_form b inner' (.inl rfl) (.inl rfl) e)
    obtain ⟨rfl,hs⟩ := rest rest' hd hf tail (same_form c rest' hd hf tail)
    exact ⟨rfl,hs⟩
  | cond t u c yes no rest =>
    cases q <;> simp only [form] at same <;> try contradiction
    rename_i yes' no' rest'
    simp only [List.append_assoc,List.append_cancel_left_eq,List.singleton_append] at e
    obtain ⟨rfl,_,tail⟩ := yes yes' (.inr rfl) (.inr rfl) e (same_form t yes' (.inr rfl) (.inr rfl) e)
    obtain ⟨rfl,_,tail'⟩ := no no' (.inl rfl) (.inl rfl) tail (same_form u no' (.inl rfl) (.inl rfl) tail)
    obtain ⟨rfl,hs⟩ := rest rest' hd hf tail' (same_form c rest' hd hf tail')
    exact ⟨rfl,hs⟩


theorem function_unique_aux {x y a b} (p : Func x a) (q : Func y b)
    (e : a = b) : x = y := by
  cases x; cases y
  cases p with
  | intro locals _ code =>
    cases q with
    | intro locals' _ code' =>
      simp only [List.append_assoc] at e
      obtain ⟨rfl,tail⟩ := vector_unique local_unique locals locals' e
      obtain ⟨rfl,_⟩ := stream_unique code code' (.inl rfl) (.inl rfl) tail
      rfl

theorem function_unique : Precise Func := fun p q => function_unique_aux p q rfl

/-- The abstract module discards custom sections. The exact host profile
    is established separately by accepted_module. -/
theorem module_unique_aux {d d' b b' a c} (p : Module d b a) (q : Module d' b' c)
    (e : a = c) :
    d = d' ∧ b = b' := by
  cases p with
  | intro _ _ hdr body _ =>
    cases q with
    | intro _ _ hdr' body' _ =>
      simp only [List.append_assoc] at e
      obtain ⟨rfl,tail⟩ := header_unique hdr hdr' e
      obtain ⟨eq,_⟩ := vector_section_unique (sized_unique (P := Func) function_unique)
        codeId body body' tail
      exact ⟨rfl,(List.cons.inj eq).1⟩

theorem module_unique {d d' b b' bytes} (p : Module d b bytes) (q : Module d' b' bytes) :
    d = d' ∧ b = b' :=
  module_unique_aux p q rfl

end Functional.Wasm.Spec
