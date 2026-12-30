import ParserSecurity.Operands

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Addresses outside the currently initialized regions may have arbitrary
-- contents. The proof must rule out an observation of these bytes.
abbrev RAM := Nat → Nat

def paint (ram : RAM) (p : Nat) (bs : List Nat) : RAM := fun i =>
  if i < p then ram i else bs[i-p]?.getD (ram i)

def slice (ram : RAM) (p n : Nat) : List Nat :=
  (List.range n).map (fun i => ram (p+i))

def base (xs : Input) := 1024 + xs.length
def cursor (xs : Input) (a : Arena) := base xs + a.data.length

def page (initial : RAM) (xs : Input) (a : Arena) :=
  paint (paint initial 1024 (xs.map Fin.val)) (base xs) a.data

theorem frame {p i : Nat} {bs : List Nat} (ram : RAM)
    (out : i < p ∨ p + bs.length ≤ i) : paint ram p bs i = ram i := by
  unfold paint
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem stores (ram : RAM) (p i : Nat) {bs : List Nat} {v : Nat}
    (h : bs[i]? = some v) : paint ram p bs (p+i) = v := by
  simp [paint,h,show ¬p+i < p by omega]

theorem successive (ram : RAM) (p : Nat) (a b : List Nat) :
    paint ram p (a ++ b) = paint (paint ram p a) (p + a.length) b := by
  funext i
  by_cases low : i < p + a.length
  · rw [frame _ (.inl low)]
    by_cases lt : i < p
    · simp [paint,lt]
    simp [paint,lt,List.getElem?_append_left (show i-p < a.length by omega)]
  · unfold paint
    rw [if_neg (by omega),if_neg low,if_neg (by omega),
      List.getElem?_append_right (show a.length ≤ i-p by omega),
      List.getElem?_eq_none (show a.length ≤ i-p by omega),Nat.sub_sub]
    rfl

theorem slice_append (ram : RAM) (p : Nat) (left part right : List Nat) :
    slice (paint ram p (left ++ part ++ right)) (p+left.length) part.length = part := by
  apply List.ext_getElem
  · simp [slice]
  intro i hi hj
  simp only [slice,List.getElem_map,List.getElem_range]
  rw [Nat.add_assoc]
  apply stores
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega)]
  simp [List.getElem?_eq_getElem hj]

theorem input_byte {xs : Input} {p : Nat} {x : Byte} (ram : RAM) (a : Arena)
    (lo : 1024 ≤ p) (h : xs[p-1024]? = some x) :
    p < base xs ∧ slice (page ram xs a) p 1 = [x.val] := by
  have upper : p < base xs := by
    have hlt := (List.getElem?_eq_some_iff.mp h).choose
    unfold base
    omega
  refine ⟨upper,?_⟩
  have v : paint ram 1024 (xs.map Fin.val) (1024 + (p-1024)) = x.val :=
    stores _ _ _ (by simp [h])
  rw [Nat.add_sub_of_le lo] at v
  change [paint _ _ _ (p+0)] = _
  rw [Nat.add_zero,frame _ (.inl upper),v]

theorem record_bytes {xs : Input} {a : Arena} {t x : Nat} (ram : RAM)
    (loc : Located (base xs) a) (full : a.slot = .complete t x) :
    slice (page ram xs a) a.ptr 4 = (bytes (.record t x)).take 4 ∧
    slice (page ram xs a) (a.ptr+4) 8 = (bytes (.record t x)).drop 4 := by
  let r := paint ram 1024 (xs.map Fin.val)
  have left := slice_append r (base xs) a.prior (little 4 t) (little 8 x)
  have right := slice_append r (base xs) (a.prior ++ little 4 t) (little 8 x) []
  have take : (bytes (.record t x)).take 4 = little 4 t := by
    unfold bytes
    exact little_width 4 t ▸ List.take_left (l₁ := little 4 t) (l₂ := little 8 x)
  have drop : (bytes (.record t x)).drop 4 = little 8 x := by
    unfold bytes
    exact little_width 4 t ▸ List.drop_left (l₁ := little 4 t) (l₂ := little 8 x)
  unfold Located at loc
  rw [take,drop]
  simp only [List.append_nil,List.length_append,little_width] at left right
  simp only [page,Arena.data,full,Slot.data,bytes,loc,List.append_assoc,Nat.add_assoc] at *
  exact ⟨left,right⟩

theorem page_update {o v xs s e t} (step : Step o v xs s e t) (ram : RAM) :
    page ram xs t.arena = paint (page ram xs s.arena) (cursor xs s.arena) (writes e) := by
  unfold page cursor
  rw [step.updates.1,successive]

end ParserSecurity
