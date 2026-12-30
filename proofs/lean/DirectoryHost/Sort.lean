import DirectoryHost.Names

namespace DirectoryHost

def compareBytes (a b : Bytes) := decide (a ≤ b)
def sorted (xs : List Bytes) := (xs.map loss).mergeSort compareBytes
def render (xs : List Bytes) : Bytes := [10].intercalate (sorted xs)

theorem permutation (xs) : (sorted xs).Perm (xs.map loss) :=
  List.mergeSort_perm ..

theorem ordered (xs) : (sorted xs).Pairwise (· ≤ ·) := by
  have t : ∀ a b c, compareBytes a b → compareBytes b c → compareBytes a c := by
    simp only [compareBytes,decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  have all : ∀ a b, (compareBytes a b || compareBytes b a) = true := by
    simp only [compareBytes,Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total
  simpa [compareBytes,sorted] using List.pairwise_mergeSort t all (xs.map loss)

theorem unique {xs ys} (members : ys.Perm (xs.map loss))
    (order : ys.Pairwise (· ≤ ·)) : ys = sorted xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm) order (ordered xs)
    (members.trans (permutation xs).symm)

theorem stable {xs ys} (perm : xs.Perm ys) : render xs = render ys := by
  have eq := unique ((permutation xs).trans (perm.map loss)) (ordered xs)
  unfold render
  rw [eq]

def weight (xs : List Bytes) := xs.flatten.length

theorem weigh {xs ys} (p : xs.Perm ys) : weight xs = weight ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [weight] at ih ⊢; exact ih
  | swap => simp [weight]; omega
  | trans _ _ h g => exact h.trans g

theorem joined (xs : List Bytes) :
    (([10] : Bytes).intercalate xs).length = weight xs + (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.intercalate,weight]
    | cons y ys =>
      change (x ++ ([10] ++ ([10] : Bytes).intercalate (y::ys))).length = _
      simp only [List.length_append,ih,weight,List.flatten_cons,List.length_cons,List.length_nil]
      omega

theorem size (xs) : (render xs).length = weight (xs.map loss) + (xs.length - 1) := by
  rw [render,joined,weigh (permutation xs),(permutation xs).length_eq,List.length_map]

theorem bound (xs) :
    weight xs + (xs.length - 1) ≤ (render xs).length ∧
    (render xs).length ≤ 3 * weight xs + (xs.length - 1) := by
  rw [size]
  suffices weight xs ≤ weight (xs.map loss) ∧ weight (xs.map loss) ≤ 3 * weight xs by omega
  induction xs with
  | nil => decide
  | cons a bs ih =>
    have := loss_size a
    simp only [weight,List.map_cons,List.flatten_cons,List.length_append] at ih ⊢
    omega

end DirectoryHost
