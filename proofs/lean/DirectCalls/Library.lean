import DirectCalls.Body

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev Graph := List Definition

def lookup (g : Graph) : Oracle := fun i x => g[i]?.bind fun d => d.spec.lookup x

structure Library where
  graph : Graph
  execute : Runner

def append (l : Library) (d : Definition) : Library :=
  ⟨l.graph ++ [d],fun i => if i = l.graph.length then activate l.execute d else l.execute i⟩

def add (l : Library) (d : Definition) :=
  if validates (lookup l.graph) l.graph.length d then some (append l d) else none

def empty : Library := ⟨[],fun _ _ _ => .fault⟩
def build (g : Graph) := g.foldlM add empty

def Ordered (g : Graph) := ∀ i d, g[i]? = some d → ∀ j ∈ refs d.code, j < i

structure Sound (l : Library) : Prop where
  realizes : Realizes (lookup l.graph) l.execute
  ordered : Ordered l.graph
  illegal : ∀ i x, lookup l.graph i x = none → ∀ s, l.execute i x s = .fault
  localCheck : ∀ i d, l.graph[i]? = some d →
    validates (lookup (l.graph.take i)) i d = true

theorem start : Sound empty := by
  constructor <;> simp [empty,Realizes,Ordered,lookup]

theorem extend {l d} (h : Sound l) (ok : validates (lookup l.graph) l.graph.length d = true) :
    Sound (append l d) := by
  constructor
  · intro i x a found s
    simp only [append,lookup] at found ⊢
    by_cases last : i = l.graph.length
    · subst i
      simp at found
      rw [if_pos rfl]
      exact activation ok h.realizes found s
    rw [if_neg last]
    apply h.realizes _ _ _ _ s
    rw [List.getElem?_append] at found
    split at found
    · exact found
    rename_i ge
    have : i - l.graph.length ≥ [d].length := by simp; omega
    rw [List.getElem?_eq_none this] at found
    contradiction
  · intro i e found j edge
    simp only [append] at found
    by_cases last : i = l.graph.length
    · subst i
      simp at found
      subst e
      exact earlier ok edge
    rw [List.getElem?_append] at found
    split at found
    · exact h.ordered _ _ found _ edge
    rename_i ge
    have : i - l.graph.length ≥ [d].length := by simp; omega
    rw [List.getElem?_eq_none this] at found
    contradiction
  · intro i x missing s
    simp only [append,lookup] at missing ⊢
    by_cases last : i = l.graph.length
    · subst i
      simp [Contract.lookup] at missing
      rw [if_pos rfl,activate,if_neg (Nat.not_lt.mpr missing)]
    rw [if_neg last]
    apply h.illegal
    unfold lookup
    by_cases lt : i < l.graph.length
    · rw [List.getElem?_append_left lt] at missing
      exact missing
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · intro i e found
    simp only [append] at found ⊢
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    simp only [List.length_append,List.length_singleton] at bound
    rw [List.take_append_of_le_length (by omega)]
    by_cases last : i = l.graph.length
    · subst i
      simp at found
      subst e
      simpa using ok
    rw [List.getElem?_append_left (by omega)] at found
    exact h.localCheck _ _ found

theorem accumulate (g : Graph) {l r} (h : Sound l) (ok : g.foldlM add l = some r) :
    Sound r ∧ r.graph = l.graph ++ g := by
  induction g generalizing l with
  | nil =>
    cases ok
    exact ⟨h,by simp⟩
  | cons d g ih =>
    simp only [List.foldlM_cons,add] at ok
    split at ok
    · rename_i checked
      obtain ⟨sound,eq⟩ := ih (extend h checked) ok
      exact ⟨sound,by rw [eq]; simp [append]⟩
    contradiction

theorem build_sound {g r} (ok : build g = some r) : Sound r ∧ r.graph = g :=
  accumulate g start ok

end DirectCalls
