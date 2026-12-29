import HttpShim.Listing

namespace HttpShim.Listing
open HttpHost

/-- Private control evidence only. Block 14 is the Option::map site
    (GET never calls the body closure). Blocks 26, 36, 61, 63 and 68
    are header read, expansion, push, fetch and output respectively. -/
def sites (xs : List Nat) := xs.filter fun i => [14,26,36,61,63,68].contains i

theorem join (xs ys) : sites (xs ++ ys) = sites xs ++ sites ys := by
  simp [sites]

theorem repeat_push (n) : sites (pushes n) = List.replicate n 61 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pushes,join,ih,List.replicate_succ]
    rfl

def post (out : Bool) := if out then [63,68] else [63]
def field (sec : Bool) := if sec then [14,26,36] else [14,26]

def expected (out : Bool) : Stop → List Nat
  | .exports | .url | .grant => []
  | .body | .size _ => [14]
  | .text _ => [14,26]
  | .expand => [14,26,36]
  | .loop sec n ok => field sec ++ List.replicate n 61 ++ if ok then post out else []
  | .bare => [14] ++ post out

theorem selection (m e out) : sites (inner m e out) = expected out e := by
  have entry : sites (0 :: head m) = [] := by cases m <;> decide
  by_cases h : e = .exports
  · rw [h]; rfl
  rw [inner,if_neg h,← List.cons_append,join,entry,List.nil_append]
  cases e with
  | size sec | text sec => cases sec <;> rfl
  | loop sec n ok =>
    rw [tail,join,join,repeat_push]
    cases sec <;> cases out <;> cases ok <;> rfl
  | _ => cases out <;> rfl

theorem touches (m e out) :
    (63 ∈ inner m e out ↔ e.fetch = true) ∧
    (68 ∈ inner m e out ↔ e.fetch = true ∧ out = true) ∧
    (36 ∈ inner m e out ↔ e = .expand ∨ ∃ n ok, e = .loop true n ok) := by
  have read (i) (mem : [14,26,36,61,63,68].contains i = true) :
      i ∈ inner m e out ↔ i ∈ expected out e := by
    rw [← selection m,sites,List.mem_filter,mem,eq_self,and_true]
  rw [read 63 (by decide),read 68 (by decide),read 36 (by decide)]
  cases e with
  | loop s n ok =>
    cases s <;> cases ok <;> cases out <;>
      simp [expected,Stop.fetch,field,post,List.mem_replicate]
  | _ => cases out <;> simp [expected,Stop.fetch,post]

theorem early (m e out) (h : e = .exports ∨ e = .url ∨ e = .grant)
    {xs} (sub : xs <+: inner m e out) :
    sites xs = [] := by
  obtain ⟨ys,hys⟩ := sub
  have r := selection m e out
  rw [← hys,join] at r
  rcases h with rfl|rfl|rfl <;> exact (List.append_eq_nil_iff.mp r).1

theorem committed (m sec n out ok) :
    (inner m (.loop sec n ok) out).count 61 = n := by
  have eq := selection m (.loop sec n ok) out
  have count := congrArg (List.count 61) eq
  simp only [sites] at count
  cases sec <;> cases out <;> cases ok <;> simpa [expected,field,post] using count

end HttpShim.Listing
