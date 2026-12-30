import StreamController.Reconstruct

namespace StreamController
open StreamLine StreamBudget

def planned (q : Schedule) : Quota := fun n _ => (q n).extra

def turn (q : Choice) (n : Nat) : List Pulse :=
  [.issue n] ++ List.replicate q.before (.delay n) ++ [.transfer n (q.extra+1)] ++
    List.replicate q.after (.delay n) ++ [.reply n true]

/-- The service script depends only on request credit and progress choices.
    It has no access to inputs, answers or individual event records. -/
def script (q : Schedule) : Nat → Nat → List Pulse
  | 0,_ => []
  | k+1,n => turn (q n) n ++ script q k (n+1)

variable {q : Quota} {p : Policy} {m : Memory} {a b : List Event}

theorem joined (l : Realizes q p m a) (r : Realizes q p (a.foldl change m) b) :
    Realizes q p m (a ++ b) := by
  induction a generalizing m with
  | nil => exact r
  | cons _ _ ih => exact ⟨l.1,ih l.2 r⟩

theorem waiting (q p m k n) : Realizes q p m (List.replicate k (.delay n)) ∧
    (List.replicate k (.delay n)).foldl change m = m := by
  induction k with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih => rw [List.replicate_succ];exact ⟨⟨trivial,ih.1⟩,ih.2⟩

theorem selected_bytes (p : Policy) (m : Memory) (q : Schedule) (n : Nat) (t : Task) :
    Fits (planned q) p m (.commit n (request p t) (delivered p (q n) m.rest t)) := by
  intro u same _
  cases t <;> cases u <;> simp [request] at same <;> simp_all [delivered,bytes,planned]

theorem turn_ok (p : Policy) (m : Memory) (q : Schedule) (n : Nat) (t : Task) :
    let xs := delivered p (q n) m.rest t
    let es := StreamLine.turn (q n) n (request p t) xs
    Realizes (planned q) p m es ∧
    (es.foldl change m).rest = remaining m.rest t xs ∧
    es.map (encode (planned q)) = turn (q n) n := by
  have wait (m k) := waiting (planned q) p m k n
  have eq (m k) := (wait m k).2
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold StreamLine.turn
    apply joined
    · apply joined
      · apply joined
        · exact joined ⟨trivial,trivial⟩ (wait ..).1
        · simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,change,eq]
          exact ⟨selected_bytes p m q n t,trivial⟩
      · exact (wait ..).1
    · exact ⟨trivial,trivial⟩
  · simp only [StreamLine.turn,List.foldl_append,List.foldl_cons,List.foldl_nil,eq]
    cases t <;> rfl
  · simp [StreamLine.turn,turn,encode,planned]

theorem served (p : Policy) (m : Memory) (q : Schedule) (fuel n : Nat) (t : Task) :
    let es := StreamLine.drive p q fuel n m.rest t
    Realizes (planned q) p m es ∧ es.map (encode (planned q)) <+: script q fuel n := by
  induction fuel generalizing m n t with
  | zero => exact ⟨trivial,List.nil_prefix⟩
  | succ k ih =>
    have ⟨ok,rest,encoded⟩ := turn_ok p m q n t
    dsimp only
    rw [StreamLine.drive]
    cases next : advance t (delivered p (q n) m.rest t) with
    | none =>
      simp only [List.append_nil,encoded,script]
      exact ⟨ok,List.prefix_append ..⟩
    | some u =>
      specialize ih ((StreamLine.turn (q n) n (request p t)
        (delivered p (q n) m.rest t)).foldl change m) (n+1) u
      simp only [rest] at ih
      rw [List.map_append,encoded,script]
      refine ⟨joined ok ih.1,?_⟩
      obtain ⟨tail,eq⟩ := ih.2
      exact ⟨tail,by rw [List.append_assoc,eq]⟩

end StreamController
