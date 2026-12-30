import ReadHelpers.Routes

namespace ReadHelpers.Output
open CsvRead ReadRuntime

def issue (c : Config) (g : Option (Nat × Bool)) :=
  drive graph (step c) (if g.isSome then 23 else 32) (2,11) [(1,2),(0,1)]
    (.ready c.bump (c.bump+c.length) g) (reserved g.isSome).reverse

def updating (c : Config) (g : Option (Nat × Bool)) (v : Value) :=
  drive graph (step c) (if g.isSome then 20 else 29) (2,15) [(1,2),(0,1)]
    v (reserved g.isSome ++ atFn 2 [11,12,13]).reverse

def writing (c : Config) (g : Option (Nat × Bool)) (v : Value) :=
  drive graph (step c) (if g.isSome then 12 else 21) (1,7) [(0,1)] v
    (reserved g.isSome ++ assign ++ atFn 2 [18,20] ++ atFn 1 [2,3,5]).reverse

def packed (c : Config) (g : Option (Nat × Bool)) (v : Value) :=
  drive graph (step c) (if g.isSome then 3 else 12) (0,7) [] v
    (reserved g.isSome ++ transfer ++ atFn 1 [10,12] ++ atFn 0 [1,2,3,5]).reverse

variable {c : Config}

theorem assignment (g) :
    issue c g = updating c g
      (if c.arena.setOK then .reserved c.bump ((c.bump+c.length) % word) g
       else .error ⟨g,some ((c.bump+c.length) % word,false),none⟩) := by
  cases g <;> rfl

theorem copy (g k) : updating c g (.reserved c.bump k g) =
    writing c g (if c.arena.copyOK then .written c.bump k g
      else .error ⟨g,some (k,true),some (c.bump,c.length,false)⟩) := by
  cases g <;> rfl

theorem success (g k) : writing c g (.written c.bump k g) =
    packed c g (.packed ⟨g,some (k,true),some (c.bump,c.length,true)⟩
      (pack c.bump (c.length % word))) := by
  cases g <;> rfl

theorem committed (g) (ok : c.bump+c.length < word) :
    issue c g = some (finish c g) := by
  have size : c.length < word := by omega
  rw [assignment,Nat.mod_eq_of_lt ok]
  simp only [finish]
  split
  next =>
    rw [copy]
    cases h : c.arena.copyOK
    · cases g <;> rfl
    · simp only [if_true]
      rw [success,Nat.mod_eq_of_lt size]
      cases g <;> rfl
  next => cases g <;> rfl

end ReadHelpers.Output
