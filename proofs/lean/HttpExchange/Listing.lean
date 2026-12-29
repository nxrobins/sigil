import HttpExchange.Success

namespace HttpExchange.Listing
open HttpHost

abbrev Graph := List (List Nat)

/-- Slot 105 denotes normal function return. An empty slot is an
    excluded cleanup path or an impossible discriminant. -/
def graph : Graph := [
  [1],[2],[3],[4],[5],[6],[7],[10,9,8],[],[12,11,8],
  [79],[21],[13],[14],[15],[16],[18,17,8],[19],[20],[15],
  [30],[22],[23],[24],[26,25,8],[27],[28],[23],[29],[30],
  [31],[32],[33,34,8],[35],[102],[36],[37],[73,38],[39],[40],
  [41],[42],[43],[44,45,8],[46],[103],[47],[49,48],[50],[81],
  [51],[52],[53],[54],[55,56,8],[57],[104],[60,59,8],[],[61],
  [61],[70,62],[64,63,8],[65],[65],[70,66],[67],[68],[70],[],
  [71],[72],[77],[75,74],[76],[82],[82],[78],[6],[80],
  [86],[82],[83,93],[84],[85],[86],[105],[],[],[],
  [],[],[],[83],[],[],[],[],[],[],
  [],[],[83],[82],[81]]

def walk (g : Graph) : Nat → List Nat → Nat → Prop
  | pc,[],endPc => pc = endPc
  | pc,x::xs,endPc => x ∈ g[pc]?.getD [] ∧ walk g x xs endPc

noncomputable instance (g pc xs z) : Decidable (walk g pc xs z) := by
  induction xs generalizing pc with
  | nil => rw [walk]; infer_instance
  | cons x xs ih => rw [walk]; have := ih x; infer_instance

theorem append {g i j k xs ys} (a : walk g i xs j) (b : walk g j ys k) :
    walk g i (xs ++ ys) k := by
  induction xs generalizing i with
  | nil => rw [walk] at a; rwa [a]
  | cons x xs ih =>
    rw [walk] at a
    exact ⟨a.1,ih a.2⟩

def entry := [1,2,3,4,5,6]
def exhausted := [7,10,79,80,86,105]
def beginAt : Method → List Nat
  | .get => [7,9,12,13,14,15]
  | .post => [7,9,11,21,22,23]

def loop : Method → Nat
  | .get => 15
  | .post => 23

def field : Method → List Nat
  | .get => [16,17,19,15]
  | .post => [24,25,27,23]

def fields (m : Method) (n : Nat) := (List.replicate n (field m)).flatten

def send : Method → List Nat
  | .get => [16,18]
  | .post => [24,26,28]

def callSite : Method → Nat
  | .get => 18
  | .post => 28

def start (m : Method) (n : Nat) := beginAt m ++ fields m n ++ send m

theorem headers (m n) : walk graph (loop m) (fields m n) (loop m) ∧
    (fields m n).length = 4*n := by
  induction n with
  | zero => simp [walk,fields]
  | succ n ih =>
    rw [show fields m (n+1) = field m ++ fields m n by
      simp [fields,List.replicate_succ]]
    refine ⟨append (by cases m <;> decide) ih.1,?_⟩
    rw [List.length_append,ih.2,show (field m).length = 4 by cases m <;> rfl]
    omega

theorem begins (m n) : walk graph 6 (start m n) (callSite m) := by
  exact append (append (j:=loop m) (by cases m <;> decide) (headers m n).1)
    (by cases m <;> decide)

inductive Exit where
  | waiting | transport | body | status | missing | privateFields | refused
  | follow (next : Method)
  deriving DecidableEq, Repr

def branch (p : Parser) (g : Grants) (q : Request) : Reply → Exit
  | .pending => .waiting
  | .failed => .transport
  | .response s loc _ =>
    if 300 ≤ s ∧ s < 400 then
      match loc with
      | none => .missing
      | some text =>
        if q.fields ≠ [] then .privateFields
        else match validate g (nextMethod q.method s) (-502) (-403) (p.join q.url.absolute text) with
          | .deny _ => .refused
          | .pass _ => .follow (nextMethod q.method s)
    else if 400 ≤ s then .status else .body

theorem follow {p g q y m} : branch p g q y = .follow m ↔
    ∃ r, Link p g y q r ∧ r.method = m := by
  simp only [link_iff]
  cases y with
  | response s l b =>
    by_cases range : 300 ≤ s ∧ s < 400
    · cases l with
      | none => simp [branch,range,step,redirect]
      | some text =>
        by_cases empty : q.fields = []
        · simp [branch,range,step,redirect,empty]
          split <;> simp_all
        · simp [branch,range,step,redirect,empty]
    · simp [branch,step,range];split <;> simp
  | _ => simp [branch,step]

def back : Method → List Nat
  | .get => [20,30,31,32]
  | .post => [29,30,31,32]

def switchTo : Method → Method → List Nat
  | .get,_ => [59,61,70]
  | .post,.post => [60,61,62,63,65,70]
  | .post,.get => [60,61,62,64,65,66,67,68,70]

def ending (m : Method) (x : Exit) : List Nat :=
  let dropAll := [83,84,85,86,105]
  let dropResponse := [82,93] ++ dropAll
  let dropText := 81 :: dropResponse
  let response := back m ++ [33,35,36,37]
  let location := response ++ [38,39,40,41,42,43]
  let located := location ++ [44,46,47]
  let check := located ++ [48,50,51,52,53,54]
  match x with
  | .waiting => []
  | .transport => back m ++ [34,102] ++ dropAll
  | .body => response ++ [73,75,82] ++ dropAll
  | .status => response ++ [73,74,76] ++ dropResponse
  | .missing => location ++ [45,103] ++ dropResponse
  | .privateFields => located ++ [49] ++ dropText
  | .refused => check ++ [56,104] ++ dropText
  | .follow k => check ++ [55,57] ++ switchTo m k ++ [71,72,77,78,6]

def last (m : Method) : Exit → Nat
  | .waiting => callSite m
  | .follow _ => 6
  | _ => 105

theorem ends (m x) : walk graph (callSite m) (ending m x) (last m x) := by
  cases m <;> cases x <;> try decide
  all_goals rename_i k; cases k <;> decide

theorem frame (m n x) : walk graph 6 (start m n ++ ending m x) (last m x) :=
  append (begins ..) (ends ..)

theorem boundaries : walk graph 0 entry 6 ∧ walk graph 6 exhausted 105 := by decide

end HttpExchange.Listing
