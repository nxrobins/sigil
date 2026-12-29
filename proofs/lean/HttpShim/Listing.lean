import HttpShim.Prepare

namespace HttpShim.Listing
open HttpHost
open HttpExchange.Listing (Graph walk append)

/-- Only normal edges. Empty rows exclude unwinding and impossible
    discriminants. The two normal return sentinels are 14 and 102. -/
def runner : Graph := [
  [1],[2,3,12],[5],[4],[7],[6],[13],[8],[14],[],
  [],[],[],[8]]

def graph : Graph := [
  [1],[3,2],[4],[4],[5],[6],[8,9,7],[],[10],[75],
  [11],[12],[13],[14,15,7],[16],[95],[17],[18],[19,20,7],[21],
  [96],[23,22,62,7],[24],[24],[26,25],[83],[27],[28],[29,30,7],[32,31],
  [97],[33],[33],[43,34],[35],[36],[37],[38],[39,40,7],[41],
  [98],[43],[],[44],[45],[46],[47],[48],[49],[50],
  [52,51,7],[53],[62],[54],[55],[56,57,7],[58],[99],[59],[60],
  [61],[100],[63],[64],[65],[66,67,7],[68],[101],[69],[70],
  [75],[83],[73,84],[74,85],[75],[102],[],[],[],[],
  [],[],[72],[72,82],[73],[74],[],[],[],[],
  [],[],[],[],[],[74],[73],[83],[71],[71],
  [49],[83]]

def outer (e : Stop) : List Nat :=
  if e = .exports then [0,1,3,4,7,8,14] else [0,1,2,5,6,13,8,14]

def head (m : Method) : List Nat := [1,if m = .get then 3 else 2,4,5,6]

def granted := [8,10,11,12,13,14,16,17,18,19,21]
def choose (sec : Bool) := [if sec then 22 else 23,24]
def decode := [26,27,28]
def replace := [29,32,33,34,35,36,37,38]
def parse (sec : Bool) :=
  (if sec then replace ++ [39,41] else [29,31,33]) ++ [43,44,45,46,47,48,49]

def push := [50,51,53,54,55,56,58,59,60,61,100,49]
def pushes : Nat → List Nat
  | 0 => []
  | n+1 => push ++ pushes n

/-- 83,72 and 73 test ownership of fields, body and URL. After
    block 63 the fetcher has taken all three. -/
def dropAll := [83,82,72,84,73,85,74,75,102]
def fetch (copyOut : Bool) := [62,63,64,65] ++
  if copyOut then [66,68,69,70,75,102] else [67,101,83,72,73,74,75,102]

def finish (copyOut ok : Bool) :=
  if ok then [50,52] ++ fetch copyOut else [50,51,53,54,55,57,99,71] ++ dropAll

def tail (copyOut : Bool) : Stop → List Nat
  | .exports | .url => [9,75,102]
  | .grant => [8,10,11,12,13,15,95,74,75,102]
  | .body => [8,10,11,12,13,14,16,17,18,20,96,73,85,74,75,102]
  | .bare => granted ++ fetch copyOut
  | .size sec => granted ++ choose sec ++ [25] ++ dropAll
  | .text sec => granted ++ choose sec ++ decode ++ [30,97] ++ dropAll
  | .expand => granted ++ choose true ++ decode ++ replace ++ [40,98,71] ++ dropAll
  | .loop sec n ok =>
    granted ++ choose sec ++ decode ++ parse sec ++ pushes n ++ finish copyOut ok

def inner (m : Method) (e : Stop) (copyOut : Bool) :=
  if e = .exports then [] else 0 :: (head m ++ tail copyOut e)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem caller (e) : ∃ xs, outer e = 0::xs ∧ walk runner 0 xs 14 := by
  by_cases h : e = .exports <;> simp only [outer,h,if_true,if_false] <;>
    exact ⟨_,rfl,by decide⟩

theorem cycle (n) : walk graph 49 (pushes n) 49 ∧ (pushes n).count 61 = n ∧
    63 ∉ pushes n ∧ 68 ∉ pushes n := by
  induction n with
  | zero => exact ⟨rfl,by decide⟩
  | succ n h =>
    exact ⟨append (j:=49) (by decide : walk graph 49 push 49) h.1,
      by simp [pushes,push,h.2.1,h.2.2.1,h.2.2.2]⟩

theorem before (sec) :
    walk graph 6 (granted ++ choose sec ++ decode ++ parse sec) 49 := by
  cases sec <;> decide

theorem after (out ok) : walk graph 49 (finish out ok) 102 := by
  cases out <;> cases ok <;> decide

theorem done (out e) : walk graph 6 (tail out e) 102 := by
  cases e with
  | size sec | text sec => cases out <;> cases sec <;> decide
  | bare => cases out <;> decide
  | loop sec n ok => exact append (append (before sec) (cycle n).1) (after out ok)
  | _ => cases out <;> decide

theorem compiled (m e out) :
    (e = .exports ∧ inner m e out = []) ∨
      ∃ xs, inner m e out = 0 :: xs ∧ walk graph 0 xs 102 := by
  by_cases h : e = .exports
  · exact .inl ⟨h,by simp [inner,h]⟩
  · rw [inner,if_neg h]
    have start : walk graph 0 (head m) 6 := by cases m <;> decide
    exact .inr ⟨_,rfl,append start (done out e)⟩

end HttpShim.Listing
