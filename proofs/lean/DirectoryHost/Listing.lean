import DirectoryHost.Service

namespace DirectoryHost.Listing
open HttpExchange.Listing (Graph walk append)

def runner : Graph := HttpShim.Listing.runner

/-- Normal return is represented by 82. Unwind blocks and the impossible
    discriminant are empty. The other read_path branch remains in the graph. -/
def graph : Graph := [
  [1],[2],[4,5,3],[],[6],[64],[7],[8],[9,10,3],[11],
  [79],[12],[13],[15,14],[22,21],[17,16],[18],[18],[19],[20],
  [74],[23],[51],[24],[25],[26],[27,28,3],[29],[80],[30],
  [31],[33,32,3],[34],[45],[35],[36,37,3],[39],[38],[72],[40],
  [41],[42],[43],[44],[30],[46],[47],[48],[49],[50],
  [56],[52],[53],[54,55,3],[56],[81],[57],[59,58],[74],[60],
  [61],[62],[65],[64],[65],[82],[],[],[],[],
  [],[],[74],[63],[63,73],[],[],[],[],[63],
  [72],[74]]

def outer (d : Route) := if d = .exports then [0,1,3,4,7,8,14] else [0,1,2,5,6,13,8,14]

def common := [1,2,4,6,7,8,9,11,12,13]
def start := common ++ [14,21,23,24,25,26]
def one := [31,32,34,35,36,39,40,41,42,43,44,30]
def entries : Nat → List Nat
  | 0 => []
  | n+1 => one ++ entries n

def suffixPath (done large : Bool) :=
  if done then
    [31,33,45,46,47,48,49,50,56,57] ++
      (if large then [58,74,63,64,65,82] else [59,60,61,62,65,82])
  else [31,32,34,35,37,38,72,74,63,64,65,82]

def large (b : Batch) := decide ((render b.names).length > FileWrite.bodyCap)

def inner : Route → List Nat
  | .exports => []
  | .text _ => [0,1,2,5,64,65,82]
  | .missing _ => [0,1,2,4,6,7,8,10,79,63,64,65,82]
  | .denied .. => 0 :: (common ++ [15,16,18,19,20,74,73,63,64,65,82])
  | .allowed _ .failed => 0 :: (start ++ [28,80,72,74,63,64,65,82])
  | .allowed _ (.opened b) =>
    0 :: ((start ++ [27,29,30]) ++ entries b.names.length ++ suffixPath b.eof (large b))

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem cycle (n) : walk graph 30 (entries n) 30 ∧ (entries n).count 42 = n ∧
    46 ∉ entries n ∧ 60 ∉ entries n ∧ 22 ∉ entries n := by
  induction n with
  | zero => exact ⟨rfl,by decide⟩
  | succ n h =>
    exact ⟨append (j:=30) (by decide : walk graph 30 one 30) h.1,
      by simp [entries,one,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]⟩

theorem end_path (e l) : walk graph 30 (suffixPath e l) 82 := by
  cases e <;> cases l <;> decide

theorem caller (d) : ∃ xs, outer d = 0::xs ∧ walk runner 0 xs 14 := by
  by_cases h : d = .exports <;> simp only [outer,h,if_true,if_false] <;>
    exact ⟨_,rfl,by decide⟩

theorem compiled (d) :
    inner d = [] ∧ d = .exports ∨ ∃ xs, inner d = 0::xs ∧ walk graph 0 xs 82 := by
  match d with
  | .exports => exact .inl ⟨rfl,rfl⟩
  | .allowed _ (.opened b) =>
    exact .inr ⟨_,rfl,append (append (by decide : walk graph 0 (start ++ [27,29,30]) 30)
      (cycle _).1) (end_path ..)⟩
  | .text _ | .missing _ | .denied .. | .allowed _ .failed => exact .inr ⟨_,rfl,by decide⟩

theorem reads (d) : (inner d).count 42 = (observations d).length ∧ 22 ∉ inner d ∧
    (60 ∈ inner d ↔ ∃ q b, d = .allowed q (.opened b) ∧ b.eof = true ∧
      (render b.names).length ≤ FileWrite.bodyCap) := by
  match d with
  | .allowed q (.opened b) =>
    have h := cycle b.names.length
    simp only [inner,observations,List.length_map,List.count_cons,List.count_append,
      List.mem_cons,List.mem_append,h.2.1,h.2.2.2.1,h.2.2.2.2,suffixPath]
    cases done : b.eof <;> by_cases big : (render b.names).length ≤ FileWrite.bodyCap <;>
      simp [start,common,large,big,done,show (render b.names).length > FileWrite.bodyCap ↔
        ¬ (render b.names).length ≤ FileWrite.bodyCap by omega]
    exact ⟨_,_,⟨rfl,rfl⟩,done,big⟩
  | .exports | .text _ | .missing _ | .denied .. | .allowed _ .failed =>
    simp [inner,observations,common,start]

end DirectoryHost.Listing
