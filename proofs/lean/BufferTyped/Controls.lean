import BufferTyped.Profile
import BufferCore.Fast

namespace BufferTyped

-- Materialize the named locals periodically in long native test runs.
-- Retain all other entries, even on a hypothetical larger input grammar.
def refresh (s : Machine) : Machine :=
  let cache := Array.ofFn (n := 17) (fun i => s.locals i.val)
  {s with locals := fun i => if h : i < 17 then cache[i]'(by simp [cache,h]) else s.locals i}

theorem refresh_eq (s : Machine) : refresh s = s := by
  unfold refresh
  cases s
  simp only [Machine.mk.injEq,true_and,and_true]
  funext i
  split <;> simp_all

def cached : Nat → Machine → Machine
  | 0,s => s
  | k+1,s =>
    let u := tick s
    cached k (if k%16 = 0 then refresh u else u)

theorem cached_eq (k : Nat) (s : Machine) : cached k s = walk k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [cached,walk,refresh_eq,ite_self,ih]

namespace Controls
open BufferCore

private def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def images (r u s : Capture) : IO Unit := do
  let pairs := [(Tool.reverse,r),(.upper,u),(.sort,s)]
  let mut count := 0
  let mut good := 0
  let mut changes := 0
  for (t,c) in pairs do
    for (i,x) in pairs do
      for (j,y) in pairs do
        for (k,a) in pairs do
          for (l,b) in pairs do
            for (m,d) in pairs do
              let seen := matchesCapture t ⟨x.typed,y.desugared,⟨a.air.a0,b.air.a1,d.air.a2⟩⟩
              check (seen == (t == i && i == j && j == k && k == l && l == m)) "crossed record"
              count := count + 1
              if seen then good := good + 1
    let variants : List (List Nat → Capture) :=
      [fun v => {c with typed := v},fun v => {c with desugared := v},
       fun v => {c with typed := v,desugared := v}]
    for build in variants do
      let raw := c.typed
      for i in [:raw.length] do
        for bad in [raw.set i (raw[i]! ^^^ 1),raw.set i (raw[i]! ^^^ 2^63),
            raw.eraseIdx i,raw.take i ++ [0] ++ raw.drop i] do
          check (!matchesCapture t (build bad)) "accepted altered syntax"
          changes := changes+1
      check (!matchesCapture t (build (raw++[0]))) "accepted trailing syntax"
  IO.println s!"{good} of {count} combinations accepted. {changes} typed edits and 9 suffixes refused."

private def perturb : Op → Op
  | .lit x v => .lit x (v+1)
  | .bin o x y z => .bin (if o == .add then .sub else .add) x y z
  | .copy x y => .copy y x
  | .alloc x y => .load x y
  | .load x y => .alloc x y
  | .store x y => .store y x
  | .pay => .pay

-- Exercise the operational validator independently of image equality.
private def layers : IO Unit := do
  let mut count := 0
  for t in [Tool.reverse,.upper,.sort] do
    let p := t.program
    for (b,i) in p.blocks.zipIdx do
      let accepted := fun block => validates (source t)
        {p with blocks := p.blocks.set i block} (layout t)
      check (!accepted {b with exit := .jump 999}) "bad target"
      check (!accepted {b with ops := b.ops ++ [.pay]}) "added payment"
      count := count+2
      for (op,j) in b.ops.zipIdx do
        check (!accepted {b with ops := b.ops.eraseIdx j}) "removed operation"
        check (!accepted {b with ops := b.ops.set j (perturb op)}) "changed operation"
        count := count+2
  let wrong := Body.ret [.write .set 0 (.lit 7)] (.var 0)
  check (!wellScoped wrong && !wellScoped (.ret [] (.var 2))) "invalid local"
  let stale := Body.branch [] (.bin .lt (.var 1) (.lit 9))
    (.stop [.load 1 (.lit 1024)]) (.stop []) result
  check (!safe [] stale) "invalidated branch fact"
  IO.println s!"{count} lowering changes and 3 scope or refinement errors refused."

private def answer (t : Tool) (xs : Array UInt8) : Array UInt8 :=
  match t with
  | .reverse => xs.toList.reverse.toArray
  | .upper => xs.map fun v => if 97 ≤ v && v ≤ 122 then v - 32 else v
  | .sort => (xs.toList.mergeSort (· ≤ ·)).toArray

private def compare (t : Tool) (xs : Array UInt8) (b price : Nat) : IO Unit := do
  let k := t.clock xs
  let u := cached k (initial (source t) xs b)
  let s := quick t.program.meter false k (start xs b)
  check ((view u).1 == (observe s).1 && u.world.log == s.world.log) "event or phase mismatch"
  check (u.world.heap.top == s.world.heap.top && u.world.fuel == s.world.fuel &&
    u.world.fuel == b-price) "resource mismatch"
  if b < price then
    check (u.status == .denied && u.world.log.head? == some .refused) "missing refusal"
  else
    let ptr := (if t == .sort then 2048 else 1024) + xs.size
    let v := word (ptr * 4294967296 + xs.size)
    check (u.status == .done v && u.world.heap.top == ptr+xs.size) "bad result"
    check (output u.world.heap v == some (answer t xs)) "bad output"

def cases : IO Unit := do
  layers
  let mut n := 0
  let bytes := (Array.range 256).map UInt8.ofNat
  for t in [Tool.reverse,.upper,.sort] do
    for xs in [#[],#[255],#[96,97,122,123,255,0,128],bytes,bytes.reverse,
        Array.replicate 255 1,Array.replicate 256 255,Array.replicate 257 0,
        Array.replicate 4096 97,(Array.range 4096).map (fun i => UInt8.ofNat (31*i+5))] do
      let price := if t == .sort then 1539+2*xs.size else xs.size+1
      for b in [0,1,price-1,price,2^64-1] do
        compare t xs b price
        n := n+1
  IO.println s!"{n} typed and metered AIR runs matched including every event."

end Controls
end BufferTyped

def main : IO Unit := BufferTyped.Controls.cases
