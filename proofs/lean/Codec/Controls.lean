import Codec.Evidence

namespace Codec.Air

def refresh (s : State) : State :=
  let cache := Array.ofFn (n := 146) (fun i => s.regs i.val)
  {s with regs := fun i => if h : i < 146 then cache[i]'(by simp [cache,h]) else s.regs i}

theorem refresh_eq (s : State) : refresh s = s := by
  cases s
  simp only [refresh,State.mk.injEq,true_and,and_true]
  funext i
  split <;> simp_all

-- Bound the closure chain when exercising large inputs as native tests.
def fast (call : Target) (m : Bool) (p : Fn) : Nat → State → State
  | 0,s => s
  | n+1,s =>
    match s.phase with
    | .live _ =>
      let u := step call m p s
      fast call m p n (if n%12 = 0 then refresh u else u)
    | _ => s

theorem fast_eq (call m p n s) : fast call m p n s = run call m p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨phase,r,w⟩
    cases phase with
    | live => simp only [fast,run,refresh_eq,ite_self,ih]
    | _ =>
      simp only [fast,run,step]
      rw [←ih]
      cases n <;> rfl

namespace Controls

def expect (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

def tools := [Tool.encode,.streamEncode,.decode,.streamDecode]

def images (a b c d : Capture) : IO Unit := do
  let pairs := tools.zip [a,b,c,d]
  let mut count := 0
  let mut matched := 0
  for t in tools do
    for (x,p) in pairs do
      for (y,q) in pairs do
        for (z,r) in pairs do
          let ok := matchesCode t ⟨p.a0,q.a1,r.a2⟩
          expect (ok == (t == x && x == y && y == z)) "stage mismatch"
          count := count+1
          if ok then matched := matched+1
  IO.println s!"{matched} of {count} tool and AIR combinations accepted."

def changed : IO Unit := do
  let mut refused := 0
  for t in tools do
    let f := helper t
    let g := entry t
    let stages := [stage f g,stage f g,stage f.meter g.meter]
    for (s,i) in stages.zipIdx do
      let reject := fun updated => do
        let data := stages.set i updated
        let [a,b,c] := data | throw (IO.userError "stages")
        expect (!matchesCode t ⟨a,b,c⟩) "edited AIR"
      for (w,j) in s.calleeWords.zipIdx do
        reject {s with calleeWords := s.calleeWords.set j (w ^^^ 1)}
        refused := refused+1
      for (w,j) in s.mainWords.zipIdx do
        reject {s with mainWords := s.mainWords.set j (w ^^^ 1)}
        refused := refused+1
    expect (!implements t {f with blocks := [⟨[],.ret 0⟩]}) "incorrect helper"
    let unbound := {g with blocks := [⟨[.call 2 1 0],.ret 0⟩]}
    expect (!unbound.wf 2) "callee index"
    expect (!(g.meter.wf 2)) "already metered"
    expect ((real t (domain t)).isNone) "argument bound"
  IO.println s!"Refused {refused} single-word AIR edits and 16 helper or type controls."

def bytes (s : String) : Bytes := s.toUTF8.data.toList.map fun x => Fin.ofNat 256 x.toNat

def check (t : Tool) (xs : Bytes) : IO Nat := do
  let p := entry t
  let ticks := 48*(xs.length+1)
  let big := 100000
  let start := begin xs.toArray big
  let high := fast (real t) false p.meter ticks start
  expect (readResult high == some (t.compute xs)) "algorithm disagreement"
  expect (high.world.output.map Array.size == some (t.space xs.length)) "allocation"
  let fee := spent high.world.log
  expect (fee+high.world.credit == big) "accounting"
  let mut count := 0
  for b in [0,1,fee-1,fee,big] do
    let a := fast (spec t) true p ticks (begin xs.toArray b)
    let m := fast (real t) false p.meter ticks (begin xs.toArray b)
    expect (a.phase == m.phase && a.world == m.world) "A0/A2 mismatch"
    if b < fee then
      expect (m.phase == .exhausted && m.world.credit == 0 &&
        m.world.log == .refused :: strip (fee-b) high.world.log) "late refusal"
    else
      expect (readResult m == some (t.compute xs) && m.world.credit == b-fee &&
        m.world.log == high.world.log) "wrong success"
    count := count+1
  return count

def tests : IO Unit := do
  changed
  let mut count := 0
  let mut bad := 0
  for (x,y) in [("",""),("f","Zg=="),("fo","Zm8="),("foo","Zm9v"),
      ("foob","Zm9vYg=="),("fooba","Zm9vYmE="),("foobar","Zm9vYmFy")] do
    expect (format (bytes x) == bytes y) "RFC vector"
  let small := [[],[0],[255],[0,0],[255,255],[255,0,128],List.finRange 256]
  let samples := small ++ [List.replicate 4094 31,List.replicate 4095 0,
    List.replicate 4096 255,(List.range 4096).map (fun i => Fin.ofNat 256 (i*37))]
  for t in [Tool.encode,.streamEncode] do
    for x in samples do count := count + (← check t x)
  for t in [Tool.decode,.streamDecode] do
    for x in samples do count := count + (← check t (format x))
    count := count + (← check t (List.replicate 5464 65))
    for x in (["=","A","AA","AAA","====","=AAA","A=AA","AA=A","AAA===",
        "Zh==","Zm9=","Zm9vZg==AAAA","Z g=","Zm9-","Zm9_","AAAA\n"].map bytes) ++
        [[65,65,128,61],[65,65,255,61],List.replicate 5463 65,
         List.replicate 5460 65 ++ bytes "AA=A"] do
      expect (t.compute x == [1]) "malformed input accepted"
      count := count + (← check t x)
      bad := bad+1
  IO.println s!"{count} paired runs agreed including {bad} malformed cases across five budgets each."

end Controls
end Codec.Air

def main : IO Unit := Codec.Air.Controls.tests
