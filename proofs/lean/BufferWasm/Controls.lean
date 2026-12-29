import BufferWasm.Profile
import BufferCore.Fast

namespace BufferWasm
open BufferCore

-- Bound closure depth during native test runs. Preserve all locals,
-- including any index beyond the cache.
def refresh : VM → VM
  | .halt z w => .halt z w
  | .live pc r s w =>
    let cache := Array.ofFn (n := 100) (fun i => r i.val)
    .live pc (fun j => if h : j < 100 then cache[j]'(by simp [cache,h]) else r j) s w

theorem refresh_eq (v : VM) : refresh v = v := by
  cases v <;> simp only [refresh,VM.live.injEq,true_and,and_true]
  funext j
  split <;> simp_all

def fast : Nat → VM → VM
  | 0,v => v
  | _+1,.halt z w => .halt z w
  | n+1,v =>
    let u := step v
    fast n (if n%128 = 0 then refresh u else u)

theorem fast_eq (n : Nat) (v : VM) : fast n v = walk n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | halt => rw [fast,halted]
    | live => simp only [fast,walk,refresh_eq,ite_self,ih]

namespace Controls
open Functional.Wasm (Bytes)

def expect (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def images (r u s : BufferTyped.Capture) (x y z : Bytes) : IO Unit := do
  let data := [(Tool.reverse,r,x),(.upper,u,y),(.sort,s,z)]
  let mut accepted := 0
  for (t,_,_) in data do
    for (a,c,_) in data do
      for (b,_,raw) in data do
        let ok := check t c raw
        expect (ok == (t == a && t == b)) "crossed capture"
        if ok then accepted := accepted + 1
  for (t,c,raw) in data do
    let routed := modelCall t c raw
    expect ((routed expected #[] 0).isSome) "empty input"
    expect ((routed expected (Array.replicate 4096 0) 0).isSome) "maximum input"
    expect ((routed expected (Array.replicate 4097 0) 0).isNone) "excess input"
    for bad in [{expected with outer := [0]}, {expected with field := "tool_main"},
        {expected with field := "memory"}, {expected with selection := []},
        {expected with selection := expected.selection.set 1 0},
        {expected with custom := []}, {expected with hosts := expected.hosts.reverse},
        {expected with hosts := expected.hosts.drop 1}] do
      expect ((routed bad #[] 1).isNone) "accepted wrong invocation"
  IO.println s!"{accepted} of 27 combinations and 6 of 33 invocation controls accepted."

private def negatives : IO Unit := do
  let mut edits := 0
  let mut parsed := 0
  let mut typed := 0
  let mut shapes := 0
  let mut links := 0
  for t in [Tool.reverse,.upper,.sort] do
    let raw := binary (body t)
    expect (checkWasm t raw) "unchanged image"
    for (v,i) in raw.zipIdx do
      for bit in [:8] do
        let bad := raw.set i (v ^^^ UInt8.ofNat (2^bit))
        expect (!checkWasm t bad) "accepted bit flip"
        if let some d := parse bad then
          parsed := parsed+1
          if valid d then typed := typed+1
          expect (!verify t.program.meter (layout t) d) "accepted changed graph"
        edits := edits+1
      for bad in [raw.take i,raw.eraseIdx i,raw.take i ++ [0] ++ raw.drop i] do
        expect (!checkWasm t bad) "accepted length edit"
        shapes := shapes+1
    for bad in [raw++[0],List.replicate 2049 0] do
      expect (!checkWasm t bad) "accepted oversized or trailing bytes"
      shapes := shapes+1
    for (h,i) in (layout t).zipIdx do
      let reject := fun hint => !verify t.program.meter ((layout t).set i hint) (body t)
      expect (reject {h with tail := ⟨.op (.call 7) .stop,[]⟩}) "replaced continuation"
      if h.skip > 0 then
        expect (reject {h with skip := 0}) "zero jump"
        links := links+1
      links := links+1
  IO.println s!"Refused {edits} bit flips ({parsed} parsed, {typed} typed), {shapes} length edits and {links} bad hints."

private def compare (t : Tool) (xs : Array UInt8) (b : Nat) : IO Unit := do
  let some d := parse (binary (body t)) | throw (IO.userError "missing body")
  let s := quick t.program.meter false (t.clock xs) (start xs b)
  let .halt z w := fast (96*t.clock xs) (beginAt d xs b) | throw (IO.userError "live")
  expect (s.world.log == w.log && s.world.heap.top == w.bump && s.world.fuel == w.credit)
    "event or resource mismatch"
  match z,s.phase with
  | .exhausted,.refused => expect (w.credit == 0 && w.log.head? == some .refused) "refusal"
  | .returned v,.done u =>
    expect (v == u && extract w v == some (t.answer xs)) "wrong packed result or page"
  | _,_ => throw (IO.userError "bad halt")

def cases : IO Unit := do
  negatives
  let mut count := 0
  let bytes := (Array.range 256).map UInt8.ofNat
  for t in [Tool.reverse,.upper,.sort] do
    for xs in [#[],#[255],#[96,97,122,123,255,0,128],bytes,bytes.reverse,
        Array.replicate 255 1,Array.replicate 256 255,Array.replicate 257 0,
        Array.replicate 4096 97,(Array.range 4096).map (fun i => UInt8.ofNat (31*i+5))] do
      let price := t.cost xs
      for b in [0,1,price-1,price,2^64-1] do
        compare t xs b
        count := count+1
  IO.println s!"{count} Wasm and metered AIR executions matched including ordered events."

end Controls
end BufferWasm

def main : IO Unit := BufferWasm.Controls.cases
