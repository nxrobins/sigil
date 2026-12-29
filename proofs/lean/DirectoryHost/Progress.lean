import DirectoryHost.Sound

namespace DirectoryHost
open KeyValue (Input Resource output Enough pack Space grow capacity word)

def exposure (v : View) : Except Int Bytes :=
  if v.value < 0 then .error (-v.value) else
  let ptr := v.value.toNat / word
  let len := v.value.toNat % word
  if len = 0 then .ok [] else
  if len > FileWrite.bodyCap ∨ ptr + len > v.after.memory.length then .error 0
  else .ok ((v.after.memory.drop ptr).take len)

def Ready (i : Input) := i.bump < 2147483648 ∧ i.bump ≤ i.memory.length

def Success (i : Input) (r : Resource) (d : Route) :=
  ∃ q b, d = .allowed q (.opened b) ∧ b.eof = true ∧ Enough i r (render b.names)

variable {pkg : Package} {w : World} {c : Call} {a : Attempt} {r : Resource}
  {d : Route} {v : View} {e : Evidence} {q : Permit} {b : Batch}

theorem pack_ok (ok : verify pkg w c a r e = some (.allowed q (.opened b),v))
    (ready : Ready c.input) (done : b.eof = true)
    (space : Enough c.input r (render b.names)) :
    let data := render b.names
    v.value = pack c.input.bump data.length ∧ v.after.bump = c.input.bump + data.length ∧
    v.after.memory.take c.input.bump = c.input.memory.take c.input.bump ∧
    (v.after.memory.drop c.input.bump).take data.length = data ∧
    v.after.memory.drop (c.input.bump + data.length) =
      (grow c.input (c.input.bump + data.length)).drop (c.input.bump + data.length) ∧
    exposure v = .ok data := by
  obtain ⟨_,_,_,rfl⟩ := verified.mp ok
  let bs := render b.names
  have out := KeyValue.delivered space
  obtain ⟨left,body,right,len⟩ := KeyValue.placement space ready.2
  obtain ⟨pos,_,ptr,n⟩ := KeyValue.unpack ready.1 space.1
  simp only [result,done,if_true]
  refine ⟨by rw [out],by rw [out],left,body,right,?_⟩
  simp only [exposure]
  have val : (output c.input r bs).value = pack c.input.bump bs.length := by rw [out]
  have sz := (KeyValue.rounded c.input.memory.length (c.input.bump + bs.length)).2.1
  have cap : bs.length ≤ FileWrite.bodyCap := space.1
  dsimp only [bs] at val sz cap
  rw [val,if_neg (Int.not_lt.mpr pos),ptr,n,len]
  split
  · rename_i empty
    rw [List.length_eq_zero_iff.mp empty]
  · rw [if_neg (by omega),body]

set_option maxRecDepth 8192 in
theorem required (permit : Authorized w c q) (valid : Valid w q b)
    (ready : Ready c.input) (done : b.eof = true)
    (space : Enough c.input r (render b.names)) :
    let route := Route.allowed q (.opened b)
    ∃ v, verify canonical w c (.opened b) r (expected c r route) = some (route,v) ∧
      invoke template w c.input c.arg.ptr c.arg.len (.opened b) r = some v ∧
      exposure v = .ok (render b.names) := by
  have ok := complete (r:=r) (opened.mpr ⟨permit,rfl,valid⟩)
  exact ⟨_,ok,guest ok,(pack_ok ok ready done space).2.2.2.2.2⟩

def ErrorCode (code : Int) :=
  code = -400 ∨ code = -403 ∨ code = -404 ∨ code = -413 ∨ code = -500

theorem output_codes {i r bs} (negative : ¬ Enough i r bs) :
    (output i r bs).value = -413 ∨ (output i r bs).value = -500 := by
  by_cases over : bs.length > KeyValue.valueCap
  · simp [output,over]
  by_cases space : Space i r (i.bump + bs.length)
  · rw [output]
    dsimp only
    rw [if_neg over,if_neg (not_not_intro space)]
    cases set : r.canBump with
    | false => exact .inr rfl
    | true =>
      cases copy : r.canCopy with
      | false => exact .inr rfl
      | true => exact False.elim (negative ⟨Nat.le_of_not_lt over,space,set,copy⟩)
  · simp [output,over,space]

theorem failures (ok : verify pkg w c a r e = some (d,v)) (bad : ¬ Success c.input r d) :
    ErrorCode v.value ∧ exposure v = .error (-v.value) := by
  suffices codes : ErrorCode v.value by
    have lt : v.value < 0 := by unfold ErrorCode at codes; omega
    exact ⟨codes,by simp [exposure,lt]⟩
  obtain ⟨_,hit,_,rfl⟩ := verified.mp ok
  match d with
  | .text e => rcases bad_text hit with rfl|rfl <;> simp [ErrorCode,result,fail]
  | .allowed q (.opened b) =>
    by_cases done : b.eof = true
    · have no : ¬ Enough c.input r (render b.names) := fun h => bad ⟨q,b,rfl,done,h⟩
      simp only [result,done,if_true]
      exact .inr (.inr (.inr (output_codes no)))
    · simp [result,done,fail,ErrorCode]
  | .exports | .missing _ | .denied .. | .allowed _ .failed => simp [result,fail,ErrorCode]

theorem delivered (ok : verify pkg w c a r e = some (d,v)) (ready : Ready c.input)
    {bs} (visible : exposure v = .ok bs) :
    ∃ q b, d = .allowed q (.opened b) ∧ Authorized w c q ∧ Valid w q b ∧
      b.eof = true ∧ Enough c.input r bs ∧ bs = render b.names ∧
      entries e.events = b.names.map (b.handle,·) := by
  have good : Success c.input r d := by
    apply Classical.byContradiction
    intro no
    have h := (failures ok no).2
    rw [visible] at h
    contradiction
  obtain ⟨q,b,rfl,done,space⟩ := good
  have eq := (pack_ok ok ready done space).2.2.2.2.2
  rw [visible] at eq
  cases eq
  obtain ⟨_,hit,rfl,_⟩ := verified.mp ok
  obtain ⟨auth,_,valid⟩ := opened.mp hit
  exact ⟨_,_,rfl,auth,valid,done,space,rfl,counted ..⟩

theorem failed_copy (ok : verify pkg w c a r e = some (.allowed q (.opened b),v))
    (done : b.eof = true) (size : (render b.names).length ≤ FileWrite.bodyCap)
    (space : Space c.input r (c.input.bump + (render b.names).length))
    (set : r.canBump = true) (err : r.canCopy = false) :
    v.value = -500 ∧ v.after.bump = c.input.bump + (render b.names).length ∧
    v.after.memory = grow c.input v.after.bump ∧ Event.transfer .copy ∈ e.events := by
  obtain ⟨_,_,rfl,rfl⟩ := verified.mp ok
  simp [result,expected,history,pending,effects,publish,done,output,KeyValue.valueCap,
    Nat.not_lt.mpr size,space,set,err]

end DirectoryHost
