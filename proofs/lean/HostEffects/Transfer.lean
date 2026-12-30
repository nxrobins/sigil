import HostEffects.Stream

namespace HostEffects
open FileWrite

/-- A fresh, independently authorized Unix writer. Its path is never
    inferred from the read grant or either stream identity. -/
structure Sink where
  before : Bytes
  path : Bytes
  readRoots : List Path
  writeRoots : List Path
  world : World
  files : Files

def Sink.input (d : Sink) (xs : Bytes) : Input := ⟨d.before,d.path,xs,[]⟩
def Sink.request (d : Sink) (xs : Bytes) :=
  (d.input xs).request d.readRoots d.writeRoots

structure Ready (d : Sink) (o : Object) : Prop where
  base : d.before.length = 1024
  length : d.path.length = 8
  resolved : ∃ name, String.fromUTF8? (ByteArray.mk d.path.toArray) = some name ∧
    d.world.parentAndLeaf name = .found o
  root : ∃ g ∈ d.writeRoots, g <+: o.path
  opened : d.world.openUnix o.path = .createdOrTruncated o

variable {d : Sink} {o : Object} {xs : Bytes} {b : Bundle}

theorem fits (base : d.before.length = 1024) (path : d.path.length = 8) (bound : xs.length ≤ bodyCap) :
    (d.input xs).valid := by
  refine ⟨base,path,?_⟩
  simp only [Input.mem,Sink.input,List.length_append,base,path,List.length_nil]
  unfold bodyCap at bound
  omega

theorem permitted (dst : Ready d o) (bound : xs.length ≤ bodyCap) :
    Authorized (d.request xs) d.world o xs := by
  obtain ⟨name,txt,res⟩ := dst.resolved
  exact ⟨name,input_decoded _ (fits dst.base dst.length bound) bound _ txt,res,dst.root⟩

def Written (b : Bundle) (d : Sink) (o : Object) (xs : Bytes) (ts : List Turn)
    (code : Int) (committed : Bytes) : Prop :=
  let i := d.input xs
  let j := history (d.request xs) d.world ts
  invoke b.write i d.readRoots d.writeRoots d.world ts = some ⟨j,code,i.mem,i.bump⟩ ∧
  replies j = [code] ∧ Authorized (d.request xs) d.world o xs ∧
  observed d.files j = replaceAt d.files o committed ∧
  exits xs.length j = [(code,if code = 0 then xs.length else 0)] ∧
  committed <+: xs

theorem write_all (ok : Valid b) (dst : Ready d o) (bound : xs.length ≤ bodyCap)
    {ts} (good : Progressing ts) : Written b d o xs ts 0 xs := by
  have au := permitted dst bound
  obtain ⟨reply,trace,state⟩ := completes_call au dst.opened good d.files
  have templ : b.write = template := of_decide_eq_true ok.write
  refine ⟨?_,reply,au,state,trace,List.prefix_rfl⟩
  rw [templ]
  exact abi (fits dst.base dst.length bound) reply

theorem write_failed (ok : Valid b) (dst : Ready d o) (bound : xs.length ≤ bodyCap)
    {ts} (failed : (serve o xs ts).status ≠ .ok) :
    ∃ bytes, Written b d o xs ts (-500) bytes ∧ bytes ≠ xs ∧
      bytes = writes (serve o xs ts).events := by
  have au := permitted dst bound
  obtain ⟨reply,trace,sub,ne,state⟩ :=
    no_rollback (admitted au dst.opened) failed d.files
  have templ : b.write = template := of_decide_eq_true ok.write
  refine ⟨_,⟨?_,reply,au,state,trace,sub⟩,ne,rfl⟩
  rw [templ]
  exact abi (fits dst.base dst.length bound) reply

theorem partial_write (ok : Valid b) (dst : Ready d o) (x y : UInt8) (rest : Bytes)
    (bound : (x :: y :: rest).length ≤ bodyCap) :
    Written b d o (x::y::rest) [.quota 0,.failed] (-500) [x] := by
  obtain ⟨_,h,_,rfl⟩ := write_failed ok dst bound (ts:=[.quota 0,.failed]) (by
    simp [serve,prepend,finish])
  exact h

theorem no_authority (ok : Valid b) (xs : Bytes) (layout : (d.input xs).valid)
    (none : d.writeRoots = []) (ts) :
    ∃ j v, let i := d.input xs
      invoke b.write i d.readRoots d.writeRoots d.world ts = some ⟨j,v,i.mem,i.bump⟩ ∧
      ∀ a, a <+: j → observed d.files a = d.files := by
  have templ : b.write = template := of_decide_eq_true ok.write
  rw [templ]
  obtain ⟨v,_,_,run⟩ := exact_return layout d.readRoots d.writeRoots d.world ts
  refine ⟨_,v,run,fun _ sub => ?_⟩
  exact no_write_grant none sub d.files

end HostEffects
