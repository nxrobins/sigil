import WorkerRead.Refine

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A retry in the earlier FIFO may represent either interruption or
    a one-millisecond sleep. Resolve each one independently. -/
def expandReads (sleep : Nat → Bool) : Nat → List Attempt → List Read
  | _,[] => []
  | i,a::xs =>
    ⟨a.elapsed,match a.bytes with
      | [] => if sleep i then .blocked else .interrupted
      | b::bs => .data b bs⟩ :: expandReads sleep (i+1) xs

theorem recover (sleep : Nat → Bool) (i : Nat) (xs : List Attempt) :
    (expandReads sleep i xs).map Read.attempt = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨t,_|⟨x,xs⟩⟩ <;> cases h : sleep i <;>
      simp [expandReads,Read.attempt,h,ih]

def capture (sleep : Nat → Bool) (s : Schedule) (xs : List Attempt) : Record :=
  ⟨expandReads sleep 0 xs,s.eofTime,s.eof⟩

theorem FIFO_prefix {b : Bytes} {actions : List Action} {q : WorkerStream.Queue}
    (reached : play .response {source := b} actions = .ok q) (sleep : Nat → Bool) :
    let rs := expandReads sleep 0 q.parts
    Passing rs ∧ bytesOf rs <+: b ∧
    ∀ ys, ys <+: rs → (scan {} ys).buf <+: b := by
  obtain ⟨⟨_,size,times⟩,eq⟩ := invariant reached (start_sound ..) (xs := b)
    (by simp [content,buffer,collect])
  let rs := expandReads sleep 0 q.parts
  have recovered : rs.map Read.attempt = q.parts := recover ..
  have pass : Passing rs := by
    refine ⟨?_,?_⟩
    · intro r hr
      apply times rfl r.attempt
      rw [← recovered]
      exact List.mem_map_of_mem hr
    · rw [bytesOf,recovered]
      exact size
  have pre : bytesOf rs <+: b := by
    rw [bytesOf,recovered]
    exact ⟨_,eq⟩
  refine ⟨pass,pre,?_⟩
  intro ys before
  obtain ⟨part,sub⟩ := passing_prefix pass before
  rw [progress part]
  exact sub.trans pre

/-- A sender may leave any portion pending, even none. If the final read
    hits the deadline then no data reaches polling, decoding or delivery. -/
theorem held_open {b : Bytes} {s : Schedule} {q : WorkerStream.Queue}
    (reached : play .response {source := b} s.actions = .ok q) (late : wall ≤ s.eofTime)
    (sleep : Nat → Bool) (os : Platform) (f : Flight) :
    let r := capture sleep s q.parts
    channel .response b s = .deadline ∧ r.snapshot.buf <+: b ∧
      r.snapshot.reason = .timeout ∧
      conclude os f (plain r.snapshot) = ⟨.deadline,[],dropped os f.primary,false⟩ := by
  obtain ⟨pass,pre,_⟩ := FIFO_prefix reached sleep
  dsimp only [capture]
  rw [no_close pass late]
  exact ⟨by simp [channel,reached,finishRead,late],pre,rfl,rfl⟩

theorem observed {b : Bytes} {s : Schedule} {parts : List Attempt}
    (raw : channel .response b s = .ok parts) (sleep : Nat → Bool)
    (os : Platform) (f : Flight) :
    let r := capture sleep s parts
    r.snapshot.reason = .eof ∧ r.snapshot.buf = b ∧
      (conclude os f (plain r.snapshot)).outcome = complete b
        (status os f.wait).polls (status os f.wait).finish := by
  have pass := (FIFO_prefix ((channel_iff ..).mp raw).2.2 sleep).1
  obtain ⟨bytes,_,eof,early⟩ := faithful raw
  have h : (capture sleep s parts).snapshot.reason = .eof ∧
      (capture sleep s parts).snapshot.buf = b := by
    rw [has_bytes]
    exact ⟨pass,(early rfl).1,eof,by simp [bytesOf,capture,recover,bytes]⟩
  exact ⟨h.1,h.2,by simp only [plain,h.1,h.2,erased]⟩

theorem never_decode_short {tag : Digest} {a : Reply} {xs : Bytes}
    (short : xs.length ≠ 52 + a.bytes.size) : decode tag xs ≠ some a := by
  intro bad
  apply short
  rw [((decode_iff ..).mp bad).2,reply_length]

theorem never_install_short {tag : Digest} {xs : Bytes} (short : xs.length ≠ 40) :
    ¬ installed tag xs := by
  intro bad
  apply short
  rw [(WorkerReply.install_iff tag xs).mp bad,prefix_size]

end WorkerRead
