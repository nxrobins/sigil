import CodecLoops.StreamGroup
import CodecLoops.BlockEnd

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ready (t : Kind) (r : Regs) (xs : Array Byte) (i j cap : Nat) : Prop :=
  match t with
  | .block => Triples.Keys r xs i j cap
  | .stream => Streaming.Keys r xs i j 0 4

theorem consume {xs : Array Byte} {ys r i cap b log t} {x y z : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+4 ≤ cap) (hi : i+3 ≤ xs.size) (bound : i%3 = 0)
    (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y) (h2 : xs[i+2]? = some z)
    (k : ready t r xs i ys.length cap) :
    ∃ r', advance t.tool t.stride
        (active t.head r xs ys cap (b + if t = .block then 5 else 7) log) =
      active t.head r' xs (ys ++ three x y z) cap b (triple t xs i ys.length x y z log) ∧
      ready t r' xs (i+3) (ys.length+4) cap := by
  cases t <;> simp [Kind.stride,Kind.head,Kind.tool,ready] at k ⊢
  case block => exact Triples.group (ys := ys) (b := b) (log := log) hx page room hi bound h0 h1 h2 k
  case stream => exact Streaming.group (ys := ys) (b := b) (log := log) hx page room hi h0 h1 h2 k

-- Both loops meet at boundaries between complete groups. A stream
-- boundary is twelve basic blocks, compared with two for the triple loop.
-- The register facts, written prefix, unread suffix, capacity and clock
-- are all re-established before recursing on the strictly shorter list.
theorem encode_loop (t : Kind) (xs : Array Byte) (cap b : Nat)
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (tail ys : Bytes) (i : Nat) (log : History) (r : Regs)
    (suffix : xs.toList.drop i = tail)
    (pos : i+tail.length = xs.size) (bound : i%3 = 0)
    (room : ys.length + (format tail).length = cap)
    (keys : ready t r xs i ys.length cap) :
    pending t.tool xs (ys ++ format tail) cap b (events t xs i ys.length log tail)
      (advance t.tool (ticks t tail.length)
        (active t.head r xs ys cap (b + cost t tail.length) log)) := by
  match tail with
  | [] =>
    simp only [format,List.length_nil,Nat.add_zero,List.append_nil] at pos room ⊢
    subst i
    cases t <;> simp [Kind.head,Kind.tool,ready,events,ticks,clock,Kind.start,cost] at keys ⊢
    case block =>
      exact Triples.stop (b := b) (ys := ys) (log := log)
        page bound keys
    case stream =>
      exact Streaming.stop (b := b) (ys := ys) (log := log)
        page room.symm keys
  | [a] =>
    change i+1 = xs.size at pos
    change ys.length+4 = cap at room
    cases t <;> simp [Kind.head,Kind.tool,ready,events,ticks,clock,Kind.start,cost,format] at keys ⊢
    case block =>
      exact Triples.single (b := b) (ys := ys) (log := log)
        page (Nat.le_of_eq room) pos bound (get suffix) keys
    case stream =>
      exact Streaming.single (b := b) (ys := ys) (log := log)
        hx page room pos (get suffix) keys
  | [a,d] =>
    change i+2 = xs.size at pos
    change ys.length+4 = cap at room
    cases t <;> simp [Kind.head,Kind.tool,ready,events,ticks,clock,Kind.start,cost,format] at keys ⊢
    case block =>
      exact Triples.double (b := b) (ys := ys) (log := log)
        page (Nat.le_of_eq room) pos bound (get suffix) (get (next suffix)) keys
    case stream =>
      exact Streaming.double (b := b) (ys := ys) (log := log)
        hx page room pos (get suffix) (get (next suffix)) keys
  | a::d::c::rest =>
    have cnt : (three a d c).length = 4 := rfl
    simp only [List.length_cons] at pos ⊢
    rw [format,List.length_append,cnt] at room
    have more := next (next (next suffix))
    obtain ⟨r',e,k⟩ := consume (b := b + cost t rest.length) (log := log) (ys := ys)
      hx page (by omega) (by omega) bound (get suffix) (get (next suffix))
      (get (next (next suffix))) keys
    have eq : (ys ++ three a d c).length = ys.length + 4 := by rw [List.length_append,cnt]
    have ih := encode_loop t xs cap b hx page rest (ys ++ three a d c) (i+3)
      (triple t xs i ys.length a d c log) r' more (by omega) (by omega) (by omega) (eq.symm ▸ k)
    rw [eq,List.append_assoc] at ih
    obtain ⟨time,fuel⟩ := width_step t rest.length
    rw [format,events,time,fuel,← Nat.add_assoc b,combine,e]
    exact ih

end Codec.Loops
