import Codec.Alphabet

namespace Codec

namespace Block

def encode : Bytes → Bytes
  | [] => []
  | [a] =>
    let q := a.val/4
    [mapBlock q,mapBlock ((a.val-q*4)*16),61,61]
  | [a,b] =>
    let q := a.val/4
    let r := b.val/16
    [mapBlock q,mapBlock ((a.val-q*4)*16+r),mapBlock ((b.val-r*16)*4),61]
  | a::b::c::tail =>
    let q := a.val/4
    let r := b.val/16
    let s := c.val/64
    mapBlock q :: mapBlock ((a.val-q*4)*16+r) :: mapBlock ((b.val-r*16)*4+s) ::
      mapBlock (c.val-s*64) :: encode tail

theorem encode_correct (xs : Bytes) : encode xs = format xs := by
  match xs with
  | [] => rfl
  | [a] =>
    rw [encode,format,one_eq,block_map (by omega),block_map (by omega)]
    simp only [show a.val-a.val/4*4 = a.val%4 by omega]
  | [a,b] =>
    rw [encode,format,two_eq,block_map (by omega),block_map (by omega),block_map (by omega)]
    simp only [show a.val-a.val/4*4 = a.val%4 by omega,
      show b.val-b.val/16*16 = b.val%16 by omega]
  | a::b::c::tail =>
    rw [encode,format,three_eq,encode_correct tail,block_map (by omega),block_map (by omega),
      block_map (by omega),block_map (by omega)]
    simp only [show a.val-a.val/4*4 = a.val%4 by omega,
      show b.val-b.val/16*16 = b.val%16 by omega,show c.val-c.val/64*64 = c.val%64 by omega]
    rfl

end Block

namespace Stream

def send (carry divisor : Nat) : Bytes → Bytes
  | [] => if divisor > 4 then
            if divisor = 16 then [mapStream carry,61,61] else [mapStream carry,61]
          else []
  | x::xs =>
    let high := x.val / divisor
    let residue := x.val - high*divisor
    mapStream (carry+high) ::
      if divisor = 64 then mapStream residue :: send 0 4 xs
      else send (residue * (64/divisor)) (divisor*4) xs

def encode (xs : Bytes) := send 0 4 xs

theorem encode_correct (xs : Bytes) : encode xs = format xs := by
  unfold encode
  match xs with
  | [] => rfl
  | [a] =>
    rw [format,one_eq]
    simp [send,show a.val-a.val/4*4 = a.val%4 by omega]
    exact ⟨stream_map (by omega),stream_map (by omega)⟩
  | [a,b] =>
    rw [format,two_eq]
    simp [send,show a.val-a.val/4*4 = a.val%4 by omega,
      show b.val-b.val/16*16 = b.val%16 by omega]
    exact ⟨stream_map (by omega),stream_map (by omega),stream_map (by omega)⟩
  | a::b::c::tail =>
    have ih : send 0 4 tail = format tail := encode_correct tail
    rw [format,three_eq]
    simp [send,show a.val-a.val/4*4 = a.val%4 by omega,
      show b.val-b.val/16*16 = b.val%16 by omega,show c.val-c.val/64*64 = c.val%64 by omega,ih]
    exact ⟨stream_map (by omega),stream_map (by omega),stream_map (by omega),stream_map (by omega)⟩

end Stream

theorem encoders (xs : Bytes) : Block.encode xs = Stream.encode xs := by
  rw [Block.encode_correct,Stream.encode_correct]

end Codec
