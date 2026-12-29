import FileWrite.Image

namespace FileWrite

/-- The caller has installed this input contiguously at 1024. Bytes
    outside the input are unconstrained. The bump is the post-input
    pointer. It does not move during this call. -/
structure Input where
  before : Bytes
  path : Bytes
  payload : Bytes
  after : Bytes

def Input.mem (i : Input) := i.before ++ (i.path ++ (i.payload ++ i.after))
def Input.bump (i : Input) := 1024 + i.path.length + i.payload.length

def Input.valid (i : Input) :=
  i.before.length = 1024 ∧ i.path.length = 8 ∧ i.mem.length ≤ 16777216

def Input.guest (i : Input) : Guest :=
  ⟨some i.mem,true,⟨1024,8⟩,⟨1032,Int32.ofNat i.payload.length⟩⟩

def Input.request (i : Input) (reads roots : List Path) : Request :=
  ⟨i.guest,reads,roots⟩

theorem frame_args (i : Input) (h : i.valid) :
    ∃ g, arguments 1024 (Int32.ofNat (i.path.length + i.payload.length)) =
      some (i.guest.path,i.guest.body,g) ∧ ∀ v, returned g v = some v := by
  obtain ⟨g,eq,ret⟩ := stack 1024 (Int32.ofNat (i.path.length+i.payload.length))
  rw [h.2.1,Nat.add_comm 8,Int32.ofNat_add] at eq
  rw [show Int32.ofNat 8 = 8 from rfl,Int32.add_sub_cancel] at eq
  rw [h.2.1,Nat.add_comm 8,Int32.ofNat_add]
  exact ⟨g,eq,ret⟩

theorem input_copy (m : Bytes) (a n cap : Nat)
    (fits32 : a < 2^31) (count : n < 2^31) (size : a + n ≤ m.length) (limit : n ≤ cap) :
    copy m cap ⟨Int32.ofNat a, Int32.ofNat n⟩ = .ok ((m.drop a).take n) := by
  have w : window m.length cap ⟨Int32.ofNat a,Int32.ofNat n⟩ = .ok (a,n) := by
    rw [fits]
    simp [Int32.toInt_ofNat_of_lt fits32,Int32.toInt_ofNat_of_lt count,size,limit]
  rw [copy,w]

theorem slices (i : Input) (h : i.valid) (n : i.payload.length ≤ bodyCap) :
    copy i.mem pathCap i.guest.path = .ok i.path ∧
    copy i.mem bodyCap i.guest.body = .ok i.payload := by
  obtain ⟨base,len,mem⟩ := h
  have size : 1032 + i.payload.length ≤ i.mem.length := by
    simp [Input.mem,base,len]
    omega
  have p := input_copy i.mem 1024 8 pathCap (by decide) (by decide) (by omega) (by decide)
  have b := input_copy i.mem 1032 i.payload.length bodyCap (by decide) (by
    unfold bodyCap at n; omega) size n
  have q : i.mem.drop 1024 = i.path ++ (i.payload ++ i.after) := List.drop_left' base
  have z : i.mem.drop 1032 = i.payload ++ i.after := by
    rw [show 1032 = 1024 + 8 from rfl,← List.drop_drop,q]
    exact List.drop_left' len
  rw [q,← len,List.take_left,len] at p
  rw [z,List.take_left] at b
  exact ⟨p,b⟩

theorem input_decoded (i : Input) (h : i.valid) (n : i.payload.length ≤ bodyCap)
    (s : String) (path : String.fromUTF8? (ByteArray.mk i.path.toArray) = some s) :
    decode i.guest = .ok (s,i.payload) := by
  obtain ⟨p,b⟩ := slices i h n
  exact decoded.mpr ⟨i.mem,i.path,rfl,rfl,p,path,b⟩

end FileWrite
