import KeyValue.Boundary

namespace KeyValue.Example

def packet (xs : Bytes) : Packet :=
  ⟨List.replicate 1024 0,[100,98],[0,255],xs,fun _ => []⟩

def permissions : Policy :=
  ⟨[("other",8),("db",2),("db",9)],[("db",2),("db",7)],id⟩

def base : Store := fun _ => ⟨some [42],some [99]⟩
def slot : Slot := ⟨2,[0,255]⟩
def service : Service := {turns := [.quota 0,.interrupted,.quota 0]}

theorem valid : (packet [255,0,10]).Valid "db" := by
  constructor
  · simp [packet,-List.reduceReplicate]
  · rfl
  · decide +kernel
  · rfl
  · decide
  · intro k
    cases k <;> simp [Packet.input,Packet.extra,packet,-List.reduceReplicate]

theorem available :
    Reliable service ((packet [255,0,10]).input .get) [255,0,10] := by
  constructor
  · rfl
  · simp [service,FileWrite.Progressing]
  · rfl
  · rfl
  · simp [Enough,Space,Packet.input,Packet.extra,packet,service,capacity,word,page,
      -List.reduceReplicate,valueCap,FileWrite.bodyCap]
  · simp [Packet.input,Packet.extra,packet,-List.reduceReplicate]
  · decide
  · rfl

theorem witness {t} (ok : check t = true) :
    ∃ r, series t (packet [255,0,10]) permissions service base = some r ∧
      Expected (packet [255,0,10]) base slot r :=
  holds ok (p:=permissions) (root:=2) valid rfl rfl available base

theorem partial_commit :
    let a := put slot {turns := [.quota 0,.failed]} [255,0,10]
    a.code = -500 ∧ applyCell (base slot) a.events = ⟨some [42],some [255]⟩ := by
  decide +kernel

theorem orphan :
    let a := put slot {renameOK := false,cleanupOK := false} [255,0,10]
    a.code = -500 ∧ applyCell (base slot) a.events = ⟨some [42],some [255,0,10]⟩ := by
  decide +kernel

theorem cleaned :
    let a := put slot {renameOK := false} [255,0,10]
    a.code = -500 ∧ applyCell (base slot) a.events = ⟨some [42],none⟩ := by
  decide +kernel

theorem span :
    capacity 65536 65536 = 65536 ∧ capacity 65536 65537 = 131072 ∧
    ¬ Space ⟨[],65535,true⟩ {budget := 65537} 65537 ∧
    pack 1028 0 = 4415226380288 := by decide +kernel

theorem split_roots :
    let p : Policy := ⟨[("db",3)],[("db",2)],id⟩
    first "db" (p.roots .get) = some 3 ∧
    first "db" (p.roots (.put [])) = some 2 ∧
    first "db" (p.roots .delete) = some 2 := by decide +kernel

end KeyValue.Example
