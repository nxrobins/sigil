import HostSources.Contract

namespace HostSources
open KeyValue (Input Space Resource capacity)

def Installed (i : Input) (n : Nat) :=
  i.exports = true ∧ i.bump = 1024+n ∧ i.bump ≤ i.memory.length ∧
    i.memory.length ≤ 16777216

theorem ordinary_space {i : Input} {n : Nat}
    (stop : i.bump + n ≤ 132097) : Space i {} (i.bump+n) := by
  constructor
  · unfold KeyValue.word; omega
  by_cases inBounds : i.bump + n ≤ i.memory.length
  · exact .inl inBounds
  · have rounded := (KeyValue.rounded i.memory.length (i.bump+n)).2.2.2 (by omega)
    refine .inr ⟨?_,rfl⟩
    change capacity i.memory.length (i.bump+n) ≤ 16777216
    unfold KeyValue.page at rounded
    omega

theorem ordinary_room {i : Input} {n m} (pos : Installed i n) (small : n ≤ cap)
    (size : m ≤ cap) : EnoughFor i {} m := by
  unfold cap at small size
  obtain ⟨yes,eq,safe,_⟩ := pos
  exact ⟨yes,safe,by omega,ordinary_space (by omega),rfl,rfl⟩

theorem after_one {i : Input} {n xs y} (pos : Installed i n)
    (small : n ≤ cap) (one : xs.length = 1) (ok : Delivered i xs y)
    (exports : y.after.exports = true) : EnoughFor y.after {} n := by
  obtain ⟨_,_,_,_,inc,_,_,size,_⟩ := ok
  have atEnd := (KeyValue.rounded i.memory.length (i.bump + 1)).2.1
  rw [one] at inc
  have bind := pos.2.1
  unfold cap at small
  refine ⟨exports,?_,by omega,ordinary_space (by omega),rfl,rfl⟩
  rw [size,inc]; exact atEnd

theorem exports_kept (g i s a) :
    (draw g i s a).after.exports = i.exports := by
  have keep : ∀ g r xs, (deliver g i r xs).after.exports = i.exports := by
    intro g r xs
    rw [deliver]
    split
    · simp only [KeyValue.output]; split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    · rfl
  rw [draw]
  split
  · rfl
  split
  · rfl
  simp only [record,fetch]
  split
  · rfl
  · exact keep ..
  · split
    · rfl
    · split
      · exact keep ..
      · rfl

theorem ordinary_seeded {b g i x n}
    (images : check b = true) (grants : valid g = true)
    (picked : choose g.random = .fixed x)
    (arg : Allowed n) (pos : Installed i n.toInt.toNat) :
    let request := fun t => call b t g i 1024 n none {} {}
    ∃ a one two,
      request .draw = some (.random (answer [] a)) ∧
      request .next = some (.random (answer [one] two)) ∧
      Delivered i (seeded x n.toInt.toNat) a ∧ Delivered i (seeded x 1) one ∧
      Delivered one.after (seeded (step x) n.toInt.toNat) two := by
  have size : n.toInt.toNat ≤ cap := by unfold Allowed at arg; omega
  have firstOK : Allowed 1 := by unfold Allowed; decide +kernel
  let one := draw (.fixed x) i {} 1
  have deliveredOne : Delivered i (seeded x 1) one :=
    draw_fixed firstOK (ordinary_room pos size (by decide)) _
  have yes : one.after.exports = true := (exports_kept ..).trans pos.1
  have enough := after_one pos size (exact_length x 1) deliveredOne yes
  dsimp only
  rw [exact_draw images grants,exact_next images grants,picked,first_advanced]
  exact ⟨_,_,_,rfl,rfl,draw_fixed arg (ordinary_room pos size size) x,
    deliveredOne,draw_fixed arg enough _⟩

theorem ordinary_clock {b g i m}
    (images : check b = true) (grants : valid g = true)
    (pos : Installed i m) (size : m ≤ cap) (w) :
    ∃ y, call b .clock g i 1024 (Int32.ofNat m) w {} {} = some (.time y) ∧
      y.reading = clock g w ∧ clockBytes i y = little (clock g w).raw.toUInt64 := by
  have ok := ordinary_room pos size (show 8 ≤ cap by decide)
  have ready : Ready i := ⟨ok.1,ok.2.1,ok.2.2.1⟩
  have room : Room i {} := ⟨ok.2.2.2.1,rfl⟩
  have data := stamp_success ready room (clock g w)
  exact ⟨_,exact_clock images grants ready ..,data.1,data.2.2.2.1⟩

theorem ordinary_live {b g i n xs ys}
    (images : check b = true) (grants : valid g = true)
    (picked : choose g.random = .live)
    (arg : Allowed n) (pos : Installed i n.toInt.toNat)
    (start : xs.length = 1) (len : ys.length = n.toInt.toNat) :
    let u : Service := {entropy := .data xs}
    let v : Service := {entropy := .data ys}
    let request := fun t => call b t g i 1024 n none u v
    ∃ a one two,
      request .draw = some (.random (answer [] a)) ∧
      request .next = some (.random (answer [one] two)) ∧
      Delivered i ys a ∧ Delivered i xs one ∧ Delivered one.after ys two := by
  have size : n.toInt.toNat ≤ cap := by unfold Allowed at arg; omega
  have firstOK : Allowed 1 := by unfold Allowed; decide +kernel
  let one := draw .live i {entropy := .data xs} 1
  have deliveredOne : Delivered i xs one :=
    draw_live firstOK (ordinary_room pos size (by decide)) rfl start
  have yes : one.after.exports = true := (exports_kept ..).trans pos.1
  have enough := after_one pos size start deliveredOne yes
  dsimp only
  rw [exact_draw images grants,exact_next images grants,picked,progressed]
  exact ⟨_,_,_,rfl,rfl,draw_live arg (ordinary_room pos size size) rfl len,
    deliveredOne,draw_live arg enough rfl len⟩

end HostSources
