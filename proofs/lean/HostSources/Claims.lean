import HostSources.Success
import HostSources.Coupling

namespace HostSources

/-- Tie required success to the complete images, the host selection,
    placement, and sufficient resources. Neither the initial memory
    contents nor the time or random result is fixed. -/
def DrawSuccess (b : Bundle) (g : Grants) (i : KeyValue.Input)
    (n : Int32) (u v : Service) (xs ys zs : Bytes) :=
  ∃ a one two,
    call b .draw g i 1024 n none u v = some (.random (answer [] a)) ∧
    call b .next g i 1024 n none u v = some (.random (answer [one] two)) ∧
    Delivered i xs a ∧ Delivered i ys one ∧ Delivered one.after zs two

def Required (b : Bundle) :=
  ∀ g i n, valid g = true → Allowed n → Installed i n.toInt.toNat →
    (∀ x, choose g.random = .fixed x →
      DrawSuccess b g i n {} {} (seeded x n.toInt.toNat)
        (seeded x 1) (seeded (step x) n.toInt.toNat)) ∧
    (∀ xs ys : Bytes, choose g.random = .live → xs.length = 1 → ys.length = n.toInt.toNat →
      DrawSuccess b g i n {entropy := .data xs} {entropy := .data ys} ys xs ys) ∧
    (∀ w, ∃ y, call b .clock g i 1024 n w {} {} = some (.time y) ∧
      y.reading = clock g w ∧ clockBytes i y = little (clock g w).raw.toUInt64)

theorem sufficient {b} (h : check b = true) : Required b := by
  intro g i n ok a pos
  refine ⟨fun _ eq => ordinary_seeded h ok eq a pos,fun _ _ eq start len =>
      ordinary_live h ok eq a pos start len,fun w => ?_⟩
  have sz : n.toInt.toNat ≤ cap := by unfold Allowed at a; omega
  have z : Int32.ofNat n.toInt.toNat = n := by
    apply Int32.toInt_inj.mp
    rw [Int32.toInt_ofNat_of_lt (by unfold cap at sz; omega)]
    have := a.1
    omega
  have claim := ordinary_clock h ok pos sz w
  rw [z] at claim; exact claim

def settings : Grants := {time := [none,some (-403)],random := [none,some 1,some 2]}
def window : KeyValue.Input := ⟨List.replicate 65536 0,1041,true⟩

theorem nonempty {b} (h : check b = true) :
    DrawSuccess b settings window 17 {} {} (seeded 1 17) (seeded 1 1)
      (seeded (step 1) 17) := by
  have xs : Installed window (17 : Int32).toInt.toNat := by
    simp only [Installed,window,List.length_replicate]
    decide +kernel
  exact (sufficient h settings window 17 (by decide) (by unfold Allowed; decide) xs).1 1 rfl

end HostSources
