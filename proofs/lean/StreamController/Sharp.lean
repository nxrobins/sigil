import StreamController.Total
namespace StreamController.Sharp
open StreamLine StreamBudget

def reads (rest : Bytes) :=
  2*(through rest).length + if 10 ∈ rest then 2 else 3

def charge (source : Bytes) :=
  2*(through source).length + 1 - if 10 ∈ source then 2 else 0

def slots (rest : Bytes) : Task → Nat
  | .start => reads rest + 1
  | .read => reads rest
  | .write buf found => (if found then 2 else reads rest) + buf.length
  | .closeIn => 2
  | .closeOut => 1

variable {p : Policy} {v : View} {t u : Task} {q : Choice} {rest : Bytes}

theorem decreases (a : Granted p) (g : Good p v t)
    (next : advance t (delivered p q rest t) = some u) :
    let n := slots (remaining rest t (delivered p q rest t)) u
    n < slots rest t ∧ (q.extra = 0 → n + 1 = slots rest t) := by
  dsimp only
  cases t with
  | start => cases next; simp [slots,remaining]
  | closeIn => cases next; simp [slots]
  | closeOut => contradiction
  | write buf f =>
    have := List.length_pos_iff.mpr g.nonempty
    simp only [advance,delivered,List.isEmpty_iff] at next
    split at next
    next endBuf =>
      have len := List.length_eq_zero_iff.mpr endBuf
      cases next
      cases f <;> simp [slots,remaining] at * <;> omega
    · cases next; simp [slots,remaining];omega
  | read =>
    let bs := delivered p q rest .read
    have eq : bs ++ rest.drop bs.length = rest := by
      have h : bs <+: rest := List.take_prefix ..
      conv => lhs;lhs;rw [List.prefix_iff_eq_take.mp h]
      exact List.take_append_drop ..
    have unit : q.extra = 0 → bs.length ≤ 1 := by
      unfold bs
      simp [delivered]
      omega
    change advance .read bs = some u at next
    change slots (rest.drop bs.length) u < _ ∧ _
    simp only [advance,List.isEmpty_iff] at next
    split at next
    next z =>
      cases next
      have z' := (end_iff a).mp z
      subst rest
      simp [slots,reads,through]
    next n =>
      have pos := List.length_pos_iff.mpr n
      have pos' := List.length_pos_iff.mpr (through_nonempty n)
      have le := (through_prefix bs).length_le
      cases next
      change _ ∧ (q.extra = 0 → slots (rest.drop bs.length) _ + 1 = _)
      by_cases hit : 10 ∈ bs
      · have h : reads rest = 2*(through bs).length + 2 := by
          conv => lhs;rw [←eq]
          simp [reads,through_found hit,hit]
        simp [slots,scan_eq,h,hit]
        omega
      · have h : reads rest = 2*bs.length + reads (rest.drop bs.length) := by
          conv => lhs;rw [←eq]
          simp [reads,through_clear hit,hit,Nat.mul_add,Nat.add_assoc]
        have clean : through bs = bs := by simpa [through] using through_clear hit []
        simp [slots,scan_eq,h,hit,clean]
        omega

theorem enough (a : Granted p) (g : Good p v t) {credit : Nat}
    (ok : slots rest t ≤ credit) (schedule : Schedule) (n : Nat) :
    run p (.ready n t) (StreamLine.drive p schedule credit n rest t) = some (.stop .ok) := by
  induction credit generalizing n t v rest with
  | zero => cases t <;> simp only [slots,reads] at ok <;> repeat' first | omega | split at ok
  | succ k ih =>
    have valid := supplied g (schedule n) rest
    have follows := progress a g valid
    simp only [StreamLine.drive,join,turn_checked valid,Option.bind_some]
    cases next : advance t (delivered p (schedule n) rest t) with
    | none => rfl
    | some u =>
      have drop := (decreases a g next).1
      rw [next] at follows
      exact ih follows (by omega) (n+1)

theorem minimum (a : Granted p) (g : Good p v t) {credit n : Nat}
    (ok : run p (.ready n t) (StreamLine.drive p Simultaneous.service credit n rest t) =
        some (.stop .ok)) : slots rest t ≤ credit := by
  induction credit generalizing n t v rest with
  | zero => simp [StreamLine.drive,run] at ok
  | succ k ih =>
    have valid := supplied g (Simultaneous.service n) rest
    have follows := progress a g valid
    simp only [StreamLine.drive,join,turn_checked valid,Option.bind_some] at ok
    cases next : advance t (delivered p (Simultaneous.service n) rest t) with
    | none => cases t <;> simp [advance,slots] at next ⊢ <;> split at next <;> contradiction
    | some u =>
      have drop := (decreases a g next).2 rfl
      rw [next] at follows ok
      have lim := ih follows ok
      omega

theorem output {credit} {source : Bytes} {schedule}
    (a : Granted p) (yes : replay p (session p schedule credit source) = some (.stop .ok)) :
    (view (session p schedule credit source)).written = through source := by
  obtain ⟨run,_,out,_⟩ := StreamLine.required (source:=source) a schedule
    (show 2 * source.length + 4 ≤ credit + (2*source.length+4) by omega)
  have part : session p schedule credit source <+:
      session p schedule (credit + (2*source.length+4)) source := by
    simp only [session,if_pos a]
    exact extend ..
  obtain ⟨tail,eq⟩ := part
  rw [←eq] at run out
  rw [Simultaneous.equality yes run,List.append_nil] at out
  exact out

variable {i : Image} {b : Nat}

theorem per_input (valid : checked i = true) (word : b < 2^64)
    (engine : Engine) (source : Bytes) (credit : Nat) :
    (∀ policy schedule, Granted policy →
      StreamController.service i engine policy b source schedule credit = some (through source))
    ↔ slots source .start ≤ credit ∧ charge source ≤ b := by
  constructor
  · intro all
    obtain ⟨r,h,done⟩ := ((predicted valid word Tight.issued ..).mp
      (all _ Simultaneous.service Tight.issued)).2
    obtain ⟨ok,paid⟩ := (success_iff h).mp done
    simp only [Tight.no_cancel ok, Tight.unit_cost ok rfl,output Tight.issued ok,through_lf] at paid
    simp only [replay,session,if_pos Tight.issued,beginRun] at ok
    refine ⟨minimum Tight.issued (v:={}) (t:=.start) rfl ok,?_⟩
    unfold charge
    by_cases hit : 10 ∈ source <;> simp only [hit,if_true,if_false] at * <;> omega
  · rintro ⟨limit,fee⟩ p q grant
    apply (predicted valid word grant ..).mpr
    obtain ⟨r,h,_⟩ := StreamBudget.legal valid word grant engine credit q source
    refine ⟨rfl,r,h,(success_iff h).mpr ?_⟩
    have ok : replay p (session p q credit source) = some (.stop .ok) := by
      simp only [replay,session,if_pos grant,beginRun]
      exact enough grant (v:={}) (t:=.start) rfl limit q 0
    refine ⟨ok,?_⟩
    rw [Tight.no_cancel ok]
    have costs := (Tight.success_cost ok).2
    simp only [output grant ok,through_lf] at costs
    unfold charge at fee
    by_cases hit : 10 ∈ source <;> simp only [hit,if_true,if_false] at * <;> omega

end StreamController.Sharp
