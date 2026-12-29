import StreamBudget.Safety

namespace StreamBudget
open StreamLine

variable {i : Image} {p : Policy} {b : Nat} {es : List Event} {r : Receipt}
  {engine : Engine} {c : Call}

/-- The call ticket and the incoming balance come from an actual
    commitment before cancellation. Data copied out of the cancelled
    session can still be present in the view, without starting a guest. -/
theorem locate (mem : c ∈ calls b es) :
    ∃ pre id cap tail, es = pre ++ .commit c.ticket (.read id cap) c.chunk :: tail ∧
      .cancel ∉ pre ∧ c.before = b-debits pre ∧ c.sample = predict c.chunk c.before := by
  induction es generalizing b with
  | nil => simp [calls] at mem
  | cons e es ih =>
    rw [calls] at mem
    split at mem
    · simp at mem
    next ne =>
      have prev (rest : c ∈ calls (b-debit e) es) :
          ∃ pre id cap tail, e::es = pre ++ .commit c.ticket (.read id cap) c.chunk :: tail ∧
            .cancel ∉ pre ∧ c.before = b-debits pre ∧ c.sample = predict c.chunk c.before := by
        obtain ⟨pre,id,cap,tail,eq,no,incoming,sample⟩ := ih rest
        exact ⟨e::pre,id,cap,tail,by rw [eq];rfl,by simp [no,Ne.symm ne],
          by simp [incoming,debits,Nat.sub_sub],sample⟩
      cases read : getRead e with
      | none => apply prev;simpa [read,free read] using mem
      | some pair =>
        obtain ⟨n,xs⟩ := pair
        simp only [read,List.mem_cons] at mem
        rcases mem with rfl|rest
        · obtain ⟨id,cap,rfl⟩ := read_iff.mp read
          exact ⟨[],id,cap,es,rfl,by simp,rfl,rfl⟩
        · apply prev;rw [paid_read read];exact rest

theorem correspondence (ok : verify i engine p b es r = true) (seen : c ∈ r.log.calls) :
    let s := Payments.start c.chunk c.before
    let k := Payments.config c.before
    let plan := Payments.plan (demand c.chunk)
    invoke i .air c.chunk c.before = some c.sample ∧
    invoke i .wasm c.chunk c.before = some c.sample ∧
    ∃ rs, Chain.accept RuntimeImports.Witness.subject k s plan rs = true ∧
      rs.length = c.sample.attempts ∧ RuntimeImports.spent (Chain.effects rs) = c.sample.paid ∧
      RuntimeImports.post s (Chain.effects rs) = ⟨s.heap,c.sample.remaining⟩ ∧
      RuntimeImports.Probe.invoke 65536 c.before s (Chain.plan plan) =
        [if c.sample.answer.isSome then 0 else 1,Int.ofNat c.sample.paid] := by
  obtain ⟨chk,word,_,t,run,_⟩ := accepted.mp ok
  rw [(exact_receipt ok).1] at seen
  obtain ⟨pre,id,cap,tail,eq,_,before,sample⟩ := locate seen
  have small : c.chunk.length ≤ 4096 := by
    apply bounded run (.commit c.ticket (.read id cap) c.chunk) _ c.ticket c.chunk rfl
    rw [eq];simp
  have fit : c.before < 2^64 := by omega
  rw [sample]
  exact ⟨exact_guest chk .air small _,exact_guest chk .wasm small _,Payments.connected small fit⟩

theorem active (ok : verify i engine p b es r = true)
    {pre k id cap xs tail} (eq : es = pre ++ .commit k (.read id cap) xs :: tail)
    (no : .cancel ∉ pre) :
    let incoming := b-debits pre
    ⟨k,incoming,xs,predict xs incoming⟩ ∈ r.log.calls ∧ debits pre ≤ b := by
  subst es
  have part := List.prefix_append pre (.commit k (.read id cap) xs :: tail)
  have enough : price pre ≤ b := by
    by_cases low : r.result = .exhausted
    · exact (terminal ok low).2.2 _ part (by simp)
    · have full := mt (exact_receipt ok).2.1.mpr low
      exact Nat.le_trans (monotone part) (Nat.le_of_not_gt full)
  have fee := clean no []
  simp [price] at fee
  rw [(exact_receipt ok).1]
  refine ⟨?_,fee ▸ enough⟩
  simp [ledger,split_calls pre no,calls,getRead]

theorem offered (ok : verify i engine p b es r = true)
    {pre k id cap xs tail} (eq : es = pre ++ .commit k (.read id cap) xs :: tail)
    (no : .cancel ∉ pre) (next : tail ≠ []) :
    invoke i engine xs (b-debits pre) =
      some ⟨some (through xs),demand xs,b-debits pre-demand xs,demand xs⟩ := by
  have part := (active ok eq no).1
  have hit : debits pre + demand xs ≤ b := by
    let a := pre ++ [.commit k (.read id cap) xs]
    have same : es = a ++ tail := by simp [a,eq]
    have pref : a <+: es := ⟨tail,same.symm⟩
    have enough : price a ≤ b := by
      by_cases low : r.result = .exhausted
      · exact (terminal ok low).2.2 a pref (by rw [same];simp [next])
      · exact Nat.le_trans (monotone pref) (Nat.le_of_not_gt (mt (exact_receipt ok).2.1.mpr low))
    rw [clean no] at enough
    simpa [price,debit,demand] using enough
  have both := correspondence ok part
  have yes : demand xs ≤ b-debits pre := by omega
  cases engine with
  | air => simpa only [predict,if_pos yes] using both.1
  | wasm => simpa only [predict,if_pos yes] using both.2.1

end StreamBudget
