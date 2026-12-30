import HttpHost.Packet
import HttpHost.Privacy

namespace HttpHost
open KeyValue (Bytes Input Resource Enough output pack placement unpack delivered output_ok)

def returned (x : View) : Bytes :=
  (x.after.memory.drop (x.code.toNat / KeyValue.word)).take (x.code.toNat % KeyValue.word)

def Success (i : Input) (bs : Bytes) (xs : List Request) (out : Receipt) :=
  out.delivery = some .delivered ∧
  out.work = some ⟨xs,xs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ ∧
  out.visible.code = pack i.bump bs.length ∧
  0 ≤ out.visible.code ∧ out.visible.code < 9223372036854775808 ∧
  out.visible.after.bump = i.bump + bs.length ∧
  out.visible.after.memory.take i.bump = i.memory.take i.bump ∧
  returned out.visible = bs ∧ diagnostic out.visible = none

theorem success {p g c v s r q bs xs}
    (ready : prepare p g c = .pass q) (worker_ok : reserve s = .held)
    (route : Route p g.net v bs 0 q xs) (budget_ok : xs.length ≤ 6)
    (prompt : xs.length < s.timely) (space : Enough c.input r bs)
    (ptr : c.input.bump ≤ c.input.memory.length) (small : c.input.bump < 2147483648) :
    Success c.input bs xs (serve p g c v s r) := by
  have path := required route budget_ok
  have gets : watch s.timely (run p g.net v 6 0 q) = .pass bs :=
    timely (by rw [path]) (by rw [path]; exact prompt)
  obtain ⟨lo,hi,pp,len⟩ := unpack small space.1
  obtain ⟨before,data,_⟩ := placement space ptr
  rw [admitted ready worker_ok]
  simp only [settle,gets,Success,returned,diagnostic]
  rw [path]
  have val : (output c.input r bs).value = pack c.input.bump bs.length := by
    rw [delivered space]
  rw [val,pp,len]
  exact ⟨congrArg some (output_ok.mpr space),rfl,rfl,lo,hi,by rw [delivered space],
    before,data,if_neg (by omega)⟩

theorem delivery {p g c v s r} (h : (serve p g c v s r).delivery = some .delivered) :
    ∃ q bytes xs, prepare p g c = .pass q ∧ reserve s = .held ∧
      Route p g.net v bytes 0 q xs ∧ xs.length ≤ 6 ∧ xs.length < s.timely ∧
      Enough c.input r bytes := by
  unfold serve at h
  split at h
  · contradiction
  · rename_i q ready
    split at h
    · rename_i ok
      simp only [settle,observed] at h
      by_cases fast : (run p g.net v 6 0 q).beats < s.timely
      · rw [if_pos fast] at h
        cases eq : (run p g.net v 6 0 q).done with
        | none => simp [eq] at h
        | some a =>
          cases a with
          | deny => simp [eq] at h
          | pass bs =>
            simp [eq] at h
            have path := necessary eq
            have bound := (budget p g.net v 6 0 q).2
            refine ⟨q,bs,_,ready,ok,path,bound,?_,output_ok.mp h⟩
            have e := congrArg Work.beats (required path bound)
            rw [e] at fast
            exact fast
      · simp [fast] at h
    · contradiction

/-- On a failed final copy the slot was reserved, the peer was called
    and memory allocation plus bump update already succeeded. -/
theorem failed_copy {p g c v s r q bs xs}
    (ready : prepare p g c = .pass q) (held : reserve s = .held)
    (route : Route p g.net v bs 0 q xs) (fit : xs.length ≤ 6)
    (prompt : xs.length < s.timely)
    (space : KeyValue.Space c.input r (c.input.bump + bs.length))
    (bump : r.canBump = true) (fault : r.canCopy = false) :
    let result := serve p g c v s r
    result.work = some ⟨xs,xs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ ∧
    result.delivery = some .copy ∧ result.visible.code = -500 ∧
    result.visible.after.bump = c.input.bump + bs.length := by
  have path := required route fit
  have done : (run p g.net v 6 0 q).done = some (.pass bs) := by rw [path]
  have gets := timely done (t:=s.timely) (by rw [path]; exact prompt)
  have size := (exact_body done).2
  simp only [admitted ready held,settle,gets]
  simp [path,output,Nat.not_lt.mpr size,space,bump,fault]

end HttpHost
