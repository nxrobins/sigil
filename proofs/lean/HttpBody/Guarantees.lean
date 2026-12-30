import HttpBody.Contract
import HttpBody.Post

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

theorem delivered {pkg p g c v r a abort fmt xs vs ws rs n view}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view))
    (nonneg : 0 ≤ view.code) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    let bs := returned view
    rs = Listing.path .complete ∧ received xs = bs ∧ bs.length ≤ valueCap ∧
    view.code = KeyValue.pack c.input.bump bs.length ∧
    view.after.memory.take c.input.bump = c.input.memory.take c.input.bump ∧
    diagnostic view = none ∧
    (∃ q qs, prepare p g c = .pass q ∧ Route p g.net v bs 0 q qs ∧
        qs.length ≤ 6 ∧ qs.length < n ∧ KeyValue.Enough c.input r bs ∧
        Source a (subject p g v q abort) fmt xs ⟨bs,.eof⟩) ∧
    ∃ first last k,
      xs = first ++ Tick.outer (.signal (.worker (.post (.done (.pass bs))) (some true))) :: last ∧
      received first = bs ∧ room valueCap bs k ∧ Tick.pull (.zero k) ∈ first ∧
      (∀ p, Tick.pull p ∉ last) := by
  obtain ⟨_,⟨_,reader,rfl⟩,parent⟩ := verified.mp ok
  obtain ⟨rfl,bytes,small,_,pack,old,diag,origin⟩ := delivery_trace parent reader nonneg ptr low
  obtain ⟨pre,post,k,h,_,seen,roomOk,hit,tail⟩ := Post.chronological parent reader nonneg ptr low
  exact ⟨by simp [blocks,Listing.branch,Nat.not_lt.mpr small],bytes,small,pack,old,diag,origin,
    pre,post,k,h,seen,roomOk,hit,tail⟩

theorem errors {pkg p g c v r a abort fmt xs vs ws rs n view b}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view))
    (ended : trace xs = some (.closed b)) :
    received xs = b.bytes ∧ EvidenceOf valueCap b (xs.filterMap observe) ∧
    (b.stop ≠ .eof → view = ⟨-502,c.input⟩) ∧
    (b.stop = .eof → b.bytes.length > valueCap →
      b.bytes.length = valueCap + 1 ∧ rs = Listing.path .tooLong ∧
      (∃ q, prepare p g c = .pass q ∧
        view = ⟨if (run p g.net v 6 0 q).beats < n then -413 else -502,c.input⟩)) := by
  obtain ⟨_,_,_,q,s,ready,reader,bytes,limit,rfl,_,all⟩ := sound ok
  rw [ended] at reader
  cases reader
  obtain ⟨_,result⟩ := all b rfl
  refine ⟨bytes,(closed ended).2.1,?_,?_⟩
  · intro bad
    rw [result]
    cases h : b.stop <;> simp [h,outcome,applyAnswer] <;> contradiction
  · intro eof big
    change b.bytes.length ≤ valueCap+1 at limit
    refine ⟨by omega,?_,q,ready,?_⟩
    · cases b; simp_all [blocks,Listing.branch]
    · rw [result]
      simp [outcome,eof,big]
      split <;> rfl

theorem required {p g c v r a abort q bs qs pool ps}
    (ready : prepare p g c = .pass q)
    (admit : Admission.admit a = some pool) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6)
    (stable : ∀ u ∈ qs, p.parse u.url.absolute = some u.url)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) (fmt : Format)
    (valid : Recover.recover valueCap [] ps = some ⟨bs,.eof⟩) :
    let j := subject p g v q abort
    let xs := decorate ps (full j fmt 0 (timelyEvents j))
    ∃ vs ws view, verify canonical p g c v r a abort fmt xs vs ws (Listing.path .complete) =
      some (qs.length+1,view) ∧ received xs = bs ∧ returned view = bs ∧ diagnostic view = none := by
  intro j xs
  have state : j.work = ⟨qs,qs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ :=
    HttpHost.required route fits
  have small : bs.length ≤ valueCap := space.1
  have reader : trace xs = some (.closed ⟨bs,.eof⟩) :=
    constructive (j:=j) fmt (by rw [state]) (by rw [state]) small valid
  obtain ⟨vs,ws,view,ok,ret,diag⟩ := HttpExchange.required (abort:=abort)
    ready admit held route fits stable space ptr low fmt
  refine ⟨vs,ws,view,verified.mpr ⟨rfl,⟨_,reader,?_⟩,?_⟩,(closed reader).2.2.1,ret,diag⟩
  · simp [blocks,Listing.branch,Nat.not_lt.mpr small]
  · unfold xs
    rw [erased_pulls]
    simpa only [canonical,HttpExchange.Witness.same] using ok

end HttpBody
