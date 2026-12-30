import HttpBody.Guarantees

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

theorem prefix_safe {pkg p g c v r a abort fmt xs ys vs ws rs n view}
    (ok : verify pkg p g c v r a abort fmt (xs ++ ys) vs ws rs = some (n,view)) :
    ∃ s, trace xs = some s ∧ s.valid valueCap ∧ s.bytes = received xs ∧
      s.bytes <+: received (xs ++ ys) ∧ blocks s <+: rs ∧
      ∀ b, began b s → ∃ q, prepare p g c = .pass q ∧
        Source a (subject p g v q abort) fmt xs b := by
  obtain ⟨_,⟨t,reader,rfl⟩,parent⟩ := verified.mp ok
  obtain ⟨s,left,valid,seen,part,_⟩ := every_prefix reader
  have tail := reader
  unfold trace at tail left
  rw [List.filterMap_append,append_check,left,Option.bind_some] at tail
  refine ⟨s,left,valid,seen,by rwa [← (exact_bytes reader).2.1],Listing.growth valid tail,?_⟩
  intro b started
  have present := ((provenance (s:=.idle) trivial left).1 started).resolve_left id
  obtain ⟨_,q,t,ready,inspect,_⟩ := HttpExchange.accepts.mp parent
  obtain ⟨pre,flag,post,h⟩ := at_start present
  rw [List.filterMap_append,h,List.append_assoc (pre ++ [_])] at inspect
  have held : reserve (a.schedule 0) = .held := by
    apply Classical.byContradiction
    intro no
    have e := (blocked inspect no).1
    simp at e
  obtain ⟨_,ex⟩ := issued inspect ready held
  obtain ⟨s,w,first,_⟩ := every_cut ex
  obtain ⟨rfl,idle,read,_,f,status,loc,_,_,_,len,small,found,resp,bound,used⟩ :=
    Origin.origin ready first
  exact ⟨q,ready,read,pre,post,s,w,f,status,loc,h,first,idle,len,small,found,resp,bound,used⟩

theorem continuation {pkg p g c v r a abort fmt xs ys vs ws rs n view q u w t}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule 0) = .held)
    (later : execution a (subject p g v q abort) fmt ((xs ++ ys).filterMap project) = some (u,w))
    (reader : trace (xs ++ ys) = some t) :
    ∃ workerTail readerTail, verify pkg p g c v r a abort fmt (xs ++ ys) vs
      (ws ++ workerTail) (rs ++ readerTail) = some (n,view) ∧
      t.bytes = received xs ++ received ys ∧
      (∀ b, trace xs = some (.closed b) → t = .closed b) := by
  obtain ⟨same,⟨s,first,rfl⟩,parent⟩ := verified.mp ok
  rw [List.filterMap_append] at later
  obtain ⟨more,extended⟩ := HttpExchange.Prefix.afterReply parent ready held later
  have tail := reader
  unfold trace at tail first
  rw [List.filterMap_append,append_check,first,Option.bind_some] at tail
  obtain ⟨valid,seen,_⟩ := exact_bytes first
  obtain ⟨_,bytes,frozen⟩ := ledger valid tail
  obtain ⟨suffix,eq⟩ := Listing.growth valid tail
  exact ⟨more,suffix,verified.mpr ⟨same,⟨_,reader,eq⟩,by rwa [List.filterMap_append]⟩,
    by rw [bytes,seen]; rfl,fun b h => frozen b (Option.some.inj (first.symm.trans h))⟩

theorem timely_success {pkg p g c v r a abort fmt xs vs ws rs n view q bs qs}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6) (prompt : qs.length < n)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    returned view = bs ∧ diagnostic view = none ∧ received xs = bs ∧ 0 ≤ view.code := by
  obtain ⟨_,_,visible,_⟩ := sound ok
  obtain ⟨_,_,_,pos,_,_,_,ret,diag⟩ := HttpHost.success (s:=a.schedule n)
    ready held route fits prompt space ptr low
  rw [visible] at ret diag pos
  exact ⟨ret,diag,(delivered ok pos ptr low).2.1.trans ret,pos⟩

theorem paired {pkg p net s₁ s₂ i ptr len v r a abort f₁ f₂ xs ys vs ws rs vs' ws' rs' t x y}
    (left : verify pkg p ⟨net,s₁⟩ (call .secret i ptr len) v r a abort f₁ xs vs ws rs = some (t,x))
    (right : verify pkg p ⟨net,s₂⟩ (call .secret i ptr len) v r a abort f₂ ys vs' ws' rs' = some (t,y))
    (same : let blob := FileWrite.Slice.mk (ptr+24) (len-24)
       shape (readFields i.memory blob s₁ true) = shape (readFields i.memory blob s₂ true))
    (peer : SameResponse v) : x = y ∧ diagnostic x = diagnostic y := by
  obtain ⟨_,_,_,_,l,_⟩ := HttpExchange.accepts.mp (verified.mp left).2.2
  obtain ⟨_,_,_,_,h,_⟩ := HttpExchange.accepts.mp (verified.mp right).2.2
  exact HttpExchange.paired l h same peer

end HttpBody
