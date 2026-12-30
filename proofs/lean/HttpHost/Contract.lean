import HttpHost.Success

namespace HttpHost
open KeyValue (Bytes Input Resource Enough)

/-- Actual wire commitments can be smaller than attempted sends. At a cut
    through any attempt, the bytes sent so far must come from that attempt.
    The serializer, endpoint binding and byte order are provider premises. -/
def InFlight (encode : Request → Bytes) (w : Work) (before : List Request)
    (q : Request) (sent : Bytes) :=
  (before ++ [q]) <+: w.requests ∧ sent <+: encode q

theorem sent_prefix {p g c v s r w encode before q sent}
    (work : (serve p g c v s r).work = some w)
    (cut : InFlight encode w before q sent) :
    before.length < 6 ∧ Authorized g.net q.url q.method ∧
    (before ≠ [] → q.fields = []) ∧ sent = (encode q).take sent.length := by
  obtain ⟨n,safe,empty⟩ := every_prefix work cut.1
  rw [List.length_append,List.length_singleton] at n
  refine ⟨by omega,safe _ (by simp),?_,?_⟩
  · intro ne
    cases before with
    | nil => contradiction
    | cons a xs => exact empty _ (by simp)
  · obtain ⟨tail,e⟩ := cut.2
    rw [← e,List.take_left]

def Meets (t : Suite) : Prop :=
  ∀ k i ptr len p g v s r, let c := call k i ptr len
    ∃ out, invoke (t.image k) k i ptr len p g v s r = some out ∧
      out = serve p g c v s r ∧
      (∀ e, destination p g.net c = .deny e → out = reject c.input e) ∧
      (∀ e, prepare p g c = .deny e → out = reject c.input e) ∧
      (∀ w, out.work = some w →
        (s.previous < 64 ∧ s.spawn = true) ∧
        (∀ xs, xs <+: w.requests → xs.length ≤ 6 ∧
          (∀ a ∈ xs, Authorized g.net a.url a.method) ∧
          (∀ a ∈ xs.drop 1, a.fields = [])) ∧
        (∀ encode before q sent, InFlight encode w before q sent →
          before.length < 6 ∧ Authorized g.net q.url q.method ∧
          (before ≠ [] → q.fields = []) ∧ sent = (encode q).take sent.length) ∧
        (s.timely ≤ w.beats ∨ w.done = none →
          out = ⟨some .held,some w,none,⟨-502,c.input⟩⟩)) ∧
      (out.delivery = some .delivered →
        ∃ q bytes xs, prepare p g c = .pass q ∧ reserve s = .held ∧
          Route p g.net v bytes 0 q xs ∧ xs.length ≤ 6 ∧ xs.length < s.timely ∧
          Enough c.input r bytes)

theorem sound {t} (ok : check t = true) : Meets t := by
  intro k i ptr len p g v s r c
  refine ⟨_,exact_result ok k i ptr len p g v s r,rfl,fun _ e =>
    refused (preempt e) v s r,fun _ e => refused e v s r,?_,fun h => delivery h⟩
  intro w hw
  exact ⟨slot_held.mp (worker.mp hw).1,fun _ sub => every_prefix hw sub,
    fun _ _ _ _ part => sent_prefix hw part,detached hw⟩

def Required (t : Suite) : Prop :=
  ∀ (k : Kind) (a : Packet) (p : Parser) (g : Policy) v s r text u fs bs xs,
    a.Valid k → utf a.url = some text → p.parse text = some u →
    Authorized g.net u (a.data k).method → a.decodedFields k g.secrets = .pass fs →
    s.previous < 64 → s.spawn = true →
    Route p g.net v bs 0 ⟨u,(a.data k).method,a.body,fs⟩ xs →
    xs.length ≤ 6 → xs.length < s.timely → Enough a.input r bs →
    ∃ out, invoke (t.image k) k a.input 1024 (Int32.ofNat a.len) p g v s r = some out ∧
      Success a.input bs xs out

theorem sufficient {t} (ok : check t = true) : Required t := by
  intro k a p g v s r text u fs bs xs valid url parse auth fields room spawn route n fast space
  have prep := Packet.prepared_packet valid url parse auth fields
  obtain ⟨ptr,low⟩ := Packet.bounds valid
  refine ⟨_,exact_result ok k a.input 1024 _ p g v s r,?_⟩
  have eq : (a.entry k).input = a.input := by cases k <;> rfl
  have result := success (c:=a.entry k) (s:=s) (r:=r) prep (slot_held.mpr ⟨room,spawn⟩)
    route n fast (by rw [eq]; exact space) (by rw [eq]; exact ptr) (by rw [eq]; exact low)
  rw [eq] at result
  exact result

def PrivateView (t : Suite) : Prop :=
  ∀ p net s₁ s₂ i ptr len v sch r,
    let x := FileWrite.Slice.mk (ptr+24) (len-24)
    shape (readFields i.memory x s₁ true) = shape (readFields i.memory x s₂ true) →
    SameResponse v →
    let runOne := fun secrets =>
      (invoke (t.image .secret) .secret i ptr len p ⟨net,secrets⟩ v sch r).map Receipt.visible
    runOne s₁ = runOne s₂ ∧ (runOne s₁).map diagnostic = (runOne s₂).map diagnostic

theorem confidential {t} (ok : check t = true) : PrivateView t := by
  intro p net s₁ s₂ i ptr len v sch r x same peer runOne
  have eq : runOne s₁ = runOne s₂ := by
    simp only [runOne,exact_result ok,Option.map_some,call]
    exact congrArg some (coupled same peer)
  exact ⟨eq,congrArg (Option.map diagnostic) eq⟩

end HttpHost
