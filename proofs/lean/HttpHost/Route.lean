import HttpHost.Worker

namespace HttpHost
open KeyValue (Bytes valueCap)

/-- Independent success criterion over observed responses. The list
    includes the initial request. Only the last body can supply bytes. -/
inductive Route (p : Parser) (g : Grants) (v : Peer) (bytes : Bytes) :
    Nat → Request → List Request → Prop where
  | last {i q s loc} :
    v i q = .response s loc ⟨bytes,.eof⟩ →
    s < 300 → bytes.length ≤ valueCap → Route p g v bytes i q [q]
  | more {i q s text b r tail} :
    v i q = .response s (some text) b → 300 ≤ s → s < 400 →
    q.fields = [] → p.join q.url.absolute text = some r.url →
    Authorized g r.url r.method → r.method = nextMethod q.method s →
    r.body = nextBody q s → r.fields = [] →
    Route p g v bytes (i+1) r tail → Route p g v bytes i q (q :: tail)

theorem nonempty {p g v bs i q xs} (h : Route p g v bs i q xs) :
    1 ≤ xs.length := by cases h <;> simp

theorem required {p g v bs i q xs n} (h : Route p g v bs i q xs) (fits : xs.length ≤ n) :
    run p g v n i q = ⟨xs,xs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ := by
  induction h generalizing n with
  | last resp small size =>
    cases n with
    | zero => simp at fits
    | succ n =>
      rw [run,show step _ _ _ _ = .body ⟨bs,.eof⟩ from body_phase.mpr ⟨_,_,resp,small⟩]
      simp [finish,Nat.not_lt.mpr size]
  | @more i q s text b r tail resp lo hi f join ok method body fs _ ih =>
    cases n with
    | zero => simp at fits
    | succ n =>
      have red : redirect p g q s (some text) = .pass r :=
        redirected.mpr ⟨text,rfl,f,join,ok,method,body,fs⟩
      have e : step p g q (v i q) = .follow r := retry.mpr ⟨_,_,_,resp,lo,hi,red⟩
      rw [run,e]
      simp [prepend,ih (by simpa using fits : tail.length ≤ n)]

theorem necessary {p g v bs i q n} (h : (run p g v n i q).done = some (.pass bs)) :
    Route p g v bs i q (run p g v n i q).requests := by
  induction n generalizing i q with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h ⊢
    split at h <;> try (simp at h; done)
    · rename_i b eq
      obtain ⟨s,loc,resp,small⟩ := body_phase.mp eq
      rcases b with ⟨xs,stop⟩
      cases stop <;> simp [finish] at h
      split at h <;> simp_all
      exact .last resp small (by assumption)
    · rename_i r eq
      obtain ⟨s,loc,b,resp,lo,hi,red⟩ := retry.mp eq
      obtain ⟨text,rfl,empty,join,ok,m,body,fields⟩ := redirected.mp red
      exact .more resp lo hi empty join ok m body fields (ih h)

theorem status_code {p g v i q s loc b} (resp : v i q = Reply.response s loc b)
    (bad : 400 ≤ s) (n) :
    run p g v (n+1) i q = ⟨[q],0,none,some (.deny (-(s : Int)))⟩ := by
  simp [run,resp,step,Nat.not_lt.mpr bad,bad]

theorem last_redirect {p g v i q s loc b r}
    (resp : v i q = Reply.response s loc b) (lo : 300 ≤ s) (hi : s < 400)
    (red : redirect p g q s loc = .pass r) :
    run p g v 1 i q = ⟨[q],1,none,some (.deny (-310))⟩ := by
  simp [run,resp,step,lo,hi,red,prepend]

theorem refused_redirect {p g v i q s loc b e}
    (resp : v i q = Reply.response s loc b) (lo : 300 ≤ s) (hi : s < 400)
    (red : redirect p g q s loc = .deny e) (n) :
    run p g v (n+1) i q = ⟨[q],0,none,some (.deny e)⟩ := by
  simp [run,resp,step,lo,hi,red]

end HttpHost
