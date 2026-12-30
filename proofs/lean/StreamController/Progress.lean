import StreamController.Service
namespace StreamController
open StreamLine StreamBudget

/-- A short script can leave work pending. A generated history that
    uses fewer turns than available has finished the two closes. -/
theorem early {p : Policy} {v : View} {t : Task} (a : Granted p) (g : Good p v t)
    (q : Schedule) (fuel n : Nat) (rest : Bytes) :
    let es := StreamLine.drive p q fuel n rest t
    es.map (encode (planned q)) = script q fuel n ∨
      run p (.ready n t) es = some (.stop .ok) := by
  induction fuel generalizing t v n rest with
  | zero => exact .inl rfl
  | succ k ih =>
    have allow := supplied g (q n) rest
    have after := progress a g allow
    have encoded := (turn_ok p {rest:=rest} q n t).2.2
    dsimp only at encoded ⊢
    rw [StreamLine.drive,join,turn_checked allow,List.map_append,encoded,script]
    cases next : advance t (delivered p (q n) rest t) with
    | none => exact .inr rfl
    | some u =>
      rw [next] at after
      rcases ih after (n+1) (remaining rest t (delivered p (q n) rest t)) with eq|done
      · exact .inl (congrArg (turn (q n) n ++ ·) eq)
      · exact .inr done

variable {i : Image} {e : Engine} {p : Policy} {b fuel : Nat} {source : Bytes}
  {o : Observation} {q : Schedule} {r : Receipt} {cs : List Pulse}

theorem end_unique {es : List Event} {s : State}
    (ok : replay p r.log.events = some (.stop .ok)) (part : r.log.events <+: es)
    (run : replay p es = some s) : r.log.events = es := by
  obtain ⟨more,rfl⟩ := part
  rw [Simultaneous.equality ok run,List.append_nil]

theorem equivalent (a : Granted p)
    (pred : inspect i e p b (session p q fuel source) = some r)
    (out : drive i e p b source (script q fuel 0) = some o) :
    o.record.report = r := by
  obtain ⟨eq,part,ok⟩ := names_prefix pred
  have avail := served p {rest:=source} q fuel 0 .start
  have branch := early a (v:={}) (t:=.start) rfl q fuel 0 source
  dsimp only at avail branch
  have seen : check i e p b r.log.events ⟨StreamBudget.bind i e p b,r⟩ = true :=
    bound.mpr ⟨rfl,ok⟩
  have full : session p q fuel source = StreamLine.drive p q fuel 0 source .start := by
    rw [session,if_pos a]
  have fit := realizes_prefix avail.1 (full ▸ part : r.log.events <+: StreamLine.drive p q fuel 0 source .start)
  have prog := (part.map (encode (planned q))).trans (by rw [full];exact avail.2)
  have actual := predict_prefix a fit seen prog out
  have check := (bound.mp (checked_record out)).2
  have exactEvents : r.log.events = o.record.report.log.events := by
    by_cases low : r.result = .exhausted
    · obtain ⟨tail,eq'⟩ := actual
      by_cases stop : tail = []
      · rw [stop,List.append_nil] at eq';exact eq'
      · have h := no_suffix ok low stop o.record.report
        rw [eq',check] at h;contradiction
    · have ready := Nat.le_of_not_gt (mt (exact_receipt ok).2.1.mpr low)
      have enough : price (session p q fuel source) ≤ b := by
        apply Classical.byContradiction
        intro bad
        have fail := over (fails (Nat.lt_of_not_ge bad))
        rw [←eq] at fail
        omega
      rw [funded enough,full] at eq
      rcases branch with short|done
      · have len := (effects out).2.2
        have count := congrArg List.length short
        rw [List.length_map,←eq] at count
        have lower := actual.length_le
        exact actual.eq_of_length (by omega)
      · obtain ⟨_,_,_,s,trace,_⟩ := accepted.mp check
        exact end_unique (by rw [eq,replay,beginRun,if_pos a];exact done) actual trace
  have actualCheck := checked_record out
  rw [←exactEvents] at actualCheck
  exact congrArg Record.report (StreamBudget.unique actualCheck seen)

end StreamController
