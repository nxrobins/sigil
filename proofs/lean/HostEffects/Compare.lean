import HostEffects.Transfer

namespace HostEffects

/-- Compare separate invocations over the same observed source. No stream
    obtains a file grant. Only the selected output bytes are placed in the
    fresh writer, whose destination must have its own authority. -/
inductive Choice where
  | csv | line
  deriving DecidableEq, Repr

def Choice.result (choice : Choice) (xs : Bytes) :=
  match choice with
  | .csv => CsvRead.header xs
  | .line => StreamLine.through xs

theorem part (choice : Choice) (xs) : choice.result xs <+: xs := by
  cases choice with
  | csv => exact List.takeWhile_prefix _
  | line => exact StreamLine.through_prefix _

structure Comparison (b : Bundle) (r : CsvRead.Request) (w : CsvRead.World)
    (mem : CsvRead.Memory) (fuel : Nat) (p : StreamLine.Policy)
    (schedule : StreamLine.Schedule) (rounds : Nat) (xs : Bytes)
    (es : List StreamLine.Event) : Prop where
  read : Observed b r w mem fuel xs
  stream : Shared b p schedule rounds xs es
  output : ∀ choice : Choice, choice.result xs <+: xs ∧
    choice.result xs = (match choice with
    | .csv => CsvRead.header (StreamLine.view es).written
    | .line => (StreamLine.view es).written)
  write : ∀ choice : Choice, ∀ d o, Ready d o → ∀ ts,
    let data := choice.result xs
    (FileWrite.Progressing ts → Written b d o data ts 0 data) ∧
    ((FileWrite.serve o data ts).status ≠ .ok →
      ∃ bytes, Written b d o data ts (-500) bytes ∧ bytes ≠ data ∧ bytes <+: xs)
  refused : ∀ choice : Choice, ∀ d : Sink, (d.input (choice.result xs)).valid →
    d.writeRoots = [] → ∀ ts,
      ∃ j v, let i := d.input (choice.result xs)
        FileWrite.invoke b.write i d.readRoots d.writeRoots d.world ts =
          some ⟨j,v,i.mem,i.bump⟩ ∧
        ∀ a, a <+: j → FileWrite.observed d.files a = d.files

def Composes (b : Bundle) :=
  ∀ r w m fuel p schedule rounds xs, Placed r m fuel → CsvRead.Stable w r →
    CsvRead.Delivered r w xs → xs.length < fuel → StreamLine.Granted p →
    2 * xs.length + 4 ≤ rounds →
    ∃ es, Comparison b r w m fuel p schedule rounds xs es

theorem compare_runs {b} (ok : Valid b) : Composes b := by
  intro r w m fuel p schedule rounds xs pos stable delivered paid grant enough
  have input := observation ok pos stable delivered paid
  obtain ⟨es,stream⟩ := shared ok grant schedule enough
  refine ⟨es,input,stream,?_,?_,fun _ _ layout no ts => no_authority ok _ layout no ts⟩
  · intro choice
    refine ⟨part _ _,?_⟩
    cases choice
    · exact stream.header.symm
    · exact stream.written.symm
  · intro choice d o dst ts
    have bound : (choice.result xs).length ≤ FileWrite.bodyCap :=
      Nat.le_trans (part choice xs).length_le delivered.fits
    refine ⟨write_all ok dst bound,?_⟩
    intro bad
    obtain ⟨bytes,history,ne,_⟩ := write_failed ok dst bound bad
    exact ⟨bytes,history,ne,history.2.2.2.2.2.trans (part choice xs)⟩

/-- A separately supplied stream history must account for its source.
    A successful report cannot replace provenance with an arbitrary
    matching prefix when a longer file was actually delivered. -/
theorem compare_observed {b : Bundle} {r w m fuel p l engine es xs ys}
    (read : Observed b r w m fuel xs)
    (stream : StreamLine.acceptsOutput (b.line l) engine p es ys = true)
    (same : From xs es) :
    (∃ h obs, CsvRead.replay b.csv r w m fuel =
      some (.ran h obs (.ok (CsvRead.header ys))) ∧ h.result = .data r.bump xs) ∧
    ys = StreamLine.through xs ∧ (StreamLine.view es).written = ys := by
  have eq := through_source stream same
  obtain ⟨h,_,bytes,actual,_⟩ := read
  refine ⟨?_,eq,(of_decide_eq_true stream).2⟩
  rw [eq,header_through]
  exact ⟨h,_,actual,bytes⟩

end HostEffects
