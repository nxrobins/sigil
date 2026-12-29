import HttpShim.Fields

namespace HttpShim
open HttpHost
open KeyValue (Bytes Slice)

inductive Stop where
  | exports | url | grant | body
  | size (secret : Bool)
  | text (secret : Bool)
  | expand
  | loop (secret : Bool) (count : Nat) (ok : Bool)
  | bare
  deriving DecidableEq, Repr

def Stop.fetch : Stop → Bool
  | .bare | .loop _ _ true => true
  | _ => false

abbrev Log (α : Type) := Stop × Decision α

def submit (u : Url) (b : Bytes) : Decision Fields → Decision Request
  | .deny e => .deny e
  | .pass fs => .pass ⟨u,.post,b,fs⟩

def collect (secret : Bool) (s : String) : Log Fields :=
  let r := rows (s.splitOn "\n")
  (.loop secret r.pushed.length r.complete,r.decision)

def headers (m : Bytes) (x : Slice) (s : Secrets) (secret : Bool) : Log Fields :=
  if x.len.toInt < 0 ∨ 8192 < x.len.toInt then (.size secret,.deny (-431))
  else
    match readText m 8192 x with
    | .deny e => (.text secret,.deny e)
    | .pass blob =>
      if secret then
        match expand s blob with
        | .deny e => (.expand,.deny e)
        | .pass out => collect true out.text
      else collect false blob

def load (m : Bytes) (s : Secrets) (u : Url) : Data → Log Request
  | .get => (.bare,.pass ⟨u,.get,[],[]⟩)
  | .post b =>
    match FileWrite.copy m FileWrite.bodyCap b with
    | .error f => (.body,.deny f.code)
    | .ok bs => (.bare,.pass ⟨u,.post,bs,[]⟩)
  | .fields b x secret =>
    match FileWrite.copy m FileWrite.bodyCap b with
    | .error f => (.body,.deny f.code)
    | .ok bs =>
      let h := headers m x s secret
      (h.1,submit u bs h.2)

def plan (p : Parser) (g : Policy) (c : Call) : Log Request :=
  if c.input.exports then
    match readText c.input.memory FileWrite.pathCap c.url with
    | .deny e => (.url,.deny e)
    | .pass v =>
      match validate g.net c.data.method (-400) (-400) (p.parse v) with
      | .deny e => (.grant,.deny e)
      | .pass u => load c.input.memory g.secrets u c.data
  else (.exports,.deny (-500))

theorem parsed (m x s secret) :
    (headers m x s secret).2 = readFields m x s secret := by
  unfold headers readFields
  split
  · rfl
  · cases readText m 8192 x with
    | deny => rfl
    | pass blob =>
      cases secret
      · exact rows_match _
      · simp only [parseBlob,if_true]
        cases expand s blob with
        | deny => rfl
        | pass => exact rows_match _

theorem loaded (m s u d) : (load m s u d).2 =
    match payload m s d with
    | .deny e => .deny e
    | .pass (bs,fs) => .pass ⟨u,d.method,bs,fs⟩ := by
  cases d with
  | get => rfl
  | post b =>
    simp only [load,payload]
    cases FileWrite.copy m FileWrite.bodyCap b <;> rfl
  | fields b x sec =>
    simp only [load,payload]
    cases FileWrite.copy m FileWrite.bodyCap b with
    | error => rfl
    | ok =>
      simp only [parsed]
      cases readFields m x s sec <;> rfl

theorem agrees (p g c) : (plan p g c).2 = prepare p g c := by
  unfold plan prepare destination
  split
  · cases readText c.input.memory FileWrite.pathCap c.url with
    | deny => rfl
    | pass v =>
      simp only
      cases validate g.net c.data.method (-400) (-400) (p.parse v) with
      | deny => rfl
      | pass => exact loaded ..
  · rfl

def Consistent {α} (z : Log α) : Prop :=
  match z.2 with
  | .deny _ => z.1.fetch = false
  | .pass _ => z.1.fetch = true

theorem collected (k s) : Consistent (collect k s) := by
  simp only [Consistent,collect,Rows.decision]
  cases (rows (s.splitOn "\n")).complete <;> rfl

theorem scanned (m x s k) : Consistent (headers m x s k) := by
  unfold headers
  (repeat' split) <;> first | exact collected .. | rfl

theorem full (p g c) : Consistent (plan p g c) := by
  unfold plan
  (repeat' split) <;> try rfl
  unfold load
  (repeat' split) <;> try rfl
  rename_i b x sec _ _ bs _
  have h := scanned c.input.memory x g.secrets sec
  simp only [Consistent] at h ⊢
  cases h' : (headers c.input.memory x g.secrets sec).2 <;> rw [h'] at h <;> exact h

theorem fetch_iff {p g c} : (plan p g c).1.fetch = true ↔ ∃ q, prepare p g c = .pass q := by
  have h := full p g c
  unfold Consistent at h
  rw [agrees] at h
  cases eq : prepare p g c <;> rw [eq] at h <;> simp [h]

end HttpShim
