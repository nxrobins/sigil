import HttpHost.Headers

namespace HttpHost
open KeyValue (Input Slice Bytes)

inductive Method where
  | get | post
  deriving DecidableEq, Repr

abbrev Grants := List (String × List Method)

def matchesHost (pat host : String) : Bool :=
  if pat.startsWith "*." then
    let suffix := (pat.drop 2).toString
    host == suffix || host.endsWith ("." ++ suffix)
  else if pat.startsWith "*" then pat == "*"
  else pat == host

def allowed (g : Grants) (host : String) (m : Method) :=
  g.any fun (pat,ms) => ms.contains m && matchesHost pat host

theorem same_grant {g h m} : allowed g h m = true ↔
    ∃ pair ∈ g, m ∈ pair.2 ∧ matchesHost pair.1 h = true := by simp [allowed]

/-- Trusted parser projections of the same canonical URL. The runtime
    compares a lower-cased ASCII host without the port. -/
structure Url where
  absolute : String
  scheme : String
  host : Option String
  deriving Repr, DecidableEq

structure Parser where
  parse : String → Option Url
  join : String → String → Option Url

structure Policy where
  net : Grants
  secrets : Secrets

def Authorized (g : Grants) (u : Url) (m : Method) :=
  (u.scheme = "http" ∨ u.scheme = "https") ∧
  ∃ h, u.host = some h ∧ allowed g h.toLower m = true

def validate (g : Grants) (m : Method) (malformed invalid : Int) :
    Option Url → Decision Url
  | none => .deny malformed
  | some u =>
    if u.scheme = "http" ∨ u.scheme = "https" then
      match u.host with
      | some h => if allowed g h.toLower m then .pass u else .deny (-403)
      | none => .deny invalid
    else .deny invalid

theorem validated {g m a b raw u} :
    validate g m a b raw = .pass u ↔ raw = some u ∧ Authorized g u m := by
  cases raw with
  | none => simp [validate]
  | some v =>
    rw [Option.some.injEq]
    simp only [validate]
    constructor
    · intro hs
      (repeat' split at hs) <;> try contradiction
      cases hs
      rename_i host hh yes b
      exact ⟨rfl,by assumption,host,by assumption,hh⟩
    · rintro ⟨rfl,ok,h,e,a⟩
      simp [ok,e,a]

inductive Kind where
  | get | post | hdrs | secret
  deriving Repr, DecidableEq

inductive Data where
  | get
  | post (body : Slice)
  | fields (body blob : Slice) (substitute : Bool)
  deriving Repr, DecidableEq

def Data.method : Data → Method
  | .get => .get
  | _ => .post

structure Call where
  input : Input
  url : Slice
  data : Data
  deriving Repr, DecidableEq

structure Request where
  url : Url
  method : Method
  body : Bytes
  fields : Fields
  deriving Repr, DecidableEq

def readText (m : Bytes) (cap : Nat) (x : Slice) : Decision String :=
  match FileWrite.copy m cap x with
  | .error f => .deny f.code
  | .ok bs => match utf bs with
    | none => .deny (-400)
    | some s => .pass s

def destination (p : Parser) (g : Grants) (c : Call) : Decision Url :=
  if c.input.exports then
    match readText c.input.memory FileWrite.pathCap c.url with
    | .deny e => .deny e
    | .pass u => validate g c.data.method (-400) (-400) (p.parse u)
  else .deny (-500)

def readFields (m : Bytes) (x : Slice) (s : Secrets) (useSecrets : Bool) : Decision Fields :=
  if x.len.toInt < 0 ∨ 8192 < x.len.toInt then .deny (-431)
  else
    match readText m 8192 x with
    | .deny e => .deny e
    | .pass blob => parseBlob s useSecrets blob

def payload (m : Bytes) (s : Secrets) : Data → Decision (Bytes × Fields)
  | .get => .pass ([],[])
  | .post b =>
    match FileWrite.copy m FileWrite.bodyCap b with
    | .error f => .deny f.code
    | .ok bytes => .pass (bytes,[])
  | .fields b x useSecrets =>
    match FileWrite.copy m FileWrite.bodyCap b with
    | .error f => .deny f.code
    | .ok bytes =>
      match readFields m x s useSecrets with
      | .deny e => .deny e
      | .pass fs => .pass (bytes,fs)

def prepare (p : Parser) (g : Policy) (c : Call) : Decision Request :=
  match destination p g.net c with
  | .deny e => .deny e
  | .pass u =>
    match payload c.input.memory g.secrets c.data with
    | .deny e => .deny e
    | .pass (bs,fs) => .pass ⟨u,c.data.method,bs,fs⟩

theorem preempt {p g c e} (h : destination p g.net c = .deny e) :
    prepare p g c = .deny e := by simp [prepare,h]

theorem prepared {p g c q} :
    prepare p g c = .pass q ↔
    destination p g.net c = .pass q.url ∧ q.method = c.data.method ∧
    payload c.input.memory g.secrets c.data = .pass (q.body,q.fields) := by
  cases q
  unfold prepare
  (repeat' split) <;> simp_all <;> grind

theorem read_ok {m n x text} (r : readText m n x = .pass text) :
    ∃ bs, FileWrite.copy m n x = .ok bs ∧ utf bs = some text := by
  unfold readText at r
  (repeat' split at r) <;> try contradiction
  cases r
  rename_i raw hr hu
  exact ⟨_,by assumption,hu⟩

theorem granted {p g c q} (h : prepare p g c = .pass q) :
    Authorized g.net q.url q.method ∧
    ∃ bs v, c.input.exports = true ∧
      FileWrite.copy c.input.memory FileWrite.pathCap c.url = .ok bs ∧
      utf bs = some v ∧ p.parse v = some q.url := by
  obtain ⟨d,m,_⟩ := prepared.mp h
  unfold destination at d
  (repeat' split at d) <;> try contradiction
  rename_i v hv
  obtain ⟨bs,cp,hb⟩ := read_ok hv
  obtain ⟨eq,a⟩ := validated.mp d
  exact ⟨m.symm ▸ a,bs,v,by assumption,cp,hb,eq⟩

theorem secret_request {p g i u b x q}
    (h : prepare p g ⟨i,u,.fields b x true⟩ = .pass q) :
    FileWrite.copy i.memory FileWrite.bodyCap b = .ok q.body ∧
    ∃ raw text out, FileWrite.copy i.memory 8192 x = .ok raw ∧
      utf raw = some text ∧ expand g.secrets text = .pass out ∧
      (∀ item ∈ out.uses, Granted g.secrets item) ∧
      parseFields (out.text.splitOn "\n") = .pass q.fields := by
  have eq := (prepared.mp h).2.2
  simp only [payload] at eq
  (repeat' split at eq) <;> try contradiction
  rename_i fs hfs
  cases eq
  unfold readFields at hfs
  (repeat' split at hfs) <;> try contradiction
  rename_i text ht
  obtain ⟨raw,hc,hu⟩ := read_ok ht
  obtain ⟨out,he,ha,hp⟩ := granted_fields hfs
  exact ⟨by assumption,raw,text,out,hc,hu,he,ha,hp⟩

end HttpHost
