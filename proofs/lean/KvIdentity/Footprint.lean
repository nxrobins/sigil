import KvIdentity.Isolation

namespace KvIdentity
open KeyValue

/-- Upper bounds, including the guest copies and possible typed hooks.
    Domain codes index the reviewed KV declaration, low bit is write. -/
inductive Use where
  | guestIn | guestOut | log | publishedIn | publishedOut | reads | tempIn | tempOut | writes
  deriving DecidableEq, Repr

def Use.code : Use → UInt8
  | .guestIn => 0
  | .guestOut => 1
  | .log => 3
  | .publishedIn => 4
  | .publishedOut => 5
  | .reads => 6
  | .tempIn => 8
  | .tempOut => 9
  | .writes => 10

def allowed (k : Kind) (u : Use) :=
  match domains[u.code.toNat / 2]? with
  | none => false
  | some (name,_) => (access k).any (fun (n,m) => n == name && (m == 2 || m == u.code % 2))

def touches : Act → List Use
  | .requestRead => [.publishedIn]
  | .readEnd .. => [.publishedIn,.guestIn]
  | .growTo _ | .bumpTo _ | .copyTo .. => [.guestIn,.guestOut]
  | .rename | .publish => [.tempIn,.tempOut,.publishedIn,.publishedOut]
  | .remove | .deleted => [.publishedIn,.publishedOut]
  | .openTemp | .truncate | .handle _ | .cleanup | .cleaned => [.tempIn,.tempOut]

def grantUse (k : Kind) : Use := if k = .get then .reads else .writes

def uses : Entry → List Use
  | .enter => [.log,.guestIn]
  | .grant i _ => [grantUse (which i.op)]
  | .action _ a => touches a
  | .reply .. => [.log]

def table : Octets :=
  [1,3] ++ [Kind.delete,.get,.put].flatMap fun k =>
    let us := [Use.guestIn,.guestOut,.log,.publishedIn,.publishedOut,.reads,.tempIn,
      .tempOut,.writes].filter (allowed k)
    us.length.toUInt8 :: us.map Use.code

theorem shape : table = [1,3,5,0,3,4,5,10,5,0,1,3,4,6,7,0,3,4,5,8,9,10] := by
  decide +kernel

theorem act_allowed (a : Act) : ∀ u ∈ touches a, allowed (method a) u = true := by
  cases a <;> simp only [method,touches] <;> decide +kernel

def kind : Method α → Kind
  | .get => .get
  | .put _ => .put
  | .delete => .delete

theorem agrees {c i} (h : decode c = .ok i) : which i.op = kind c.method := by
  have ok := (decoded.mp h).2.choose_spec.2.2.2
  unfold payload at ok
  cases hm : c.method <;> rw [hm] at ok <;> simp at ok
  · rw [← ok]; rfl
  · split at ok <;> simp at ok
    rw [← ok]; rfl
  · rw [← ok]; rfl

theorem declared {p c v db j} (sub : j <+: (run p c v db).journal) :
    ∀ e ∈ j, ∀ u ∈ uses e, allowed (kind c.method) u = true := by
  have basics (k : Kind) : allowed k .guestIn = true ∧ allowed k .log = true ∧
      allowed k (grantUse k) = true := by cases k <;> decide +kernel
  intro e mem u usage
  have full := sub.subset mem
  cases e with
  | enter =>
    simp [uses] at usage
    rcases usage with rfl | rfl
    · exact (basics _).2.1
    · exact (basics _).1
  | reply =>
    simp [uses] at usage
    subst u; exact (basics _).2.1
  | grant i dst =>
    have h : decode c = .ok i := by
      unfold run gate at full
      cases dec : decode c with
      | error f => simp [dec] at full
      | ok intent =>
        cases found : first intent.label (p.roots intent.op) <;>
          simp [dec,found,granted] at full <;> rw [full.1]
    simp [uses,agrees h] at usage
    subst u; exact (basics _).2.2
  | action s a =>
    unfold run at full
    split at full <;> simp [granted] at full
    rename_i i t decision
    rw [← agrees (selected_iff.mp decision).1,← service full.1]
    exact act_allowed _ _ usage

end KvIdentity
