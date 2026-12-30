import SourceShim.Transfer

namespace SourceShim
open HostSources
open KeyValue (Input Resource)

/-- Values for the basic blocks, including the intermediate generator
    and memory after output. The initial state is supplied separately. -/
structure Plan where
  route : Route
  next : Generator
  after : Input
  code : Int
  n : Nat := 0
  filled : Nat := 0
  writes : List Action := []
  deriving Repr

def dispatch (seed : Bool) : Stop → Route
  | .missing => if seed then .fixedMissing else .liveMissing
  | .error => if seed then .fixedError else .liveError
  | .delivered => if seed then .fixedDone else .liveDone

def placed (seed : Bool) (g : Generator) (n : Nat) (t : Transfer) : Plan :=
  ⟨dispatch seed t.stop,g,t.after,t.code,n,0,t.effects⟩

def offered (i : Input) (n : Nat) (s : Service) : Plan :=
  match s.entropy with
  | .error k => ⟨.failed,.live,i,-500,n,min k n,[]⟩
  | .data xs =>
    if xs.length = n then placed false .live n (store i s.resource xs)
    else ⟨.failed,.live,i,-500,n,min xs.length n,[]⟩

def generate (g : Generator) (i : Input) (s : Service) (n : Nat) : Plan :=
  match g with
  | .denied => ⟨.deniedDraw,g,i,-403,0,0,[]⟩
  | .live => offered i n s
  | .fixed seed =>
    let z := fill (count n) seed n
    placed true (.fixed z.1) n (store i s.resource z.2)

def predict (g : Generator) (i : Input) (s : Service) (arg : Int32) : Plan :=
  if g = .denied then ⟨.deniedDraw,g,i,-403,0,0,[]⟩
  else if arg.toInt ≤ 0 then
    ⟨if (cached g).isSome then .fixedLow else .liveLow,g,i,-400,0,0,[]⟩
  else if arg.toInt > cap then
    ⟨if (cached g).isSome then .fixedHigh else .liveHigh,g,i,-400,0,0,[]⟩
  else generate g i s arg.toInt.toNat

def effect (d : Plan) : Tag → List Action
  | .entry => [.enter (test d.route .allowed)]
  | .fill => [.words (count d.n)]
  | .request => [.request d.n]
  | .response => if d.route = .failed then [.failed d.filled] else [.received d.n]
  | .exports => [.lookup]
  | .output => d.writes
  | .exitSite => [.exit d.code d.n]
  | .returned => [.reply d.code]
  | _ => []

def Plan.log (d : Plan) (vs : List Visit) := (tags vs).flatMap (effect d)

def interpret (d : Plan) (ts : List Tag) : Result :=
  ⟨ts.flatMap (effect d),d.after,d.next,d.code⟩

def Summary (d : Plan) (y : Result) :=
  d.route.clock = false ∧ interpret d (sequence d.route) = y

theorem delivery (i r bs) (h : bs.length ≤ KeyValue.valueCap) (g seed) :
    let n := bs.length
    let actions := if seed then [Action.words (count n)] else [.request n,.received n]
    Summary (placed seed g n (store i r bs))
      (record (.enter true :: actions) (deliver g i r bs)) := by
  rw [←store_exact _ _ _ _ h]
  have missing : (store i r bs).stop = .missing → (store i r bs).effects = [] := by
    simp only [store]
    split
    · exact fun _ => rfl
    split
    · intro e; cases e
    split
    · intro e; cases e
    split <;> intro e <;> cases e
  generalize store i r bs = t at *
  rcases t with ⟨stop,es,m,c⟩
  cases stop <;> cases seed
  all_goals try (have he : es = [] := missing rfl; subst es)
  all_goals refine ⟨rfl,?_⟩
  all_goals simp [placed,dispatch,interpret,sequence,draws,outputSites,effect,test,
    Transfer.out,record,List.append_assoc]

end SourceShim
