import WriteShim.Projection

namespace WriteShim

/-- Shared uses of the separate research declaration. Opening with
    creation and truncation is conservatively charged even on error. -/
inductive Use where
  | file | guest | handle | update | log | lookup | edit | grant
  deriving DecidableEq, Repr

def Use.code : Use → UInt8
  | .file => 1
  | .guest => 2
  | .handle => 4
  | .update => 5
  | .log => 7
  | .lookup => 8
  | .edit => 9
  | .grant => 10

def Use.permitted (u : Use) :=
  match FileWrite.domains[u.code.toNat / 2]? with
  | some (_,_,m) => m == 2 || m == u.code % 2
  | none => false

inductive Kind where
  | entry | parent | resolved | check | openUnix | truncate | refused
  | offer | commit | interrupted | zero | failed | drop | reply | exit
  | exports | arguments | string | bytes | grants
  | new | writable | create | overwrite | noFollow
  | freePath | freeParent | freeBuffer | freeName | externalEdit
  deriving DecidableEq, Repr

def kinds : List Kind :=
  [.entry,.parent,.resolved,.check,.openUnix,.truncate,.refused,
   .offer,.commit,.interrupted,.zero,.failed,.drop,.reply,.exit,
   .exports,.arguments,.string,.bytes,.grants,.new,.writable,.create,.overwrite,.noFollow,
   .freePath,.freeParent,.freeBuffer,.freeName,.externalEdit]

def Kind.uses : Kind → List Use
  | .entry | .exit => [.log]
  | .parent | .resolved => [.lookup]
  | .check | .grants => [.grant]
  | .openUnix => [.lookup,.edit,.file,.update]
  | .truncate => [.edit,.file,.update]
  | .offer | .commit => [.handle,.update,.file]
  | .interrupted | .zero | .failed | .drop => [.handle,.update]
  | .exports | .arguments | .string | .bytes => [.guest]
  | .externalEdit => [.edit]
  | .freePath | .freeParent | .freeBuffer | .freeName | .new | .writable | .create |
    .overwrite | .noFollow | .refused | .reply => []

def privateKind : Local → Kind
  | .exports => .exports
  | .arguments => .arguments
  | .string => .string
  | .bytes => .bytes
  | .grants => .grants
  | .new => .new
  | .writable => .writable
  | .create => .create
  | .truncate => .overwrite
  | .noFollow => .noFollow
  | .joined => .freePath
  | .parent => .freeParent
  | .buffer => .freeBuffer
  | .name => .freeName

def kind : Action → Kind
  | .model (.mediate .enter) => .entry
  | .model (.mediate (.parent _)) => .parent
  | .model (.mediate (.resolved _)) => .resolved
  | .model (.mediate (.check ..)) => .check
  | .model (.mediate (.openUnix _)) => .openUnix
  | .model (.truncate _) => .truncate
  | .model (.refused ..) => .refused
  | .model (.io (.offer ..)) => .offer
  | .model (.io (.commit ..)) => .commit
  | .model (.io .interrupted) => .interrupted
  | .model (.io .zero) => .zero
  | .model (.io .failed) => .failed
  | .model (.io (.drop _)) => .drop
  | .model (.io (.reply _)) => .reply
  | .exit .. => .exit
  | .inside op => privateKind op

def table : List UInt8 :=
  [1,30] ++ kinds.flatMap fun k => k.uses.length.toUInt8 :: k.uses.map Use.code

theorem inventory : kinds.Nodup ∧ kinds.length = 30 ∧
    ((kinds.flatMap Kind.uses).map Use.code).eraseDups = [7,8,10,9,1,5,4,2] := by decide +kernel

theorem declared (k : Kind) : k ∈ kinds ∧ ∀ u ∈ k.uses, u.permitted = true := by
  cases k <;> decide +kernel

theorem allowed (log : List Action) (a : Action) (_ : a ∈ log) :
    kind a ∈ kinds ∧ ∀ u ∈ (kind a).uses, u.permitted = true :=
  declared (kind a)

end WriteShim
