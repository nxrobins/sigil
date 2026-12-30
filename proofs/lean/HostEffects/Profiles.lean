import HttpHost.Image
import HostSources.Image
import KeyValue.Image

namespace HostEffects
open FileWrite (field)
abbrev Bytes := List UInt8

/-- Each operation is associated with exactly one proof family. External
    sessions of the line controller have no guest imports in this table. -/
inductive Family where
  | csv | write | store | sources | http
  deriving Repr, DecidableEq

structure Import where
  name : String
  arity : Nat
  model : Option Family
  deriving Repr, DecidableEq

def inventory : List Import :=
  [⟨"crypto_sha256",2,none⟩,⟨"crypto_sha512",2,none⟩,⟨"fs_list",2,none⟩,
   ⟨"fs_read",2,some .csv⟩,⟨"fs_write",4,some .write⟩,
   ⟨"http_get",2,some .http⟩,⟨"http_post",4,some .http⟩,
   ⟨"http_post_hdrs",6,some .http⟩,⟨"http_post_secret",6,some .http⟩,
   ⟨"kv_delete",4,some .store⟩,⟨"kv_get",4,some .store⟩,⟨"kv_put",6,some .store⟩,
   ⟨"random_bytes",1,some .sources⟩,⟨"time_now",0,some .sources⟩,⟨"z3_check",2,none⟩]

def classify (name : String) (arity : Nat) : Option Family :=
  (inventory.find? fun row => row.name == name && row.arity == arity).bind Import.model

theorem recognized {name n f} (h : classify name n = some f) :
    (⟨name,n,some f⟩ : Import) ∈ inventory := by
  unfold classify at h
  cases e : inventory.find? (fun row => row.name == name && row.arity == n) with
  | none => simp [e] at h
  | some row =>
    have member := List.mem_of_find?_eq_some e
    have matchesRow := List.find?_some e
    rcases row with ⟨k,m,result⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at matchesRow
    simp [e] at h
    simpa [matchesRow.1,matchesRow.2,h] using member

theorem partition :
    (inventory.map Import.name).Nodup ∧
    (inventory.filter (fun row => row.model.isSome)).length = 11 ∧
    (inventory.filter (fun row => row.model.isNone)).map Import.name =
      ["crypto_sha256","crypto_sha512","fs_list","z3_check"] := by decide +kernel

/-- Canonical bytes for this fixed revision and these small counts. -/
def head (name : String) (domains : UInt8) :=
  "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
  field name ++ [1,0,0,0,0,0,0,0,domains,0,0,0]

def installed : Bytes :=
  head "sigil-ephemeral-solver" 0 ++ [15,0,0,0] ++
  inventory.flatMap fun row => HostSources.opDecl row.name row.arity []

def csvDomains : List (String × UInt8 × UInt8) :=
  [("file-bytes",0,0),("guest",3,2),("handle",0,2),
   ("instrumentation",2,1),("namespace",0,2),("read-grants",0,0)]

def csvDescriptor : Bytes :=
  head "research-csv-read" 6 ++
  csvDomains.flatMap (fun (n,k,_) => field n ++ [k,0,1]) ++ [1,0,0,0] ++
  HostSources.opDecl "fs_read" 2 (csvDomains.map (fun (n,_,a) => (n,a)))

def descriptor : Family → Bytes
  | .csv => csvDescriptor
  | .write => FileWrite.descriptor
  | .store => KeyValue.descriptor
  | .sources => HostSources.descriptor
  | .http => HttpHost.descriptor

def profiles : Bytes :=
  installed ++ [Family.csv,.write,.store,.sources,.http].flatMap descriptor

theorem separate (family) : descriptor family ≠ installed := by
  cases family <;> decide +kernel

end HostEffects
