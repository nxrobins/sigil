import HostEffects.Profiles
import CsvRead.Replay
import StreamLine.Guarantee
import FileWrite.Contract
import KeyValue.Contract
import HostSources.Claims
import HttpHost.Origin

namespace HostEffects
open Functional.Pilot (Layout)

structure Bundle where
  declarations : Bytes
  csv : CsvRead.Image
  line : Layout → StreamLine.Image
  write : FileWrite.Image
  store : KeyValue.Trio
  sources : HostSources.Bundle
  http : HttpHost.Suite

/-- Neither line layout may be substituted for the other. Each family
    keeps its own entry, operational assumptions and security obligations. -/
def check (b : Bundle) : Bool :=
  decide (b.declarations = profiles) &&
  CsvRead.check b.csv &&
  (decide ((b.line .normal).layout = .normal) && StreamLine.checked (b.line .normal)) &&
  (decide ((b.line .early).layout = .early) && StreamLine.checked (b.line .early)) &&
  FileWrite.check b.write && KeyValue.check b.store && HostSources.check b.sources &&
  HttpHost.check b.http

structure Valid (b : Bundle) : Prop where
  declared : b.declarations = profiles
  csv : CsvRead.check b.csv = true
  line : ∀ l, (b.line l).layout = l ∧ StreamLine.checked (b.line l) = true
  write : FileWrite.check b.write = true
  store : KeyValue.check b.store = true
  sources : HostSources.check b.sources = true
  http : HttpHost.check b.http = true

theorem valid {b} : check b = true ↔ Valid b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨d,c⟩,n⟩,e⟩,w⟩,k⟩,s⟩,h⟩
    exact ⟨d,c,fun l => by cases l; exact n; exact e,w,k,s,h⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.declared,h.csv⟩,h.line .normal⟩,h.line .early⟩,
      h.write⟩,h.store⟩,h.sources⟩,h.http⟩

def Laws (b : Bundle) : Family → Prop
  | .csv => ∃ d, b.csv = CsvRead.image d ∧ CsvRead.Meets d
  | .write => FileWrite.Meets b.write
  | .store => KeyValue.Meets b.store
  | .sources => HostSources.Meets b.sources ∧ HostSources.Required b.sources
  | .http => HttpHost.Meets b.http ∧ HttpHost.Required b.http ∧
      HttpHost.Origin b.http ∧ HttpHost.PrivateView b.http

theorem laws {b} (h : Valid b) (f) : Laws b f := by
  cases f with
  | csv => exact CsvRead.sound.mp h.csv
  | write => exact FileWrite.sound h.write
  | store => exact KeyValue.sound h.store
  | sources => exact ⟨HostSources.sound h.sources, HostSources.sufficient h.sources⟩
  | http => exact ⟨HttpHost.sound h.http,HttpHost.sufficient h.http,
      HttpHost.origin h.http,HttpHost.confidential h.http⟩

/-- Select a conditional model claim. This is not an execution decision.
    A wrong module, arity, unsupported name or absent proof yields none. -/
def lookup (b : Bundle) (moduleName name : String) (arity : Nat) : Option Family :=
  if check b ∧ moduleName = "ffi" then classify name arity else none

theorem lookup_sound {b m n k f} (h : lookup b m n k = some f) :
    m = "ffi" ∧ (⟨n,k,some f⟩ : Import) ∈ inventory ∧
    b.declarations = profiles ∧ descriptor f ≠ installed ∧ Laws b f := by
  unfold lookup at h
  split at h
  · rename_i ok
    have good := valid.mp ok.1
    exact ⟨ok.2,recognized h,good.declared,separate f,laws good f⟩
  · contradiction

theorem unsupported {b m n k} (no : ∀ f, (⟨n,k,some f⟩ : Import) ∉ inventory) :
    lookup b m n k = none := by
  cases h : lookup b m n k with
  | none => rfl
  | some f => exact False.elim (no f (lookup_sound h).2.1)

theorem lookup_complete {b} (ok : Valid b) :
    ∀ row ∈ inventory, lookup b "ffi" row.name row.arity = row.model := by
  simp only [lookup,valid.mpr ok,and_self,if_true]
  revert ok
  suffices (∀ row ∈ inventory, classify row.name row.arity = row.model) from fun _ => this
  decide +kernel

end HostEffects
