import CompilationIdentity.Raw

namespace CompilationIdentity
open Fallible
open Functional.Wasm (Bytes)
open ResultCarrier (Mask syntaxCodes)
open LambdaSigil.Combined

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

-- The two fixtures fix the name before compilation. Names are data,
-- never instructions to fetch files or to retry compilation.
def label : Order → String
  | .libraryFirst => "tool.sigil"
  | .toolFirst => "<inline>"

-- Exact host-v1 bytes. The driver also checks their SHA-256 against
-- the immutable host requirement at the end of the Wasm module.
def fixedHost : Bytes := ([
  [83,73,71,73,76,45,72,79,83,84,45,80,82,79,70,73,76,69,0,1,0,0,0,22],
  [0,0,0,115,105,103,105,108,45,101,112,104,101,109,101,114,97,108,45,115,111,108,118,101],
  [114,1,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,3,0,0,0,102,102,105],
  [13,0,0,0,99,114,121,112,116,111,95,115,104,97,50,53,54,1,2,0,0,0,0,1],
  [0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105,13,0,0,0,99],
  [114,121,112,116,111,95,115,104,97,53,49,50,1,2,0,0,0,0,1,0,1,1,0,0],
  [0,1,1,0,0,0,0,3,0,0,0,102,102,105,7,0,0,0,102,115,95,108,105,115],
  [116,1,2,0,0,0,0,1,0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0],
  [102,102,105,7,0,0,0,102,115,95,114,101,97,100,1,2,0,0,0,0,1,0,1,1],
  [0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105,8,0,0,0,102,115,95,119],
  [114,105,116,101,1,4,0,0,0,0,1,0,1,0,1,0,1,1,0,0,0,1,1,0],
  [0,0,0,3,0,0,0,102,102,105,8,0,0,0,104,116,116,112,95,103,101,116,1,2],
  [0,0,0,0,1,0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105],
  [9,0,0,0,104,116,116,112,95,112,111,115,116,1,4,0,0,0,0,1,0,1,0,1],
  [0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105,14,0,0,0,104],
  [116,116,112,95,112,111,115,116,95,104,100,114,115,1,6,0,0,0,0,1,0,1,0,1],
  [0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105,16],
  [0,0,0,104,116,116,112,95,112,111,115,116,95,115,101,99,114,101,116,1,6,0,0,0],
  [0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,0,3,0],
  [0,0,102,102,105,9,0,0,0,107,118,95,100,101,108,101,116,101,1,4,0,0,0,0],
  [1,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105],
  [6,0,0,0,107,118,95,103,101,116,1,4,0,0,0,0,1,0,1,0,1,0,1,1],
  [0,0,0,1,1,0,0,0,0,3,0,0,0,102,102,105,6,0,0,0,107,118,95,112],
  [117,116,1,6,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,1],
  [1,0,0,0,0,3,0,0,0,102,102,105,12,0,0,0,114,97,110,100,111,109,95,98],
  [121,116,101,115,1,1,0,0,0,0,1,1,0,0,0,1,1,0,0,0,0,3,0,0],
  [0,102,102,105,8,0,0,0,116,105,109,101,95,110,111,119,1,0,0,0,0,1,0,0],
  [0,1,1,0,0,0,0,3,0,0,0,102,102,105,8,0,0,0,122,51,95,99,104,101],
  [99,107,1,2,0,0,0,0,1,0,1,1,0,0,0,1,1,0,0,0,0]] : List Bytes).flatten

structure Policy where
  order : Order
  mask : Mask
  source : String
  library : String
  host : Bytes
  wire : Bytes
  certificate : String
  deriving DecidableEq

def graph (p : Policy) : List (String × String) :=
  let file := (label p.order,p.source)
  let lib := ("stdlib/sigil/result.sigil",p.library)
  match p.order with
  | .libraryFirst => [lib,file]
  | .toolFirst => [file,lib]

-- The v9 structural codes carry source distinctions that disappear in
-- the guest. A missing byte gets a sentinel outside the two legal codes.
def locations : Order → List Nat
  | .libraryFirst => [416,640,736,1248]
  | .toolFirst => [256,480,576,1088]

def syntaxAt (o) (wire : Bytes) :=
  (locations o).map fun i => (wire[i]?).map UInt8.toNat |>.getD 256

structure Snapshot where
  compiler : String
  sources : List (String × String)
  host : Bytes
  csir : Bytes
  certificate : String
  solver : Bool
  effects : List String
  owner : List Nat
  typed : List Nat
  desugared : List Nat
  stages : Rows
  inner : Bytes
  outer : Option Bytes
  entry : Nat
  deriving DecidableEq

-- The Rust probe separately runs the CLI predicates, reprojects v9,
-- compares real captures and derives the stable certificate. The checker
-- does not parse JSON or infer verification from a supplied solver bit.
def aligned (p : Policy) (r : Snapshot) : Prop :=
  r.sources = graph p ∧ r.host = p.host ∧ r.csir = p.wire ∧
  r.certificate = p.certificate ∧ r.solver = true ∧ r.effects = ["Alloc"] ∧
  r.outer = none ∧ r.entry = entryIndex p.order ∧ p.host = fixedHost

instance (p r) : Decidable (aligned p r) := by unfold aligned; infer_instance

def functionCheck (p : Policy) (r : Snapshot) :=
  ResultCarrier.accepts p.order p.mask r.compiler r.owner r.typed r.desugared
    (syntaxAt p.order r.csir) (syntaxCodes p.mask) r.stages r.inner
    (dependencies p.order .aligned)

def check (p : Policy) (saved fresh : Snapshot) :=
  decide (saved = fresh ∧ aligned p fresh) &&
    functionCheck p fresh && verify p.order fresh.host fresh.csir.toByteArray

theorem checked {p s r} :
    check p s r = true ↔
    ((s = r ∧ aligned p r) ∧ functionCheck p r = true) ∧
      verify p.order r.host r.csir.toByteArray = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]

theorem exact {p s r} (h : check p s r = true) :
    s = r ∧ aligned p r ∧ r.compiler = ResultCarrier.compiler ∧
    syntaxAt p.order r.csir = syntaxCodes p.mask ∧
    r.stages = image p.order .aligned ∧ r.inner = ResultWasm.encode p.order .aligned := by
  obtain ⟨⟨⟨eq,pol⟩,fn⟩,_⟩ := checked.mp h
  obtain ⟨⟨id,_,_,_,codes,_⟩,rows,guest,_⟩ := ResultCarrier.exact_subject.mp fn
  exact ⟨eq,pol,id,codes,rows,guest⟩

theorem graph_unique {p q : Policy} (same : graph p = graph q) :
    p.order = q.order ∧ p.source = q.source ∧ p.library = q.library := by
  cases p; cases q
  rename_i a _ _ _ _ _ _ b _ _ _ _ _ _
  cases a <;> cases b <;> simp_all [graph,label]

theorem unambiguous {p q s t r} (x : check p s r = true) (y : check q t r = true) :
    s = t ∧ p = q := by
  obtain ⟨a,⟨g,h,w,c,_⟩,_,m,_⟩ := exact x
  obtain ⟨b,⟨g',h',w',c',_⟩,_,n,_⟩ := exact y
  obtain ⟨ord,src,lib⟩ := graph_unique (g.symm.trans g')
  rw [ord] at m
  have masks := ResultCarrier.syntax_injective (m.symm.trans n)
  have hosts := h.symm.trans h'
  have wires := w.symm.trans w'
  have certs := c.symm.trans c'
  refine ⟨a.trans b.symm,?_⟩
  cases p; cases q
  simp_all only

theorem stale {p s r t} (h : check p s r = true) (change : t ≠ r) :
    check p s t = false :=
  Bool.eq_false_iff.mpr fun k => change ((exact k).1.symm.trans (exact h).1)

theorem distinct {p q s r t u} (x : check p s r = true) (y : check q t u = true)
    (same : r.csir = u.csir) : p.order = q.order ∧ p.mask = q.mask ∧ p.host = q.host := by
  obtain ⟨a,i,h⟩ := raw (checked.mp x).2
  obtain ⟨b,j,k⟩ := raw (checked.mp y).2
  rw [same] at h
  obtain ⟨_,_,host,ord⟩ := raw_unique h k
  have codes := (exact x).2.2.2.1
  rw [same,ord] at codes
  exact ⟨ord, ResultCarrier.syntax_injective (codes.symm.trans (exact y).2.2.2.1),
    (exact x).2.1.2.1.symm.trans (host.trans (exact y).2.1.2.1)⟩

-- The same subject supplies both raw relational results, a non-vacuous
-- entry for each, and the metered parser contract. There is no assumed
-- forward simulation from a raw instruction step to a guest step.
structure Joined (p : Policy) (s r : Snapshot) : Prop where
  fresh : s = r
  policy : aligned p r
  host : p.host = fixedHost
  imports : ∀ role i, i ∈ ResultWasm.calls (ResultWasm.program p.order .aligned role).code →
    i < 8 → i = 0 ∨ i = 4
  security : ∃ a b, Raw p.order p.host p.wire.toByteArray a b
  exportMatch : ((ResultWasm.exports p.order).filter (fun e => e.1 == "tool__tool_main")) =
    [("tool__tool_main",.func r.entry)]
  decoded : ResultWasm.decode p.order r.inner = some (ResultWasm.bodies p.order .aligned)
  translated : ResultCarrier.translate p.order p.mask r.typed = r.stages[0]? ∧
    ResultCarrier.translate p.order p.mask r.desugared = r.stages[1]?
  execution : ∀ xs : Input, xs.length ≤ 4096 → ∀ credit room,
    ResultCarrier.Result p.order p.mask r.stages xs credit room

theorem actual_root {p s r} (h : check p s r = true) :
    ∃ a b, Raw p.order p.host p.wire.toByteArray a b ∧
      ((a.roots.toList.filter fun x => x.role == 2).map
        fun x => (x.functionId, x.exportName)) = [(rootId p.order,"tool__tool_main")] ∧
      (ResultWasm.roles p.order)[(rootId p.order).toNat - 1]? = some .entry := by
  have safe := (checked.mp h).2
  obtain ⟨_,host,wire,_⟩ := (exact h).2.1
  rw [host,wire] at safe
  obtain ⟨a,b,z⟩ := raw safe
  exact ⟨a,b,z,by rw [z.declarations]; exact (selected p.order).1,(selected p.order).2.1⟩

theorem ordinary_refused {p : Policy} {s r : Snapshot} (prior : r.stages = image p.order .actual) :
    check p s r = false := by
  exact Bool.eq_false_iff.mpr fun h =>
    different p.order (prior.symm.trans (exact h).2.2.2.2.1)

theorem join {p s r} (h : check p s r = true) : Joined p s r := by
  obtain ⟨eq,pol,_,_,_,guest⟩ := exact h
  obtain ⟨⟨_,fn⟩,safe⟩ := checked.mp h
  obtain ⟨_,host,wire,_,_,_,_,idx,provider⟩ := (exact h).2.1
  rw [host,wire] at safe
  have tr := ResultCarrier.translated fn
  exact ⟨eq,pol,provider,fun _ _ => ResultWasm.imports_only,raw safe,idx.symm ▸ (selected p.order).2.2,
    by rw [guest]; exact (ResultWasm.roundtrip p.order .aligned).1,
    ⟨tr.1,tr.2.1⟩, ResultCarrier.contract fn⟩

end CompilationIdentity
