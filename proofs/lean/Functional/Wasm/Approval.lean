import Functional.Wasm.Restart

namespace Functional.Wasm.Approval
open Catalogue Deployment Review

/-- The hashes and key are opaque bytes. The installed target, provider,
    controller domain, approved report and hashes of the actual worker,
    source and stable certificate must be supplied by the trusted binding. -/
abbrev Field := { bytes : List UInt8 // bytes.length = 32 }

structure Context where
  target : UInt8
  key : Field
  domain : Field
  report : Field
  worker : Field
  provider : Field
  name : Field
  source : Field
  certificate : Field

def put (x : Field) (tail : List UInt8) := x.val ++ tail

theorem put_length (x : Field) (tail) : (put x tail).length = 32 + tail.length := by
  simp [put,x.property]

theorem put_eq {x y : Field} {a b} : put x a = put y b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    have parts := List.append_inj h (x.property.trans y.property.symm)
    exact ⟨Subtype.ext parts.1,parts.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def message (t : Context) (p : Policy) (ds : List UInt8) :=
  [83,73,71,73,76,45,65,80,80,82,79,86,65,76,1,t.target] ++
  put t.key (put t.domain (put t.report (put t.worker (put t.provider
    (put t.name (put t.source (put t.certificate (Review.header p ++ ds))))))))

theorem message_length (t : Context) (p : Policy) {ds} (size : List.length ds = 160) :
    (message t p ds).length = 461 := by
  simp [message,put_length,header_length,size]

theorem unique {t u : Context} {p q : Policy} {ds es}
    (hp : p.Valid) (hq : q.Valid) (same : message t p ds = message u q es) :
    t = u ∧ p = q ∧ ds = es := by
  simp only [message,List.cons_append,List.nil_append,List.cons.injEq,
    true_and,put_eq] at same
  obtain ⟨a,b,c,d,e,f,g,h,i,last⟩ := same
  exact ⟨by cases t; cases u; simp_all,header_unique hp hq last⟩

/-- Operational assumption on a successfully checked signature. An
    independently approved release must have these exact message bytes.
    This models the boundary, leaving signature verification and provenance
    to the trusted implementation. No injectivity of any hash is asserted. -/
abbrev Allowed := Context → Policy → List UInt8 → Prop

def endorsed (allow : Allowed) (bytes : List UInt8) : Prop :=
  ∃ t p ds, Policy.Valid p ∧ ds.length = 160 ∧ allow t p ds ∧ message t p ds = bytes

theorem exact_endorsement (allow : Allowed) (t : Context) {r : Frozen} (valid : r.Valid) :
    endorsed allow (message t r.policy r.digests) ↔ allow t r.policy r.digests := by
  constructor
  · rintro ⟨u,q,es,hq,_,ok,same⟩
    obtain ⟨rfl,rfl,rfl⟩ := unique hq valid.1 same
    exact ok
  · exact fun ok => ⟨t,r.policy,r.digests,valid.1,valid.2,ok,rfl⟩

variable {α : Type}

def gate (allow : Allowed) (t : Context) (d : Publication α)
    (fresh : Option (Deployment.Snapshot α)) (a : Presented) (n b g : Nat) : Prop :=
  endorsed allow (message t d.frozen.policy d.frozen.digests) ∧ admits d fresh a n b g

theorem gate_iff {q : Deployment.State α} {last i d} {t : Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) (allow : Allowed) (fresh : Option (Deployment.Snapshot α))
    (a : Presented) (n b g : Nat) :
    gate allow t d fresh a n b g ↔
    allow t d.frozen.policy d.frozen.digests ∧
    (g = 0 ∧ n ≤ d.frozen.policy.limit ∧ sufficient d.frozen.policy.required n ≤ b ∧
      b ≤ d.frozen.policy.ceiling ∧ a = d.frozen.original) ∧ fresh = some d.held := by
  have live := Restart.reader path owns
  exact and_congr (exact_endorsement allow t live.valid.1) (live.gate fresh a n b g)

theorem aligned {q : Deployment.State α} {last i d} {t : Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) :
    ∃ s, contract s = d.frozen.policy.required ∧ Security.ModelSecurity s d.held.sections ∧
      ∀ allow f a (req : Wasm.Request) (xs : Array UInt8) b,
        gate allow t d f a xs.size b req.grantCount →
        select req d.held.sections.inner = some (body s) →
        allow t d.frozen.policy d.frozen.digests ∧ f = some d.held ∧
        a = d.frozen.original ∧ req.grantCount = 0 ∧ Completion s d.held.sections req xs b := by
  obtain ⟨s,c,security,calls⟩ := (Restart.reader path owns).calls
  refine ⟨s,c,security,?_⟩
  intro allow f a req xs b admitted chosen
  exact ⟨((gate_iff path owns allow f a _ _ _).mp admitted).1,
    calls f a req xs b admitted.2 chosen⟩

theorem nonempty {d : Publication α} {bytes fresh} {t : Context}
    (domain : 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256)
    (installed : install d bytes fresh) {last} (newer : last < generation d)
    {allow : Allowed} (intended : allow t d.frozen.policy d.frozen.digests) (i : Nat) :
    Restart.History (readBE t.domain.val) (.pending last) (.live d [i]) ∧
    ∀ n ≤ d.frozen.policy.limit, gate allow t d (some d.held)
      d.frozen.original n d.frozen.policy.ceiling 0 := by
  have valid := installed.2.1
  exact ⟨(Restart.next_owner domain newer installed i).1,fun n le =>
    ⟨(exact_endorsement allow t valid).mpr intended,whole_domain valid n le,
      installed.2.2.1.1,rfl⟩⟩

def ForImage (c : Contract) (w : Sections) : Prop :=
  Restart.Restartable c w ∧
  ∀ {β : Type} (d : Publication β) (t : Context),
    d.frozen.Valid → d.frozen.policy.required = c → d.held.sections = w →
    d.held.version = 9 → 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256 →
    ∀ last, last < generation d → ∀ allow : Allowed,
    allow t d.frozen.policy d.frozen.digests → ∀ i,
    (message t d.frozen.policy d.frozen.digests).length = 461 ∧
    Restart.History (readBE t.domain.val) (.pending last) (.live d [i]) ∧
    ∀ n ≤ d.frozen.policy.limit, gate allow t d (some d.held)
      d.frozen.original n d.frozen.policy.ceiling 0

theorem for_image {c : Contract} {w : Sections} (ok : matchesContract c w = true) :
    ForImage c w := by
  refine ⟨Restart.restartable ok,?_⟩
  intro β d t valid req same version domain last newer allow intended i
  have good : install d d.frozen.original.companion (some d.held) :=
    install_iff.mpr ⟨⟨valid,version,by rw [same,req]; exact ok⟩,rfl,rfl⟩
  exact ⟨message_length _ _ valid.2, nonempty domain good newer intended i⟩

end Functional.Wasm.Approval
