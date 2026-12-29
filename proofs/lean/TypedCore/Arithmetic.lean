import Functional.Pilot.Echo

/- A separate typed-core experiment. No runtime admission depends on it.
   Only a single return of a pure i64 expression is supported here. -/
namespace TypedCore
open Functional

abbrev Bytes := List UInt8

inductive Term where
  | ptr | len
  | lit (w : Word)
  | add (l r : Term)
  | mul (l r : Term)
deriving DecidableEq, Repr

def Term.eval (p n : Word) : Term → Word
  | .ptr => p
  | .len => n
  | .lit w => w
  | .add l r => l.eval p n + r.eval p n
  | .mul l r => l.eval p n * r.eval p n

-- Section 4 and 5 names, including their four-byte little-endian lengths.
def ptrName : Bytes := [9,0,0,0,105,110,112,117,116,95,112,116,114]
def lenName : Bytes := [9,0,0,0,105,110,112,117,116,95,108,101,110]
def header : Bytes := [1] ++ ptrName ++ lenName ++ [1,1,0,0,0,4]

def Term.encode : Term → Bytes
  | .ptr => [0,1] ++ ptrName
  | .len => [0,1] ++ lenName
  | .lit w => [0,0] ++ little w.toNat
  | .add l r => [0,2] ++ l.encode ++ r.encode
  | .mul l r => [0,3] ++ l.encode ++ r.encode

def readTerm : Nat → Bytes → Option (Term × Bytes)
  | 0, _ => none
  | _+1, 0::0::bs => do
    let [w] ← some (unpack (bs.take 8)) | none
    return (.lit (BitVec.ofNat 64 w), bs.drop 8)
  | _+1, 0::1::bs =>
    if bs.take 13 = ptrName then some (.ptr, bs.drop 13)
    else if bs.take 13 = lenName then some (.len, bs.drop 13)
    else none
  | k+1, 0::tag::bs => do
    guard (tag == 2 || tag == 3)
    let (l, tail) ← readTerm k bs
    let (r, rest) ← readTerm k tail
    return (if tag == 2 then .add l r else .mul l r, rest)
  | _, _ => none

/-- Check the typed encoding against the parser's own result. No inference
    of missing names, annotations or return flags from the AIR program. -/
def readBody (bs : Bytes) : Option Term := do
  guard (bs.length ≤ 65536)
  let (e, []) ← readTerm 64 (bs.drop header.length) | none
  guard (bs = header ++ e.encode)
  return e

abbrev Locals := Array (Option Term)

def start (width : Nat) : Locals :=
  #[some Term.ptr, some Term.len] ++ Array.replicate (width - 2) none

def value (xs : Locals) (i : Nat) := xs[i]?.join

def store (xs : Locals) (dst : Nat) (e : Term) : Option Locals :=
  if dst < 2 || dst ≥ xs.size then none else some (xs.setIfInBounds dst (some e))

def update (xs : Locals) : Op → Option Locals
  | .lit x w => store xs x (.lit w)
  | .add x y z => (value xs y).bind fun l => (value xs z).bind fun r => store xs x (.add l r)
  | .mul x y z => (value xs y).bind fun l => (value xs z).bind fun r => store xs x (.mul l r)
  | _ => none

def symbolic (ret : Nat) (xs : Locals) : List Op → Option Term
  | [] => value xs ret
  | op :: rest => (update xs op).bind fun ys => symbolic ret ys rest

def state (xs : Locals) (pc : Nat) (p n : Word) (mem : Store) (fuel : Nat) : State :=
  ⟨⟨0,pc,xs.map (Option.map (Term.eval p n))⟩,mem,fuel,[]⟩

theorem lookup (xs : Locals) (pc : Nat) (p n : Word) (m : Store) (f i : Nat) :
    (state xs pc p n m f).get i = (value xs i).map (Term.eval p n) := by
  simp only [State.get, state, Array.getElem?_map, value]
  cases xs[i]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem write {xs ys : Locals} {i : Nat} {e : Term} (h : store xs i e = some ys)
    (pc : Nat) (p n : Word) (m : Store) (f : Nat) :
    (state xs pc p n m f).put i (e.eval p n) = .next (state ys (pc+1) p n m f) := by
  unfold store at h
  split at h
  · contradiction
  · rename_i guard
    cases h
    simp [State.put, state, guard, Array.map_setIfInBounds]

theorem update_sound {xs ys : Locals} {op : Op} (h : update xs op = some ys)
    (pc : Nat) (p n : Word) (m : Store) (f : Nat) :
    exec (state xs pc p n m f) op = .next (state ys (pc+1) p n m f) := by
  cases op <;> simp only [update, Option.bind_eq_some_iff] at h
  all_goals first | contradiction | exact write h pc p n m f | skip
  all_goals
    obtain ⟨l,hl,r,hr,h⟩ := h
    simp only [exec, State.binary, lookup, hl, hr, Option.map_some]
    exact write h pc p n m f

theorem at_pc {prog : Program} {prefixOps tail : List Op} {op : Op}
    (h : prog.blocks = [prefixOps ++ op :: tail]) (xs : Locals)
    (p n : Word) (m : Store) (f : Nat) :
    step prog (state xs prefixOps.length p n m f) =
      exec (state xs prefixOps.length p n m f) op := by
  have he : fetch prog (state xs prefixOps.length p n m f).frame = some op := by
    simp [fetch, state, h]
  simp [step, he]

/-- Every instruction before the final return executes in order. An unknown
    source register or an invalid write prevents a certificate. -/
theorem block_sound {ret : Nat} {xs : Locals} {e : Term} {prog : Program}
    {prefixOps ops : List Op}
    (hb : prog.blocks = [prefixOps ++ (ops ++ [.ret ret])])
    (hs : symbolic ret xs ops = some e)
    (p n : Word) (m : Store) (f extra : Nat) :
    ∃ last, run prog (ops.length + 1 + extra) (state xs prefixOps.length p n m f) =
        .done (e.eval p n) last ∧ last.memory = m ∧ last.fuel = f ∧
        last.trace = [.returned (e.eval p n)] := by
  induction ops generalizing xs prefixOps with
  | nil =>
    change value xs ret = some e at hs
    simp only [List.nil_append] at hb
    rw [List.length_nil, Nat.add_comm 1 extra, run, at_pc hb]
    simp only [exec, lookup, hs, Option.map_some]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
  | cons op ops ih =>
    obtain ⟨ys, hu, ht⟩ := Option.bind_eq_some_iff.mp hs
    have next : prog.blocks = [(prefixOps ++ [op]) ++ (ops ++ [.ret ret])] := by
      simpa using hb
    rw [List.cons_append] at hb
    rw [List.length_cons, Nat.add_right_comm (ops.length + 1) 1 extra, run,
      at_pc hb, update_sound hu]
    simpa only [List.length_append, List.length_singleton] using ih next ht

theorem prefix_sound {ret : Nat} {xs : Locals} {e : Term} {prog : Program}
    {prefixOps ops : List Op}
    (hb : prog.blocks = [prefixOps ++ (ops ++ [.ret ret])])
    (hs : symbolic ret xs ops = some e)
    (p n : Word) (m : Store) (f k : Nat) (bound : k ≤ ops.length) :
    ∃ ys, run prog k (state xs prefixOps.length p n m f) =
      .next (state ys (prefixOps.length + k) p n m f) := by
  induction k generalizing xs prefixOps ops with
  | zero => exact ⟨xs,rfl⟩
  | succ k ih =>
    cases ops with
    | nil => simp at bound
    | cons op ops =>
      obtain ⟨ys, hu, ht⟩ := Option.bind_eq_some_iff.mp hs
      have next : prog.blocks = [(prefixOps ++ [op]) ++ (ops ++ [.ret ret])] := by
        simpa using hb
      rw [List.cons_append] at hb
      rw [run, at_pc hb, update_sound hu]
      simpa only [List.length_append, List.length_singleton, Nat.add_right_comm _ 1 k,
        Nat.add_assoc] using ih next ht (by simpa using bound)

/-- Twelve instructions before the return bound expansion of shared
    subexpressions to at most 8191 nodes. This is an experimental profile. -/
def check (typed desugared : Bytes) (air : ByteArray) : Option (Term × Program) := do
  let e ← readBody typed
  guard (desugared = typed)
  let prog ← decode air
  let [block] := prog.blocks | none
  let .ret ret :: revOps := block.reverse | none
  guard (revOps.length ≤ 12)
  guard (symbolic ret (start prog.types.length) revOps.reverse = some e)
  return (e, prog)

theorem checked {t d : Bytes} {a : ByteArray} {e : Term} {prog : Program}
    (ok : check t d a = some (e,prog)) :
    readBody t = some e ∧ d = t ∧ decode a = some prog ∧
    ∃ ops ret, prog.blocks = [ops ++ [.ret ret]] ∧ ops.length ≤ 12 ∧
      symbolic ret (start prog.types.length) ops = some e := by
  cases he : readBody t with
  | none => simp [check, he] at ok
  | some term =>
    by_cases hd : d = t
    · subst d
      cases hp : decode a with
      | none => simp [check, he, hp] at ok
      | some program =>
        simp [check, he, hp] at ok
        split at ok
        · split at ok
          · rename_i block hb _ ret revOps hr
            simp [guard] at ok
            split at ok
            case isFalse => contradiction
            rename_i bound
            split at ok
            case isFalse => contradiction
            rename_i result
            change some (term, program) = some (e, prog) at ok
            cases ok
            refine ⟨rfl,rfl,rfl,revOps.reverse,ret,?_,by simpa using bound,result⟩
            rw [hb, ← List.reverse_reverse block, hr, List.reverse_cons]
          · contradiction
        · contradiction
    · simp [check, he, hd, guard] at ok
      contradiction

theorem canonical {t : Bytes} {e : Term} (ok : readBody t = some e) :
    t.length ≤ 65536 ∧ t = header ++ e.encode := by
  unfold readBody at ok
  simp [guard] at ok
  split at ok
  case isFalse => contradiction
  rename_i bound
  refine ⟨bound,?_⟩
  cases h : readTerm 64 (t.drop header.length) with
  | none => rw [h] at ok; contradiction
  | some result =>
    obtain ⟨term, tail⟩ := result
    rw [h] at ok
    cases tail with
    | cons => contradiction
    | nil =>
      by_cases same : t = header ++ term.encode
      · subst t
        simp at ok
        rw [ok]
      · simp [same] at ok
        contradiction

theorem start_eq (prog : Program) (input : Array UInt8) (fuel : Nat) :
    state (start prog.types.length) 0 (BitVec.ofNat 64 base) (BitVec.ofNat 64 input.size)
      ⟨input⟩ fuel = initial prog input fuel := by
  simp [state, start, initial, Array.map_append, Array.map_replicate, Term.eval]

/-- Input-independent validation of the T, D and A0 sections. Every
    admitted expression terminates with its wrapping-word value, preserving
    bytes and all cooperative fuel. A word need not be a valid ABI result. -/
theorem sound {t d : Bytes} {a : ByteArray} {e : Term} {prog : Program}
    (ok : check t d a = some (e,prog)) :
    t.length ≤ 65536 ∧ t = header ++ e.encode ∧ readBody t = some e ∧ readBody d = some e ∧
    d = t ∧ decode a = some prog ∧ Functional.encode prog = a.data.toList ∧
    ∃ steps, 1 ≤ steps ∧ steps ≤ 13 ∧ ∀ input : Array UInt8, input.size ≤ 4096 →
      ∀ fuel extra : Nat,
        let v := e.eval (BitVec.ofNat 64 base) (BitVec.ofNat 64 input.size)
        (initial prog input fuel).validStart prog input fuel ∧
        (∀ k, k < steps → ∃ s, run prog k (initial prog input fuel) = .next s ∧
          s.frame.block = 0 ∧ s.frame.pc = k ∧ s.memory.bytes = input ∧
          s.fuel = fuel ∧ s.trace = []) ∧
        ∃ last, run prog (steps + extra) (initial prog input fuel) = .done v last ∧
          last.memory.bytes = input ∧ last.fuel = fuel ∧ last.trace = [.returned v] := by
  obtain ⟨ht, rfl, ha, ops, ret, hb, bound, hs⟩ := checked ok
  obtain ⟨hw, enc⟩ := decoder_sound ha
  obtain ⟨size,wire⟩ := canonical ht
  refine ⟨size,wire,ht,ht,rfl,ha,enc,ops.length + 1,by omega,by omega,?_⟩
  intro input len fuel extra
  refine ⟨valid_launch fuel hw len, ?_, ?_⟩
  · intro k hk
    obtain ⟨ys, prefixRun⟩ := prefix_sound (prefixOps := []) hb hs (BitVec.ofNat 64 base)
      (BitVec.ofNat 64 input.size) ⟨input⟩ fuel k (by omega)
    rw [List.length_nil, start_eq, Nat.zero_add] at prefixRun
    exact ⟨_,prefixRun,rfl,rfl,rfl,rfl,rfl⟩
  have runBlock := block_sound (prefixOps := []) hb hs (BitVec.ofNat 64 base)
    (BitVec.ofNat 64 input.size) ⟨input⟩ fuel extra
  rw [List.length_nil, start_eq] at runBlock
  obtain ⟨last, done, memory, cost, trace⟩ := runBlock
  exact ⟨last, done, by rw [memory], cost, trace⟩

def echoTerm : Term := .add (.mul .ptr (.lit 4294967296)) .len

theorem echo_output {t d : Bytes} {a : ByteArray} {prog : Program}
    (ok : check t d a = some (echoTerm,prog))
    (input : Array UInt8) (len : input.size ≤ 4096) (fuel : Nat) :
    ∃ steps, 1 ≤ steps ∧ steps ≤ 13 ∧ ∀ extra, ∃ last v,
      run prog (steps + extra) (initial prog input fuel) = .done v last ∧
      v.toNat = 1024 * 2^32 + input.size ∧ output last v = some input ∧
      last.memory.bytes = input ∧ last.fuel = fuel ∧ last.trace = [.returned v] := by
  obtain ⟨_,_,_,_,_,_,_,k,pos,bound,runs⟩ := sound ok
  refine ⟨k,pos,bound,?_⟩
  intro extra
  obtain ⟨last,hr,hm,hf,ht⟩ := (runs input len fuel extra).2.2
  refine ⟨last, Pilot.packed input.size, hr, Pilot.packed_exact _ len, ?_, hm, hf, ht⟩
  rw [Pilot.packed_output last input.size (by simp [hm]) len, hm, Array.extract_size]

set_option maxHeartbeats 1000000 in
/-- A closed kernel witness rules out a checker that always refuses. -/
theorem usable : check (header ++ echoTerm.encode) (header ++ echoTerm.encode)
    (Functional.encode Pilot.echo).toByteArray = some (echoTerm,Pilot.echo) := by
  decide +kernel

end TypedCore
