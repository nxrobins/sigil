import KeyValue.Publication
import KeyValue.Read

namespace KeyValue

/-- A local audit journal. Only the optional exit counters model the
    shim's exit instrumentation. No data here is a public diagnostic. -/
inductive Entry where
  | enter
  | grant (i : Intent) (s : Option Slot)
  | action (s : Slot) (event : Act)
  | reply (code : Int) (reportedBytes : Option Nat)
  deriving DecidableEq, Repr

abbrev Journal := List Entry

structure Receipt where
  journal : Journal
  code : Int
  deriving DecidableEq, Repr

def count (op : Op) (code : Int) : Option Nat :=
  if code < 0 then none
  else some (match op with
    | .get => code.toNat % word
    | .put bs => bs.length
    | .delete => 0)

def granted (i : Intent) (s : Slot) (res : Result) : Receipt :=
  ⟨[.enter,.grant i (some s)] ++ res.events.map (.action s) ++
    [.reply res.code (count i.op res.code)],res.code⟩

def run (p : Policy) (c : Call) (v : Service) (db : Store) : Receipt :=
  match gate p c with
  | .early f => ⟨[.enter,.reply f.code none], f.code⟩
  | .denied i => ⟨[.enter,.grant i none,.reply (-403) (some 0)],-403⟩
  | .selected i s => granted i s (perform c.input s v (db s) i.op)

def effects (j : Journal) : List (Slot × Act) :=
  j.filterMap fun e => match e with
  | .action s event => some (s,event)
  | _ => none

def atSlot (s : Slot) (j : Journal) : List Act :=
  (effects j).filterMap fun (k,e) => if k = s then some e else none

def observe (db : Store) (j : Journal) : Store :=
  fun s => applyCell (db s) (atSlot s j)

def guest (i : Input) (j : Journal) : Input := applyInput i ((effects j).map Prod.snd)

theorem projection (i s res) :
    effects (granted i s res).journal = res.events.map (fun e => (s,e)) := by
  simp [effects,granted,List.filterMap_map,Function.comp_def]

theorem earlier {j h : Journal} (p : j <+: h) : effects j <+: effects h := by
  obtain ⟨r,rfl⟩ := p
  exact ⟨effects r,(List.filterMap_append ..).symm⟩

theorem local_effect {j s a} (h : effects j = List.map (fun e => (s,e)) a)
    (db : Store) (i : Input) :
    observe db j = replace db s (applyCell (db s) a) ∧ guest i j = applyInput i a := by
  constructor
  · funext k
    by_cases eq : k = s
    · subst k
      simp [observe,atSlot,h,replace,List.filterMap_map,Function.comp_def]
    · have none : a.filterMap (fun _ => (Option.none : Option Act)) = [] := by
        clear h
        induction a <;> simp_all
      simp [observe,atSlot,h,replace,List.filterMap_map,Function.comp_def,eq,
        Ne.symm eq,none,applyCell]
  · simp [guest,h,Function.comp_def]

theorem silent {j h} (none : effects h = []) (cut : j <+: h) (db i) :
    effects j = [] ∧ observe db j = db ∧ guest i j = i := by
  have clean := earlier cut
  rw [none] at clean
  have e : effects j = [] := by simpa using clean
  exact ⟨e,by funext k; simp [observe,atSlot,e,applyCell],by simp [guest,e,applyInput]⟩

theorem denied {p c i} (d : gate p c = .denied i) (v db) :
    run p c v db = ⟨[.enter,.grant i none,.reply (-403) (some 0)],-403⟩ ∧
    ∀ j, j <+: (run p c v db).journal →
      effects j = [] ∧ observe db j = db ∧ guest c.input j = c.input := by
  rw [run,d]
  exact ⟨rfl,fun _ part => silent rfl part db c.input⟩

theorem complete {p c i s} (h : Permitted p c i s) (v db) :
    let res := perform c.input s v (db s) i.op
    let r := run p c v db
    r = granted i s res ∧
    observe db r.journal = replace db s (applyCell (db s) res.events) ∧
    guest c.input r.journal = applyInput c.input res.events := by
  rw [run,selected_iff.mpr h]
  exact ⟨rfl,local_effect (projection ..) ..⟩

end KeyValue
