import FileWrite.Contract

namespace WriteShim
open FileWrite

/-- Model of the library's write_all boundary. No drop or ABI reply
    occurs inside it. A turn names a finite service deviation. -/
structure Transfer where
  status : Status
  events : List Event
  deriving Repr, DecidableEq

def Transfer.more (before : List Event) (t : Transfer) : Transfer :=
  ⟨t.status,before ++ t.events⟩

def writeAll (o : Object) (xs : Bytes) : List Turn → Transfer
  | [] => if xs = [] then ⟨.ok,[]⟩ else ⟨.ok,[.offer o xs,.commit o xs]⟩
  | t::ts =>
    if xs = [] then ⟨.ok,[]⟩ else
    match t with
    | .interrupted => (writeAll o xs ts).more [.offer o xs,.interrupted]
    | .zero => ⟨.zero,[.offer o xs,.zero]⟩
    | .failed => ⟨.writeIO,[.offer o xs,.failed]⟩
    | .quota k =>
      let n := min (k+1) xs.length
      (writeAll o (xs.drop n) ts).more [.offer o xs,.commit o (xs.take (k+1))]

def Transfer.finish (o : Object) (t : Transfer) : Answer :=
  ⟨t.events ++ [.drop o,.reply t.status.code],t.status⟩

theorem reassemble (o xs ts) : serve o xs ts = (writeAll o xs ts).finish o := by
  induction ts generalizing xs with
  | nil => rw [serve,writeAll]; split <;> rfl
  | cons turn ts ih =>
    rw [serve.eq_def,writeAll.eq_def]
    dsimp only
    split
    · rfl
    cases turn with
    | quota n =>
      simp only [List.length_take,ih,Transfer.more,Transfer.finish,prepend,
        List.cons_append,List.nil_append]
    | interrupted => simp only [ih]; rfl
    | zero | failed => rfl

theorem prior_drop (o xs ts) :
    let t := writeAll o xs ts
    run o (next xs) t.events = some (.closing t.status) := by
  have ok := conforms o xs ts
  rw [reassemble,Checks,Transfer.finish] at ok
  dsimp only at *
  rw [run_append] at ok
  obtain ⟨q,done,last⟩ := Option.bind_eq_some_iff.mp ok
  cases q <;> simp [FileWrite.run,step] at last
  rw [done,last.2]

end WriteShim
