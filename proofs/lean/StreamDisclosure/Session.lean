import StreamDisclosure.Dispatch
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

/-- Internal equality target. Only the more restricted report below can
    be selected by the caller policy. Events, arguments and input offsets
    remain in the coordinator. -/
structure Summary where
  reg : Reg
  wr : Nat
  sink : Bytes
  unused : List Pulse
  points : List (Nat × Reg)
  deriving DecidableEq, Repr

def erase (z : Session) : Summary :=
  ⟨z.pc,z.handles.wr,z.handles.output,z.unused,z.marks.map fun m => (m.wr,m.pc)⟩

theorem frozen {xs ys : Bytes} {r : Reg} {d f : Ports}
    (rel : Sync xs ys r d f) (cs) :
    erase (freeze r d cs) = erase (freeze r f cs) := by
  simp [erase,freeze,mark,rel.writer,rel.sink]

theorem before {xs ys : Bytes} {r : Reg} {d f : Ports} {a b : Session}
    (rel : Sync xs ys r d f) (eq : erase a = erase b) (x y ls rs) :
    erase (StreamCursor.prepend r d x ls a) = erase (StreamCursor.prepend r f y rs b) := by
  simp only [erase,Summary.mk.injEq] at eq
  simp only [erase,StreamCursor.prepend,List.map_cons,mark,rel.writer,eq.1,eq.2.1,eq.2.2.1,
    eq.2.2.2.1,eq.2.2.2.2]

theorem runs {i : Image} {xs ys : Bytes} {r : Reg} {d f : Ports}
    (v : checked i = true) (rel : Sync xs ys r d f) (e p cs) :
    erase (StreamCursor.execute (invoke i e) p xs r d cs) =
      erase (StreamCursor.execute (invoke i e) p ys r f cs) := by
  induction cs generalizing r d f with
  | nil => exact frozen rel []
  | cons c cs ih =>
    have pair := same_step v rel e p c
    cases l : dispatch (invoke i e) p (xs.drop d.rd) r c <;>
      cases h : dispatch (invoke i e) p (ys.drop f.rd) r c <;>
      rw [l,h] at pair
    · simp only [StreamCursor.execute,l,h]; exact frozen rel _
    · cases pair
    · cases pair
    cases pair with
    | move next =>
      simp only [StreamCursor.execute,l,h]
      exact before rel (ih next) _ _ _ _

theorem same_line {i : Image} {xs ys : Bytes}
    (v : checked i = true) (line : through xs = through ys) (e p b cs) :
    erase (session i e p b xs cs) = erase (session i e p b ys cs) :=
  runs (xs:=xs) (ys:=ys) (r:=opened p b) (d:={}) (f:={}) v ⟨rfl,rfl,fun _ => line⟩ e p cs

theorem gate_failure {p : Policy} (no : ¬gate p) (i e b xs cs) :
    session i e p b xs cs = freeze (.normal (.stop .denied),b) {} cs := by
  cases cs <;> simp [StreamCursor.session,opened,no,StreamCursor.execute,idle]

theorem any_prefix {i : Image} {xs ys : Bytes}
    (v : checked i = true) (line : through xs = through ys) (e p b) (cs : List Pulse) (n) :
    erase (session i e p b xs (cs.take n)) = erase (session i e p b ys (cs.take n)) :=
  same_line v line e p b _

end StreamDisclosure
