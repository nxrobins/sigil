import StreamController.Boundary

namespace StreamCursor
open StreamLine StreamController

/-- Input is immutable. The two cursors are private to one run.
    The write cursor is an offset into a growable byte vector. -/
structure Ports where
  rd : Nat := 0
  wr : Nat := 0
  output : Bytes := []
  deriving DecidableEq, Repr

def Ports.memory (d : Ports) (source : Bytes) : Memory :=
  ⟨source.drop d.rd,d.output⟩

def Ports.valid (d : Ports) (source : Bytes) :=
  d.rd ≤ source.length ∧ d.wr = d.output.length

def Ports.put (d : Ports) (xs : Bytes) : Ports :=
  {d with
    wr := d.wr + xs.length
    output := d.output.take d.wr ++ xs ++ d.output.drop (d.wr + xs.length)}

def Ports.commit (d : Ports) : Event → Ports
  | .commit _ (.read ..) xs => {d with rd := d.rd + xs.length}
  | .commit _ (.write ..) xs => d.put xs
  | _ => d

def ports (es : List Event) := es.foldl Ports.commit {}

variable {d : Ports} {source : Bytes} {x : Event} {es : List Event}

theorem append_only (v : d.valid source) (xs) :
    d.put xs = ⟨d.rd,d.wr+xs.length,d.output ++ xs⟩ := by
  have last : d.output.drop (d.wr + xs.length) = [] :=
    List.drop_eq_nil_of_le (by rw [v.2];omega)
  unfold Ports.put
  rw [last,v.2];simp

theorem moved (v : d.valid source) (ok : Physical (d.memory source) x) :
    (d.commit x).valid source ∧
    (d.commit x).memory source = change (d.memory source) x := by
  cases x with
  | commit n op xs =>
    cases op with
    | read =>
      have bound := ok.1.length_le
      simp only [Ports.memory,List.length_drop] at bound
      have := v.1
      exact ⟨⟨by simp [Ports.commit]; omega,v.2⟩,by simp [Ports.commit,Ports.memory,change]⟩
    | write =>
      rw [Ports.commit,append_only v]
      exact ⟨⟨v.1,by simp [v.2]⟩,rfl⟩
    | _ => exact ⟨v,rfl⟩
  | _ => exact ⟨v,rfl⟩

theorem cursors (v : d.valid source) (ok : Faithful (d.memory source) es) :
    let z := es.foldl Ports.commit d
    z.valid source ∧ z.memory source = es.foldl change (d.memory source) := by
  induction es generalizing d with
  | nil => exact ⟨v,rfl⟩
  | cons x es ih =>
    obtain ⟨next,eq⟩ := moved v ok.1
    simp only [List.foldl_cons,←eq]
    exact ih next (eq.symm ▸ ok.2)

theorem positions (ok : Faithful {rest:=source} es) :
    (ports es).rd = (view es).received.length ∧
    (ports es).wr = (view es).written.length ∧
    source.take (ports es).rd = (view es).received ∧
    (ports es).output = (view es).written := by
  obtain ⟨v,eq⟩ := cursors (d:={}) (source:=source) ⟨Nat.zero_le _,rfl⟩ (es:=es) ok
  have m : Models source ((ports es).memory source) (view es) := by
    rw [ports,eq]
    exact transfer_log ok (first source)
  have h : (view es).received ++ source.drop (ports es).rd = source := m.1
  have len := congrArg List.length h
  simp only [List.length_append,List.length_drop] at len
  have room : (ports es).rd ≤ source.length := v.1
  have pos : (ports es).rd = (view es).received.length := by omega
  have out : (ports es).output = (view es).written := m.2.2.symm
  refine ⟨pos,v.2.trans (congrArg List.length out),?_,out⟩
  conv => lhs;arg 2;rw [←h]
  rw [pos,List.take_left]

end StreamCursor
