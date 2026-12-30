import HostSources.Image

namespace HostSources
open KeyValue (Input)
open FileWrite (Val Frame)

structure Machine where
  frame : Frame
  input : Input
  source : Generator
  services : List Service
  receipts : List Result

def start (p n : Int32) (i : Input) (g : Generator) (v : List Service) : Machine :=
  ⟨FileWrite.initialFrame p n,i,g,v,[]⟩

def stepGuest (m : Machine) (o : Op) : Option Machine :=
  match o with
  | .i n => some {m with frame := {m.frame with stack := .narrow (Int32.ofNat n) :: m.frame.stack}}
  | .get n => (FileWrite.op m.frame (.get n)).map fun f => {m with frame := f}
  | .set n => (FileWrite.op m.frame (.set n)).map fun f => {m with frame := f}
  | .ffi => do
    let .narrow n :: rest := m.frame.stack | none
    let s :: ss := m.services | none
    let y := draw m.source m.input s n
    return ⟨{m.frame with stack := .wide y.code :: rest},y.after,y.next,ss,m.receipts ++ [y]⟩
  | _ => none

def evaluate (m : Machine) : List Op → Option Machine
  | [] => some m
  | o :: os => (stepGuest m o).bind (evaluate · os)

structure Reply where
  history : List Result
  memory : Input
  source : Generator
  code : Int
  deriving Repr, DecidableEq

def runRandom (t : Tool) (p n : Int32) (i : Input) (g : Generator) (v : List Service) :
    Option Reply := do
  let m ← evaluate (start p n i g v) (code t)
  let [.wide raw] := m.frame.stack | none
  let [] := m.services | none
  return ⟨m.receipts,m.input,m.source,raw⟩

def answer (pre : List Result) (y : Result) : Reply := ⟨pre ++ [y],y.after,y.next,y.code⟩

theorem single (p n i g s) :
    runRandom .draw p n i g [s] = some (answer [] (draw g i s n)) := by rfl

theorem double (p n i g u v) :
    let first := draw g i u 1
    runRandom .next p n i g [u,v] =
      some (answer [first] (draw first.next first.after v n)) := by rfl

theorem first_advanced (x i s) :
    (draw (.fixed x) i s 1).next = .fixed (step x) := by rw [progressed]; rfl

theorem second {n} (ok : Allowed n) (x i u v p)
    (room : EnoughFor (draw (.fixed x) i u 1).after v.resource n.toInt.toNat) :
    let first := draw (.fixed x) i u 1
    ∃ y, runRandom .next p n i (.fixed x) [u,v] = some (answer [first] y) ∧
      Delivered first.after (seeded (step x) n.toInt.toNat) y ∧
      y.next = .fixed (advance (1 + count n.toInt.toNat) x) := by
  refine ⟨draw (.fixed (step x)) (draw (.fixed x) i u 1).after v n,?_,
    draw_fixed ok room _,?_⟩
  · rw [double,first_advanced]
  · rw [progressed,progress,if_pos (show 0 < n.toInt ∧ n.toInt ≤ cap from ok),(append_state ..).1]
    rfl

theorem two_live {n v xs} (ok : Allowed n) (i u p)
    (room : EnoughFor (draw .live i u 1).after v.resource n.toInt.toNat)
    (src : v.entropy = .data xs) (full : xs.length = n.toInt.toNat) :
    let first := draw .live i u 1
    ∃ y, runRandom .next p n i .live [u,v] = some (answer [first] y) ∧
      Delivered first.after xs y := by
  refine ⟨draw .live (draw .live i u 1).after v n,?_,draw_live ok room src full⟩
  rw [double,progressed]; rfl

theorem double_denied (p n i u v) :
    let d : Result := ⟨[.enter false,.reply (-403)],i,.denied,-403⟩
    runRandom .next p n i .denied [u,v] = some (answer [d] d) := by
  rw [double,denied]
  rfl

theorem late_length {n} (bad : ¬ Allowed n) (x i u v p) :
    let first := draw (.fixed x) i u 1
    runRandom .next p n i (.fixed x) [u,v] =
      some (answer [first] ⟨[.enter true,.reply (-400)],first.after,.fixed (step x),-400⟩) := by
  rw [double,first_advanced,invalid (by simp) bad]

end HostSources
