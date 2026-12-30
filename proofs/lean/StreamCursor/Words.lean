import StreamController.Controls
import StreamController.Transcript

namespace StreamCursor.Words
open StreamLine StreamBudget StreamController StreamController.Controls

/-- Exact pulse representation used by the private synthetic plan reader.
    A zero transfer limit has a syntax but fails at the protocol layer. -/
def triples : List Pulse → List Nat
  | [] => []
  | .issue n :: tail => 0 :: n :: 0 :: triples tail
  | .delay n :: tail => 1 :: n :: 0 :: triples tail
  | .transfer n k :: tail => 2 :: n :: k :: triples tail
  | .reply n true :: tail => 3 :: n :: 0 :: triples tail
  | .reply n false :: tail => 4 :: n :: 0 :: triples tail
  | .cancel :: tail => 5 :: 0 :: 0 :: triples tail

theorem triples_read (cs) : decode (triples cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | reply _ b => cases b <;> simp [triples,decode,ih]
    | _ => simp [triples,decode,ih]

theorem triples_write {ws cs} (h : decode ws = some cs) : triples cs = ws := by
  fun_induction decode ws generalizing cs
  all_goals try contradiction
  all_goals try exact (Option.some.inj h) ▸ rfl
  all_goals
    obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [triples]
    congr 1
    congr 1
    congr 1
    exact ‹∀ {cs}, decode _ = some cs → triples cs = _› ok

abbrev Plan := Policy × Nat × Bytes × List Pulse

def row (p : Policy) (b : Nat) (xs : Bytes) (cs : List Pulse) : List Nat :=
  p.input :: p.output :: p.readGrant.getD 0 :: p.writeGrant.getD 0 ::
    p.capacity :: b :: xs.length :: (xs.map UInt8.toNat ++ triples cs)

def parse (ws : List Nat) : Option Plan := do
  guard (ws.all (· < 2^64))
  let i::o::r::w::cap::b::n::data := ws | none
  let raw := data.take n
  guard (raw.length = n ∧ raw.all (· < 256))
  return (⟨i,o,grant r,grant w,cap⟩,b,raw.map Nat.toUInt8,← decode (data.drop n))

def numbers (line : String) := (line.splitOn "\t").mapM String.toNat?

theorem used (line : String) : fields line = (numbers line).bind parse := by
  rfl

theorem as_byte {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  change n % 256 = n
  exact Nat.mod_eq_of_lt h

theorem as_nat (x : UInt8) : x.toNat.toUInt8 = x := UInt8.ofNat_toNat

theorem ungrant (n) : (grant n).getD 0 = n := by
  cases n <;> rfl

theorem granted (i o r w cap) : Granted ⟨i,o,grant r,grant w,cap⟩ ↔
    i ≠ 0 ∧ o ≠ 0 ∧ i ≠ o ∧ i = r ∧ o = w ∧ 1 ≤ cap ∧ cap ≤ 4096 := by
  unfold Granted grant
  split <;> split <;> simp <;> omega

theorem write_back {ws p b xs cs} (ok : parse ws = some (p,b,xs,cs)) :
    ws = row p b xs cs ∧ p.readGrant ≠ some 0 ∧ p.writeGrant ≠ some 0 ∧
    ws.all (· < 2^64) = true := by
  unfold parse at ok
  by_cases fits : ws.all (· < 2^64) = true
  · simp only [fits,guard,if_true,pure,Bind.bind] at ok
    split at ok
    next i o r w cap fuel n data =>
      by_cases valid : (data.take n).length = n ∧ (data.take n).all (· < 256) = true
      · simp only [valid] at ok
        cases d : decode (data.drop n) with
        | none => simp [d] at ok
        | some cmds =>
          rw [d] at ok
          obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
          have back : ((data.take n).map Nat.toUInt8).map UInt8.toNat = data.take n := by
            rw [List.map_map]
            simpa only [List.map_id_fun,id_eq] using List.map_congr_left (l:=data.take n)
              (f:=UInt8.toNat ∘ Nat.toUInt8) (g:=id) (fun x hx =>
                as_byte (of_decide_eq_true ((List.all_eq_true.mp valid.2) x hx)))
          have nonzero : ∀ n, grant n ≠ some 0 := by intro z;cases z <;> simp [grant]
          exact ⟨by simp only [row,ungrant,List.length_map,valid.1,back,triples_write d,List.take_append_drop],nonzero _,nonzero _,fits⟩
      · simp only [if_neg valid] at ok; contradiction
    next => contradiction
  · simp only [guard,if_neg fits] at ok; contradiction

theorem restore {x : Option Nat} (h : x ≠ some 0) : grant (x.getD 0) = x := by
  cases x with
  | none => rfl
  | some n => cases n <;> simp_all [grant]

theorem read_back {p : Policy} {b xs cs}
    (r : p.readGrant ≠ some 0) (w : p.writeGrant ≠ some 0)
    (fits : (row p b xs cs).all (· < 2^64) = true) :
    parse (row p b xs cs) = some (p,b,xs,cs) := by
  have take : (xs.map UInt8.toNat ++ triples cs).take xs.length = xs.map UInt8.toNat := by
    simp
  have drop : (xs.map UInt8.toNat ++ triples cs).drop xs.length = triples cs := by
    simp
  have octets : (xs.map UInt8.toNat).all (· < 256) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true b.toNat_lt
  have back : (xs.map UInt8.toNat).map Nat.toUInt8 = xs := by
    clear fits take drop octets
    induction xs <;> simp_all only [List.map_nil,List.map_cons,as_nat]
  unfold parse
  simp only [fits,guard,if_true,pure,Bind.bind]
  simp [row,take,drop,back,octets,restore r,restore w,triples_read]

theorem exact_row {ws p b xs cs} :
    parse ws = some (p,b,xs,cs) ↔
    ws = row p b xs cs ∧ p.readGrant ≠ some 0 ∧ p.writeGrant ≠ some 0 ∧
    ws.all (· < 2^64) = true := by
  constructor
  · exact write_back
  · rintro ⟨rfl,r,w,l⟩; exact read_back r w l

theorem exact_fields {line p b xs cs} :
    fields line = some (p,b,xs,cs) ↔
    numbers line = some (row p b xs cs) ∧ p.readGrant ≠ some 0 ∧ p.writeGrant ≠ some 0 ∧
      (row p b xs cs).all (· < 2^64) = true := by
  rw [used,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ws,h,ok⟩
    obtain ⟨rfl,r,w,l⟩ := write_back ok
    exact ⟨h,r,w,l⟩
  · rintro ⟨h,r,w,l⟩
    exact ⟨_,h,read_back r w l⟩

/-- An independently selected numeric row is part of the claim.
    Never infer permissions or source provenance from a candidate answer. -/
def checkWords (i : Image) (e : Engine) (ws : List Nat) (t : Transcript) : Option Bytes := do
  let (p,b,xs,cs) ← parse ws
  readAnswer i e p b xs cs t

variable {i j : Image} {e f : Engine} {ws vs : List Nat} {t : Transcript} {ys zs : Bytes}

theorem bound (yes : checkWords i e ws t = some ys) :
    ∃ p b xs cs, parse ws = some (p,b,xs,cs) ∧
    ws = row p b xs cs ∧ verifyTranscript i e p b xs cs t = true ∧
    Granted p ∧ p.input ≠ 0 ∧ p.output ≠ 0 ∧
    ys = through xs ∧ ys = (view t.observed.record.report.log.events).written ∧
    (10 ∉ ys → t.observed.memory.rest = []) := by
  obtain ⟨⟨p,b,xs,cs⟩,ok,paid⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨back,r,w,_⟩ := write_back ok
  obtain ⟨v,a,out,last,no,_⟩ := publish paid
  exact ⟨p,b,xs,cs,ok,back,v,a,fun h => r (a.2.1.trans (congrArg some h)),
    fun h => w (a.2.2.1.trans (congrArg some h)),out,last,no⟩

theorem unique_row (a : checkWords i e ws t = some ys) (b : checkWords j f vs t = some zs) :
    i = j ∧ e = f ∧ ws = vs ∧ ys = zs := by
  obtain ⟨_,_,_,_,_,rfl,ok,_,_,_,rfl,_⟩ := bound a
  obtain ⟨_,_,_,_,_,rfl,yes,_,_,_,rfl,_⟩ := bound b
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := context ok yes
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_extension (a : checkWords i e ws t = some ys)
    {extra : List Nat} (nonempty : extra ≠ []) :
    checkWords i e (ws ++ extra) t = none := by
  cases h : checkWords i e (ws ++ extra) t with
  | none => rfl
  | some zs =>
    have same := (unique_row a h).2.2.1
    simp [nonempty] at same

end StreamCursor.Words
