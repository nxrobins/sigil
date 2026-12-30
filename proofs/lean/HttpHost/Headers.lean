import KeyValue.Memory

namespace HttpHost
open KeyValue (Bytes)

inductive Decision (α : Type) where
  | deny (code : Int)
  | pass (v : α)
  deriving DecidableEq, Repr

abbrev Secrets := List (String × Bytes)
abbrev Fields := List (String × String)

def first (name : String) : Secrets → Option Bytes
  | [] => none
  | (k,v) :: xs => if k = name then some v else first name xs

theorem first_granted {k s v} (h : first k s = some v) :
    ∃ left right, s = left ++ (k,v) :: right ∧ ∀ x ∈ left, x.1 ≠ k := by
  induction s with
  | nil => contradiction
  | cons a xs ih =>
    rcases a with ⟨n,w⟩
    by_cases e : n = k
    · subst n
      simp [first] at h
      subst w
      exact ⟨[],xs,rfl,by simp⟩
    · obtain ⟨l,r,eq,ok⟩ := ih (by simpa [first,e] using h)
      exact ⟨(n,w)::l,r,by simp [eq],by simp [e]; exact fun a b h => ok (a,b) h⟩

def utf (raw : Bytes) := String.fromUTF8? (ByteArray.mk raw.toArray)

/-- Private substitution result. Nothing here belongs to a diagnostic.
    The scanner consumes only the original input. The name accumulator
    and text accumulator are reversed. A value is never scanned again. -/
structure Expansion where
  text : String
  uses : List (String × String)
  deriving DecidableEq, Repr

def scan (s : Secrets) : Nat → List Char → Option (List Char) →
    List Char → Decision Expansion
  | 0 => fun _ _ _ => .deny (-400)
  | n+1 => fun acc key xs => match xs with
  | [] => match key with
    | some _ => .deny (-400)
    | none => .pass ⟨String.ofList acc.reverse,[]⟩
  | c :: cs =>
    match key with
    | none =>
      match c,cs with
      | '{','{'::'s'::'e'::'c'::'r'::'e'::'t'::':'::rest => scan s n acc (some []) rest
      | _,_ => scan s n (c::acc) none cs
    | some k =>
      match c,cs with
      | '}','}'::rest =>
        let name := String.ofList k.reverse
        match first name s with
        | none => .deny (-403)
        | some raw =>
          match utf raw with
          | none => .deny (-500)
          | some value =>
            match scan s n (value.toList.reverse ++ acc) none rest with
            | .deny e => .deny e
            | .pass out => .pass {out with uses := (name,value) :: out.uses}
      | _,_ => scan s n acc (some (c::k)) cs

def expand (s : Secrets) (blob : String) := scan s (blob.toList.length + 1) [] none blob.toList

def Granted (s : Secrets) (x : String × String) :=
  ∃ raw, first x.1 s = some raw ∧ utf raw = some x.2

theorem scan_granted {s n acc key xs y} (h : scan s n acc key xs = .pass y) :
    ∀ x ∈ y.uses, Granted s x := by
  induction n generalizing acc key xs y with
  | zero => contradiction
  | succ n ih =>
    simp only [scan] at h
    (repeat' split at h) <;> first
      | contradiction
      | exact ih h
      | (cases h; simp only [List.not_mem_nil,false_implies,implies_true]; done)
      | (rename_i eq; cases h
         simp only [List.mem_cons]
         rintro x (rfl|hx)
         · rename_i x0 r ha x1 w hb x2 out
           exact ⟨r,ha,hb⟩
         · exact ih eq _ hx)

/-- Unicode White_Space for Rust str::trim, including CR in CRLF. -/
def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32,133,160,5760,8232,8233,8239,8287,12288].contains n

def trim (s : String) := String.ofList
  (((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse)

def parseFields : List String → Decision Fields
  | [] => .pass []
  | line :: rest =>
    let t := trim line
    if t = "" then parseFields rest
    else
      match t.splitOn ":" with
      | name :: v :: vs =>
        match parseFields rest with
        | .deny e => .deny e
        | .pass fs => .pass ((trim name,trim (String.intercalate ":" (v::vs))) :: fs)
      | _ => .deny (-400)

def parseBlob (s : Secrets) (substitute : Bool) (blob : String) : Decision Fields :=
  if substitute then
    match expand s blob with
    | .deny e => .deny e
    | .pass out => parseFields (out.text.splitOn "\n")
  else parseFields (blob.splitOn "\n")

theorem granted_fields {s blob fs} (h : parseBlob s true blob = .pass fs) :
    ∃ out, expand s blob = .pass out ∧ (∀ x ∈ out.uses, Granted s x) ∧
      parseFields (out.text.splitOn "\n") = .pass fs := by
  simp only [parseBlob, if_true] at h
  split at h
  · contradiction
  · rename_i out eq
    exact ⟨out,eq,scan_granted eq,h⟩

theorem plain (s t blob) : parseBlob s false blob = parseBlob t false blob := rfl

end HttpHost
