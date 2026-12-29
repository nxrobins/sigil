import SourceCore.Parser
import TypedCore.Profile

/- A grammar independent of parser control flow. The indices carry the
   unconsumed lexical context (scope), source tokens and elaborated term.
   Only the grammar's constructors can justify the supported syntax. -/
namespace SourceCore
open TypedCore.Loop
open Functional.Wasm (Subject)

abbrev words (xs : List String) : Tokens := xs.map ascii

/-- An i64 expression in a sum (0), product (1), or atom position (2).
    There is no rule for right-nesting at the same precedence. -/
inductive Arithmetic (g : Scope) : Nat → Tokens → Expr → Prop
  | ptr {k} : Arithmetic g k [ascii g.sig.ptr] .ptr
  | len {k} : Arithmetic g k [ascii g.sig.len] .len
  | index {k} (live : g.index = true) : Arithmetic g k [ascii "i"] .index
  | byte {k} (live : g.byte = true) : Arithmetic g k [ascii "b"] .byte
  | lit {k} (n : Functional.Word) (fits : n.toNat < 2^63) :
      Arithmetic g k [ascii (toString n.toNat)] (.lit n)
  | plus {l r x y} (left : Arithmetic g 0 l x) (right : Arithmetic g 1 r y) :
      Arithmetic g 0 (l ++ [ascii "+"] ++ r) (.plus x y)
  | times {k l r x y} (prec : k ≤ 1)
      (left : Arithmetic g 1 l x) (right : Arithmetic g 2 r y) :
      Arithmetic g k (l ++ [ascii "*"] ++ r) (.times x y)

inductive Value (g : Scope) : Tokens → Operand → Prop
  | pure {ts e} (rhs : Arithmetic g 0 ts e) : Value g ts (.pure e)
  | load {ts e} (addr : Arithmetic g 0 ts e) :
      Value g (words ["load8","("] ++ ts ++ [ascii ")"]) (.load e)

/-- The only mutable place starts at zero. Branches bind no names in
    their continuation. A return ends its block. The implicit else arm
    and the read before a compound assignment are explicit here. -/
inductive Statements : Scope → Tokens → Block → Prop
  | empty {g} : Statements g [] .stop
  | ret {g ts e} (value : Arithmetic g 0 ts e) :
      Statements g ([ascii "return"] ++ ts ++ [ascii ";"]) (.ret e)
  | index {g ts k} (fresh : g.index = false)
      (tail : Statements {g with index := true} ts k) :
      Statements g (words ["let","mut","i","=","0",";"] ++ ts) (.bindIndex (.lit 0) k)
  | byte {g rhs e ts k} (fresh : g.byte = false) (value : Value g rhs e)
      (tail : Statements {g with byte := true} ts k) :
      Statements g (words ["let","b","="] ++ rhs ++ [ascii ";"] ++ ts) (.bindByte e k)
  | add {g rhs e ts k} (mutable : g.index = true) (value : Arithmetic g 0 rhs e)
      (tail : Statements g ts k) :
      Statements g (words ["i","+="] ++ rhs ++ [ascii ";"] ++ ts)
        (.assign (.plus .index e) k)
  | branch {g lhs rhs a b inside yes ts k} (left : Value g lhs a) (right : Arithmetic g 0 rhs b)
      (arm : Statements g inside yes) (tail : Statements g ts k) :
      Statements g ([ascii "if"] ++ lhs ++ [ascii "=="] ++ rhs ++ [ascii "{"] ++
        inside ++ [ascii "}"] ++ ts) (.branch a b yes .stop k)
  | loop {g lhs rhs a b inside body ts k} (left : Arithmetic g 0 lhs a)
      (right : Arithmetic g 0 rhs b) (iteration : Statements g inside body)
      (tail : Statements g ts k) :
      Statements g ([ascii "while"] ++ lhs ++ [ascii "<"] ++ rhs ++ [ascii "{"] ++
        inside ++ [ascii "}"] ++ ts) (.loop a b body k)

def preamble (sig : Signature) : Tokens :=
  words ["module","tool",";","pub","fn","tool_main","(",sig.ptr,":","i64",",",sig.len,
    ":","i64",")","->","i64"] ++
    (match sig with | .echo => words ["!","{","Alloc","}"] | .scan => []) ++ [ascii "{"]

def Derives (ts : Tokens) (p : UnitBody) : Prop :=
  p.body.returns = true ∧ ∃ body,
    ts = preamble p.sig ++ body ++ [ascii "}"] ∧ Statements {sig := p.sig} body p.body

/-- Build an explicit derivation before considering any observed source.
    Neither the parser nor T, D or the Wasm image supplies tokens. -/
def signature : Subject → Signature
  | .echo => .echo
  | .line _ => .scan

def unitFor (s : Subject) : UnitBody := ⟨signature s,program s⟩

private def packTokens (v : String) := words ["p","*","4294967296","+",v]
private def loadTokens := words ["load8","(","p","+","i",")"]
private def addTokens := words ["i","+=","1",";"]

def tokens : Subject → Tokens
  | .echo => preamble .echo ++
      words ["return","input_ptr","*","4294967296","+","input_len",";","}"]
  | .line l =>
    let iteration := match l with
      | .normal =>
        [ascii "if"] ++ loadTokens ++ words ["==","10","{","return"] ++
          packTokens "i" ++ words ["+","1",";","}"] ++ addTokens
      | .early =>
        words ["let","b","="] ++ loadTokens ++ [ascii ";"] ++ addTokens ++
          words ["if","b","==","10","{","return"] ++ packTokens "i" ++ words [";","}"]
    preamble .scan ++ words ["let","mut","i","=","0",";","while","i","<","n","{"] ++
      iteration ++ words ["}","return"] ++ packTokens "n" ++ words [";","}"]

theorem derives (s : Subject) : Derives (tokens s) (unitFor s) := by
  cases s with
  | echo =>
    refine ⟨rfl,_,?_,.ret (.plus (.times (by decide) .ptr (.lit 4294967296 (by decide))) .len)⟩
    rfl
  | line l =>
    cases l with
    | normal =>
      refine ⟨rfl,_,?_,.index rfl (.loop (.index rfl) .len
        (.branch (.load (.plus .ptr (.index rfl))) (.lit 10 (by decide))
          (.ret (.plus (.plus (.times (by decide) .ptr (.lit 4294967296 (by decide)))
            (.index rfl)) (.lit 1 (by decide)))) (.add rfl (.lit 1 (by decide)) .empty))
        (.ret (.plus (.times (by decide) .ptr (.lit 4294967296 (by decide))) .len)))⟩
      rfl
    | early =>
      refine ⟨rfl,_,?_,.index rfl (.loop (.index rfl) .len
        (.byte rfl (.load (.plus .ptr (.index rfl))) (.add rfl (.lit 1 (by decide))
          (.branch (.pure (.byte rfl)) (.lit 10 (by decide))
            (.ret (.plus (.times (by decide) .ptr (.lit 4294967296 (by decide)))
              (.index rfl))) .empty)))
        (.ret (.plus (.times (by decide) .ptr (.lit 4294967296 (by decide))) .len)))⟩
      rfl

theorem parses (s : Subject) : parse (tokens s) = some (unitFor s) := by
  cases s with
  | echo => decide +kernel
  | line l => cases l <;> decide +kernel

def acceptsText (s : Subject) (raw : Bytes) : Bool :=
  decide (lex raw = some (tokens s)) && decide (elaborate raw = some (unitFor s))

theorem accepts_iff (s : Subject) (raw : Bytes) :
    acceptsText s raw = true ↔ raw.length ≤ 4096 ∧ Spans raw (tokens s) := by
  rw [← lex_iff]
  simp only [acceptsText,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,by rw [elaborate,h]; exact parses s⟩⟩

theorem determined {s t raw} (a : acceptsText s raw = true) (b : acceptsText t raw = true) :
    s = t := by
  have same := unambiguous ((accepts_iff ..).mp a).2 ((accepts_iff ..).mp b).2
  have eq := Option.some.inj ((parses s).symm.trans ((congrArg parse same).trans (parses t)))
  cases s <;> cases t <;> simp [unitFor,signature] at eq ⊢
  rename_i l m
  cases l <;> cases m <;> first | rfl | contradiction

end SourceCore
