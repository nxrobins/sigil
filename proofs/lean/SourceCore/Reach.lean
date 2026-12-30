import Lean

/- Recompute axiom closure from the checked environment without relying
   on a per-import cache. Build reverse edges once, then start from every
   reachable axiom and visit every dependent, including constructor cycles. -/
namespace SourceAudit
open Lean

def closures (env : Environment) (roots allowed : Array Name) : IO String := do
  let mut reverse : Std.HashMap Name (Array Name) := {}
  let mut seen : Std.HashSet Name := {}
  let mut axioms := #[]
  let mut pending := roots.toList
  while let n :: rest := pending do
    pending := rest
    unless seen.contains n do
      seen := seen.insert n
      let some entry := env.checked.get.find? n | throw (IO.userError s!"missing {n}")
      if let .axiomInfo _ := entry then
        unless allowed.contains n do throw (IO.userError s!"unapproved axiom {n}")
        axioms := axioms.push n
      for dep in entry.getUsedConstantsAsSet do
        reverse := reverse.insert dep ((reverse.getD dep #[]).push n)
        pending := dep :: pending
  let mut byRoot : Std.HashMap Name (Array String) := {}
  for ax in axioms.qsort Name.lt do
    let mut todo := [ax]
    let mut visited : Std.HashSet Name := {}
    while let x :: xs := todo do
      todo := xs
      unless visited.contains x do
        visited := visited.insert x
        if roots.contains x then
          byRoot := byRoot.insert x ((byRoot.getD x #[]).push ax.toString)
        todo := (reverse.getD x #[]).toList ++ todo
  let mut lines := ""
  for n in roots.qsort Name.lt do
    lines := lines ++ (toJson (n.toString,byRoot.getD n #[])).compress ++ "\n"
  return lines

end SourceAudit
