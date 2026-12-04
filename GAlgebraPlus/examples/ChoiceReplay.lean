import Lean.Data.Json
import GAlgebra.SatChoiceProjection

open GAlgebra.SatReadback

private structure Receipt where
  formula : Formula
  ones : Option (List Nat)
  steps : List (Clause × List Nat)
  deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected at least one certificate")
  for path in args do
    let json ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile path)
    let r : Receipt ← IO.ofExcept <| Lean.fromJson? json
    unless r.formula.all (fun c => c.length≤3) do throw (IO.userError "source width rejected")
    if let some vs := r.ones then
      unless r.formula.all (evalClause (vs.contains ·)) do throw (IO.userError "original word rejected")
      IO.println s!"{r.formula.length} raw clauses: SAT"
    else
      unless ChoiceProjection.proofCheck r.formula r.steps do throw (IO.userError "original-clause trace rejected")
      IO.println s!"{r.formula.length} raw clauses, {r.steps.length} checked consequences: UNSAT"
