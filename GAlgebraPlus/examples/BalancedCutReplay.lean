import Lean.Data.Json
import GAlgebra.SatBalancedCuts

open GAlgebra.SatReadback

deriving instance Lean.FromJson for PortMoments.Step, BalancedCuts.Face, BalancedCuts.Link, BalancedCuts.Certificate

private structure Input where
  formula : Formula
  ones : Option (List Nat)
  steps : List PortMoments.Step
  geometry : Option BalancedCuts.Certificate
  deriving Lean.FromJson

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected a certificate path")
  for path in paths do
    let tree ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let v : Input ← IO.ofExcept (Lean.fromJson? tree)
    unless v.formula.all (fun c => c.length≤3) do throw (IO.userError "expected raw width at most three")
    let some yes := BalancedCuts.check? v.formula v.ones v.steps v.geometry |
      throw (IO.userError "certificate rejected")
    let label := if yes then "SAT" else "UNSAT"
    IO.println s!"{v.formula.length} raw clauses, {v.steps.length} implications: {label}"
