import Lean.Data.Json
import GAlgebra.SatMajorityCells

open GAlgebra.SatReadback

deriving instance Lean.FromJson for BalancedCuts.Face, BalancedCuts.Link, BalancedCuts.Certificate
deriving instance Lean.FromJson for MajorityCells.Row, MajorityCells.Cover, MajorityCells.Cell

private structure Input where
  formula : Formula
  ones : Option (List Nat)
  groups : MajorityCells.Groups
  cells : List MajorityCells.Cell
  negative : Option BalancedCuts.Certificate
  deriving Lean.FromJson

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected a certificate path")
  for path in paths do
    let tree ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let v : Input ← IO.ofExcept (Lean.fromJson? tree)
    unless v.formula.all (fun c => c.length≤3) do throw (IO.userError "expected raw width at most three")
    let some yes := MajorityCells.check? v.formula v.ones v.groups v.cells v.negative |
      throw (IO.userError "certificate rejected")
    let label := if yes then "SAT" else "UNSAT"
    IO.println s!"{v.formula.length} raw clauses, {v.cells.length} majority cells: {label}"
