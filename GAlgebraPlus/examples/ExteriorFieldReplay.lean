import Lean.Data.Json
import GAlgebra.SatExteriorFields

open GAlgebra.SatReadback

deriving instance Lean.FromJson for BalancedCuts.Face, ExteriorFields.Row, ExteriorFields.State,
  ExteriorFields.Certificate

private structure Input where
  formula : Formula
  ones : Option (List Nat)
  certificate : Option ExteriorFields.Certificate
  deriving Lean.FromJson

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected a certificate path")
  for path in paths do
    let tree ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let v : Input ← IO.ofExcept (Lean.fromJson? tree)
    unless v.formula.all (fun c => c.length≤3) do throw (IO.userError "expected raw width at most three")
    let some yes := ExteriorFields.check? v.formula v.ones v.certificate |
      throw (IO.userError "certificate rejected")
    let rows := v.certificate.map (fun c => c.rows.length) |>.getD 0
    IO.println s!"{v.formula.length} raw clauses, {rows} supported rows: {if yes then "SAT" else "UNSAT"}"
