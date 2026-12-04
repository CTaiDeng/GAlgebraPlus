import Lean.Data.Json
import GAlgebra.SatPortMoments

open GAlgebra.SatReadback

deriving instance Lean.FromJson for PortMoments.Step

private structure Input where
  formula : Formula
  ones : Option (List Nat)
  steps : List PortMoments.Step
  deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  let gate := args.head? == some "--gate"
  let paths := if gate then args.drop 1 else args
  if paths.isEmpty then throw (IO.userError "expected a certificate path")
  for path in paths do
    let tree ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let entry : Input ← IO.ofExcept (Lean.fromJson? tree)
    unless entry.formula.all (fun c => c.length≤3) do throw (IO.userError "expected raw width at most three")
    let some yes := PortMoments.check? entry.formula entry.ones entry.steps |
      throw (IO.userError "certificate rejected")
    let mut label := if yes then "SAT" else "UNSAT"
    if gate then
      match SixTypes.front entry.formula WitnessSpan.decide? with
      | some k => label := label ++ " " ++ reprStr k
      | none => label := label ++ (if yes then " IIIb" else " IVb")
    IO.println s!"{entry.formula.length} raw clauses, {entry.steps.length} local implications: {label}"
