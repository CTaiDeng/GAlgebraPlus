import Lean.Data.Json
import GAlgebra.SatAffinePorts

open GAlgebra.SatReadback

deriving instance Lean.FromJson for PortMoments.Step

private structure Input where
  formula : Formula
  ones : Option (List Nat)
  steps : List PortMoments.Step
  laws : List AffinePorts.Law
  deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  let gate := args.head? == some "--gate"
  let paths := if gate then args.drop 1 else args
  if paths.isEmpty then throw (IO.userError "expected a certificate path")
  for path in paths do
    let tree ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let v : Input ← IO.ofExcept (Lean.fromJson? tree)
    unless v.formula.all (fun c => c.length≤3) do throw (IO.userError "expected raw width at most three")
    let some yes := AffinePorts.check? v.formula v.ones v.steps v.laws |
      throw (IO.userError "certificate rejected")
    let mut label := if yes then "SAT" else "UNSAT"
    if gate then
      match SixTypes.front v.formula WitnessSpan.decide? with
      | some k => label := label ++ " " ++ reprStr k
      | none => label := label ++ (if yes then " IIIb" else " IVb")
    IO.println s!"{v.formula.length} raw clauses, {v.steps.length} implications, {v.laws.length} parity rows: {label}"
