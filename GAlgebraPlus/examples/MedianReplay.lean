import Lean.Data.Json
import GAlgebra.SatMedianFrame

open GAlgebra.SatReadback

deriving instance Lean.FromJson for MedianFrame.Move
deriving instance Lean.FromJson for MedianFrame.Receipt

private structure Input where
  formula : Formula
  receipt : MedianFrame.Receipt
  deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected a receipt JSON path and optional --gate")
  unless rest.isEmpty || rest == ["--gate"] do throw (IO.userError "unexpected replay arguments")
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let data : Input ← IO.ofExcept (Lean.fromJson? raw)
  let f := data.formula
  unless f.all (fun row => row.length≤3) do throw (IO.userError "expected clauses of width at most three")
  let some b := MedianFrame.check? f data.receipt | throw (IO.userError "receipt rejected")
  IO.println (if b then "SAT" else "UNSAT")
  if rest == ["--gate"] then
    match SixTypes.front f WitnessSpan.decide? with
    | some k => IO.println s!"front {repr k}"
    | none => IO.println (if b then "IIIb" else "IVb")
