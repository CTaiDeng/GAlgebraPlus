import Lean.Data.Json
import GAlgebra.SatIntegerBox

open GAlgebra.SatReadback

deriving instance Lean.FromJson for IntegerBox.Site

private structure Receipt where
  formula : Formula
  ones : Option (List Nat)
  sites : List IntegerBox.Site
  keys : List Literal
  pairs : List Nat
  deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected a certificate")
  for path in args do
    let json ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile path)
    let r : Receipt ← IO.ofExcept <| Lean.fromJson? json
    unless r.formula.all (fun row => row.length≤3) do throw (IO.userError "invalid source width")
    if let some vs := r.ones then
      unless r.formula.all (evalClause (vs.contains ·)) do throw (IO.userError "original assignment rejected")
      IO.println s!"{r.formula.length} raw clauses: SAT"
    else
      unless IntegerBox.denies r.formula r.sites r.keys r.pairs do throw (IO.userError "source or triple multiplicity rejected")
      IO.println s!"{r.formula.length} raw clauses, {r.sites.length} locally verified exact-one rows: UNSAT"
