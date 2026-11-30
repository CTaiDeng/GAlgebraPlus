import PlusCLI.Store

open Lean System GAlgebra.Plus GAlgebraPlus

private def help := "gplus solve TASK [--rounds N] [--order N] [--basic] [--prior ID] [--proposal JSON]\n" ++
  "gplus verify TASK ID\n" ++ "gplus export TASK ID DIRECTORY\n" ++
  "All commands accept --store DIRECTORY. Run from the repository or package root."

private structure Args where
  store : Option FilePath := none
  options : SearchOptions := {}
  prior : Option String := none
  proposalFile : Option FilePath := none
  positions : List String := []

private def parseArgs (a : Args) : List String → Decode Args
  | [] => pure a
  | "--store" :: p :: xs => parseArgs {a with store := some p} xs
  | "--prior" :: p :: xs => parseArgs {a with prior := some p} xs
  | "--proposal" :: p :: xs => parseArgs {a with proposalFile := some p} xs
  | "--basic" :: xs => parseArgs {a with options.extend := false} xs
  | "--rounds" :: n :: xs => do
    let some v := n.toNat? | throw "rounds must be a natural number"
    parseArgs {a with options.rounds := v} xs
  | "--order" :: n :: xs => do
    let some v := n.toNat? | throw "order must be a positive integer"
    parseArgs {a with options.order := v} xs
  | x :: xs => do
    if x.startsWith "--" then throw s!"unknown or incomplete argument {x}"
    parseArgs {a with positions := a.positions ++ [x]} xs

private def defaultStore : IO FilePath := do
  let cwd ← IO.currentDir
  if ← (cwd / "GAlgebraPlus/lean-toolchain").pathExists then return cwd / "out/plus/certificates"
  if ← (cwd / "lean/GAlgebraPlus.lean").pathExists then return cwd / "../out/plus/certificates"
  throw (IO.userError "use --store outside the repository or package root")

private def dispatch (argv : List String) : IO Unit := do
  let args ← liftCheck (parseArgs {} argv)
  let store ← match args.store with | some s => pure s | none => defaultStore
  let result ← match args.positions with
    | ["solve",path] => do
      let parent ← args.prior.mapM (fun id => verifyStored store id)
      let proposal ← args.proposalFile.mapM (fun file => do
        liftCheck (fromJson? (← readJson file) : Except String (List String)))
      let v ← liftCheck (compute (← readJson path) {args.options with proposal} parent)
      persist store v
      pure v
    | ["verify",path,key] | ["export",path,key,_] => do
      if args.prior.isSome || args.proposalFile.isSome ||
          optionsJson args.options != optionsJson {} then throw (IO.userError "search options belong to solve")
      let v ← verifyStored store key (some (← readJson path))
      if let ["export",_,_,dest] := args.positions then exportProof v dest
      pure v
    | _ => throw (IO.userError help)
  IO.println (verdict result).compress

def main (argv : List String) : IO UInt32 := do
  if argv == ["--help"] || argv == ["-h"] then IO.println help; return 0
  try
    dispatch argv
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 2
