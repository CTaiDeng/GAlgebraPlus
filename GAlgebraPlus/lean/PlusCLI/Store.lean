import PlusCLI.Codec
import GAlgebra.PlusTheory

namespace GAlgebraPlus
open Lean GAlgebra GAlgebra.Plus System

def liftCheck (a : Except String α) : IO α := IO.ofExcept a

def readJson (path : FilePath) : IO Json := do
  liftCheck (Json.parse (← IO.FS.readFile path))

private def validId (id : String) : Bool :=
  id.length == 64 && id.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

structure Verified where
  id : String
  task : Task
  chart : Chart
  result : Result
  record : Json

def compute (raw : Json) (opts : SearchOptions) (parent : Option Verified) : Decode Verified := do
  let task ← parseTask raw
  let chart ← task.chart
  require (parent.all (fun p => p.task.kind == task.kind && p.result.status == .accepted))
    "a verified accepted parent of the same task kind is required"
  let r ← search chart opts (parent.map (·.result))
  require (reverseReplay chart r &&
    (chart.endpoint.accepts r.weights == (r.status == .accepted))) "endpoint or reverse trace failed"
  if r.status == .accepted then require (checkedHit task chart r) "typed TPH hit failed"
  let record := certificate raw chart opts r (parent.map (·.id))
  return ⟨digest record,task,chart,r,record⟩

private def loadObject (store : FilePath) (key : String) : IO Json := do
  unless validId key do throw (IO.userError "invalid SHA-256 identifier")
  let record ← readJson (store / (key ++ ".json"))
  unless digest record == key do throw (IO.userError s!"certificate digest mismatch at {key}")
  return record

/-- Check predecessors before re-executing a descendant. Each edge is bound to exactly one hash. -/
def verifyStored (store : FilePath) (key : String) (expected : Option Json := none) : IO Verified := do
  let mut chain : List (String × Json) := []
  let mut cursor := key
  repeat
    if chain.any (·.1 == cursor) then throw (IO.userError "cyclic certificate")
    let record ← loadObject store cursor
    if chain.isEmpty && expected.any (· != record.getObjValD "task") then
      throw (IO.userError "input identity mismatch")
    chain := (cursor,record) :: chain
    match ← liftCheck (record.getObjValAs? (List String) "parents") with
    | [] => break
    | [p] => cursor := p
    | _ => throw (IO.userError "invalid parent count")
  let mut parent := none
  for (id,record) in chain do
    let raw ← liftCheck (record.getObjVal? "task")
    let opts ← liftCheck (record.getObjVal? "options" >>= parseOptions)
    let actual ← liftCheck (compute raw opts parent)
    unless actual.id == id && actual.record == record do
      throw (IO.userError s!"trace, credit, chart or parent replay failed at {id}")
    parent := some actual
  let some result := parent | throw (IO.userError "empty certificate chain")
  return result

def persist (store : FilePath) (v : Verified) : IO Unit := do
  IO.FS.createDirAll store
  let dest := store / (v.id ++ ".json")
  if ← dest.pathExists then
    discard <| loadObject store v.id
    return
  let temp := store / s!".{v.id}-{← IO.Process.getPID}-{← IO.monoNanosNow}.tmp"
  let write : IO Unit := do
    let handle ← IO.FS.Handle.mk temp .writeNew
    handle.putStr (v.record.compress ++ "\n")
    handle.flush
  let publish : IO Unit := do
    try
      IO.FS.rename temp dest
    catch err =>
      if !(← dest.pathExists) then throw err
      discard <| loadObject store v.id
  try
    write
    publish
  finally
    if ← temp.pathExists then IO.FS.removeFile temp

def verdict (v : Verified) : Json :=
  let r := v.result
  Json.mkObj [("certificate",toJson v.id),("status",toJson (statusName r.status)),
    ("decision_scope",toJson (if !r.failedGuards.isEmpty then "supplied-side-conditions"
      else if r.status == .excluded then "old-column-span" else "typed-chart")),
    ("grade",toJson (if r.status == .accepted then "H4" else if r.trace.isEmpty then "H0" else "H1")),
    ("rounds",toJson r.trace.length),("rule",v.record.getObjValD "rule"),("scope",toJson v.chart.claim)]

private def argument [Repr α] (x : α) := "(" ++ (reprStr x).replace "\n" " " ++ ")"

private def taskTerm (t : Task) : String := String.intercalate " " <|
  match t with
  | .spectral r f d m => [".spectral",argument r,argument f,argument d,argument m]
  | .packets s b k js => [".packets",argument s,argument b,argument k,argument js]
  | .prime rel => [".prime",argument rel]
  | .poloidal a b => [".poloidal",argument a,argument b]
  | .period p => [".period",argument p]
  | .kinetic bg kin a b k => [".kinetic",argument bg,argument kin,argument a,argument b,argument k]
  | .restart e a b l c p => [".restart",argument e,argument a,argument b,argument l,argument c,argument p]

/-- The exported term binds the original mathematical input as well as its witness. -/
def exportProof (v : Verified) (dir : FilePath) : IO Unit := do
  unless v.result.status == .accepted do throw (IO.userError "an accepted certificate is required")
  IO.FS.createDirAll dir
  let code := String.intercalate "\n" [
    "import GAlgebraPlus", "open GAlgebra GAlgebra.Plus", "", s!"-- SHA-256 {v.id}",
    "set_option maxRecDepth 100000", "set_option maxHeartbeats 16000000",
    "def actualTask : Task := " ++ taskTerm v.task,
    "def witness : Vec := " ++ reprStr v.result.weights, "",
    "theorem endpoint_verified : taskAccepts actualTask witness = true := by decide +kernel",
    "theorem typed_hit : taskHit actualTask witness = true := by decide +kernel",
    "theorem actual_readout : ∃ c, actualTask.chart = .ok c ∧ EndpointSpec c.endpoint witness :=",
    "  (task_accepts_iff actualTask witness).mp endpoint_verified", ""]
  IO.FS.writeFile (dir / "Proof.lean") code

end GAlgebraPlus
