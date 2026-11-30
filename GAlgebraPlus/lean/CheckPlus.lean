import PlusCLI.Store

open Lean System GAlgebra GAlgebra.Plus GAlgebraPlus

private def insist (test : Bool) (reason : String) : IO Unit :=
  unless test do throw (IO.userError reason)

private def reject (action : IO α) (label : String) : IO Unit := do
  let failed ← try
    discard action
    pure false
  catch _ => pure true
  insist failed ("accepted an invalid " ++ label)

private def cases : List (String × Judgment × String) := [
  ("curl",.accepted,"1ddb004870704672fe43f52b7af737bdc96231916ba5d875f8ab099462f227d5"),
  ("kinetic",.accepted,"3aab55382af49792089e1eb3a2a0dcc5fcfb61dc2f6362ad1c0470277df27008"),
  ("moments",.accepted,"59fe593fe14a155fa812250d6d4c2c9598ed0fd56e8daca45e2a54e413ff3db7"),
  ("packets",.accepted,"b69ea7b044e528f78d7bc72d82ee768113d700137f8144ac3524a02484320c06"),
  ("period",.accepted,"7d5e093a3c7d18db2b937cac5bfefe8362e1b15370ee474f46628907769ce582"),
  ("prime",.accepted,"396e6f64d946d45442d402eb4a51316ddceb2cad981d6201df11d90d710009ad"),
  ("restart",.accepted,"42f624c505f3c9755c7a6c6f45e615d2d0830dae43a9719c65159eb333ef15fa"),
  ("xi",.excluded,"8c484016bda4c9413bb015d8914467d1941dd6cceaefdb14edb3006509d2fa99")]

private def solve (input : Json) (options : SearchOptions := {}) (parent : Option Verified := none) :=
  liftCheck (compute input options parent)

private def forged (store : FilePath) (record : Json) (msg : String) : IO Unit := do
  let key := digest record
  IO.FS.writeFile (store / (key ++ ".json")) record.compress
  reject (verifyStored store key) msg

def main (args : List String) : IO Unit := do
  let examples := FilePath.mk (args[0]?.getD "examples")
  let out := FilePath.mk (args[1]?.getD "../out/plus-test")
  let store := out / s!"objects-{← IO.monoNanosNow}"
  insist (sha256 "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
    sha256 "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "SHA-256 vectors"
  for (name,status,expected) in cases do
    let raw ← readJson (examples / (name ++ ".json"))
    let v ← solve raw
    insist (v.id == expected && v.result.status == status) (name ++ " chart, status or transcript changed")
    persist store v
    discard <| verifyStored store v.id (some raw)
    if status == .accepted then exportProof v (out / name)
    IO.println s!"{name}: {statusName status} {v.id}"
  let curl ← readJson (examples / "curl.json")
  let first ← solve curl
  let basic ← solve curl {extend := false}
  insist (basic.result.status == .excluded && basic.result.separator == some [64,32,0]) "old column space"
  insist ((← solve curl {rounds := 0}).result.status == .undecided) "zero search budget"
  let unseen := curl.setObjVal! "x_interval" (toJson ["3/2","5/2"])
  let child ← solve unseen {extend := false} (some first)
  insist (child.result.weights == [78,98,110] && child.result.extendedRule) "unseen task"
  persist store child
  discard <| verifyStored store child.id (some unseen)
  exportProof child (out / "unseen")
  let taught ← solve curl {proposal := some ["curl-2","curl-1"]}
  insist (taught.result.trace[0]!.policy == .proposal ["curl-2","curl-1"]) "external word replay"
  persist store taught
  let offline ← solve unseen {extend := false} (some taught)
  persist store offline
  discard <| verifyStored store offline.id (some unseen)
  reject (solve curl {proposal := some ["foreign"]}) "operator"
  reject (verifyStored store first.id (some unseen)) "input"
  reject (solve (curl.setObjVal! "universal" (.bool true))) "extra field"
  let period ← readJson (examples / "period.json")
  insist ((← solve (period.setObjVal! "delta" (toJson 1))).result.status == .excluded) "failed tail guard"
  let changed := first.record.setObjVal! "weights" (toJson ["55","80","96"])
  forged store changed "endpoint under its own new hash"
  let trace := (← liftCheck ((first.record.getObjValD "trace").getArr?))
  let steps := (← liftCheck ((trace[0]!.getObjValD "steps").getArr?))
  for key in ["after","credit","weights","operator"] do
    let corrupt := steps[0]!.setObjVal! key (if key == "operator" then .str "foreign" else toJson ["0"])
    let node := trace[0]!.setObjVal! "steps" (.arr (steps.set! 0 corrupt))
    forged store (first.record.setObjVal! "trace" (.arr (trace.set! 0 node))) key
  forged store (child.record.setObjVal! "parents" (toJson [String.ofList (List.replicate 64 '0')])) "parent"
  let sample ← readJson (examples / "moments.json")
  let atoms := Json.mkObj [("atoms",← liftCheck (Json.parse "[[0,1],[\"1/3\",-1],[\"1/3\",2]]"))]
  let direct := (sample.setObjVal! "degree" (.str "all")).setObjVal! "data" atoms
  let all ← solve direct {rounds := 0}
  insist (all.result.status == .accepted && all.result.trace.isEmpty) "atomic all-degree readback"
  exportProof all (out / "all-degrees")
  let momentCase (degree : Nat) (input : String) (expected : Judgment) := do
    let t := (sample.setObjVal! "degree" (toJson degree)).setObjVal! "data" (← liftCheck (Json.parse input))
    insist ((← solve t).result.status == expected) input
  momentCase 1 "{\"atoms\":[]}" .accepted
  momentCase 1 "{\"moments\":[1,0,1,0]}" .excluded
  momentCase 0 "{\"moments\":[2,\"1/2\"]}" .accepted
  reject (solve (direct.setObjVal! "data" (Json.mkObj [("moments",toJson [1,0])]))) "all-degree input"
  for (text,count) in [("{\"relation\":\"twins\",\"window\":[3,12]}",3),
       ("{\"relation\":\"offsets\",\"window\":[2,13],\"offsets\":[0,2,6]}",2),
       ("{\"relation\":\"square\",\"m\":3}",2),("{\"relation\":\"twins\",\"window\":[8,10]}",0)] do
    let t := (← liftCheck (Json.parse text)).setObjVal! "family" (.str "prime")
    let r ← solve t
    insist (r.chart.target.sum == (count : Rat) && (r.result.status == .accepted) == (count > 0)) text
  let restart ← readJson (examples / "restart.json")
  insist ((← solve (restart.setObjVal! "equation" (.str "Boltzmann"))).result.status == .accepted) "Boltzmann restart"
  IO.println "PASS: eight fixed transcripts, typed endpoints, independent reverse replay, old-span exclusion, unseen transfer, tamper rejection and nine Lean proof exports."
