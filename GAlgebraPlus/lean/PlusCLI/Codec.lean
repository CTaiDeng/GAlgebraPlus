import Lean.Data.Json
import GAlgebra.PlusSearch
import PlusCLI.Digest

namespace GAlgebraPlus
open Lean GAlgebra GAlgebra.Plus

abbrev Decode := Except String

private def fields (j : Json) (names : List String) : Decode Unit := do
  let actual := (← j.getObj?).toList.map Prod.fst
  require (actual.length == names.length && names.all actual.contains) s!"expected fields {names}"

private def items (j : Json) : Decode (List Json) := return (← j.getArr?).toList

private def number (s : String) : Decode Rat := do
  if let some i := s.toInt? then return (i : Rat)
  let .ok (.num n) := Json.parse s | throw s!"invalid rational {s}"
  return mkRat n.mantissa (10^n.exponent)

def rational : Json → Decode Rat
  | .num n => do
    require (n.exponent == 0) "use an integer or a quoted exact rational"
    return (n.mantissa : Rat)
  | .str text => do
    let parts := (text.trimAscii.toString).splitOn "/"
    match parts with
    | [s] => number s
    | [a,b] =>
      let some i := a.trimAscii.toString.toInt? | throw "expected an integer numerator"
      let some d := b.trimAscii.toString.toInt? | throw "expected an integer denominator"
      require (d != 0) "zero denominator"
      return Rat.divInt i d
    | _ => throw "invalid rational"
  | _ => throw "use an integer or a quoted exact rational"

private def pair (read : Json → Decode α) (j : Json) : Decode (α × α) := do
  let [a,b] ← items j | throw "expected a pair"
  return (← read a, ← read b)

private def triple (j : Json) : Decode (Rat × Rat × Rat) := do
  let [a,b,c] ← items j | throw "expected three rationals"
  return (← rational a,← rational b,← rational c)

def parseTask (j : Json) : Decode Task := do
  let get := j.getObjVal?
  let rat k := get k >>= rational
  let nat k := get k >>= Json.getNat?
  let str k := get k >>= Json.getStr?
  let two k := get k >>= pair rational
  let check ks := fields j ("family" :: ks)
  match ← str "family" with
  | "spectral" =>
    check ["rank","fiber","degree","data"]
    let degree ← get "degree"
    let degree ← if degree == .str "all" then pure none else some <$> degree.getNat?
    let data ← get "data"
    let input ← match (← data.getObj?).toList with
      | [("atoms",a)] => MomentInput.atoms <$> ((← items a).mapM (pair rational))
      | [("moments",m)] => MomentInput.moments <$> ((← items m).mapM rational)
      | [("xi_stage",n)] => MomentInput.xiStage <$> n.getNat?
      | _ => throw "expected exactly one of atoms, moments or xi_stage"
    return .spectral (← nat "rank") (← str "fiber") degree input
  | "mobius-window" =>
    check ["s","bound","bits","scales"]
    return .packets (← rat "s") (← rat "bound") (← nat "bits") (← (← items (← get "scales")).mapM Json.getNat?)
  | "prime" =>
    let rel ← str "relation"
    let checkPrime ks := check ("relation" :: ks)
    match rel with
    | "goldbach" => checkPrime ["N"]; return .prime (.goldbach (← nat "N"))
    | "square" => checkPrime ["m"]; return .prime (.square (← nat "m"))
    | "twins" =>
      checkPrime ["window"]
      let (a,b) ← pair Json.getNat? (← get "window")
      return .prime (.twins a b)
    | "offsets" =>
      checkPrime ["window","offsets"]
      let (a,b) ← pair Json.getNat? (← get "window")
      return .prime (.offsets a b (← (← items (← get "offsets")).mapM Json.getInt?))
    | _ => throw "unknown prime relation"
  | "period" =>
    check ["p","p_perp","beta","K","V0","delta","a_perp","C2","CH","epsilon","frequency_window","cube_root_interval"]
    let (lo,center,hi) ← triple (← get "frequency_window")
    let (a,b) ← two "cube_root_interval"
    return .period ⟨← rat "p",← rat "p_perp",← rat "beta",← rat "K",← rat "V0",
      ← rat "delta",← rat "a_perp",← rat "C2",← rat "CH",← rat "epsilon",lo,center,hi,a,b⟩
  | "poloidal" =>
    check ["x_interval"]
    let (a,b) ← two "x_interval"
    return .poloidal a b
  | "kinetic" =>
    check ["BG","kinetic","beta_interval","kappa"]
    let (a,b) ← two "beta_interval"
    return .kinetic (← two "BG") (← two "kinetic") a b (← rat "kappa")
  | "continuation" =>
    check ["equation","restart","norm_cap","norm_polynomial"]
    let eqn ← match ← str "equation" with
      | "periodic-NS" => pure Equation.periodicNS
      | "Boltzmann" => pure Equation.boltzmann
      | _ => throw "unknown solution class"
    let (a,b,l) ← triple (← get "restart")
    return .restart eqn a b l (← rat "norm_cap") (← (← items (← get "norm_polynomial")).mapM rational)
  | _ => throw "unknown task family"

def vecJson (v : Vec) : Json := toJson (v.map toString)

def normalForm (c : Chart) : Json := Json.mkObj [
  ("target",vecJson c.target),
  ("columns",toJson (c.columns.map fun col => Json.mkObj [
    ("id",toJson col.name),("vector",vecJson col.vector),("strict",toJson col.strict),("basic",toJson col.basic)])),
  ("guards",toJson (c.guards.map fun g => Json.arr #[toJson g.name,toJson (toString g.margin),toJson g.strict])),
  ("source",toJson c.source),("scope",toJson c.claim),("premises",toJson c.premises)]

def optionsJson (o : SearchOptions) : Json := Json.mkObj [
  ("rounds",toJson o.rounds),("order",toJson o.order),("extend",toJson o.extend),("proposal",toJson o.proposal)]

def parseOptions (j : Json) : Decode SearchOptions := do
  fields j ["rounds","order","extend","proposal"]
  return ⟨← j.getObjValAs? Nat "rounds",← j.getObjValAs? Nat "order",← j.getObjValAs? Bool "extend",
    ← j.getObjValAs? (Option (List String)) "proposal"⟩

private def actionJson (a : Action) : Json := Json.mkObj [
  ("operator",toJson a.operator),("before",vecJson a.before),("after",vecJson a.after),
  ("jacgap",vecJson a.jacgap),("pressure",toJson (toString a.pressure)),("credit",vecJson a.credit),
  ("weights",vecJson a.weights)]

private def lawJson (r : Round) : Json := Json.mkObj <| ("gain",toJson (toString r.gain)) ::
  match r.policy with
  | .proposal names => [("proposal",toJson names)]
  | .mixture order mass paths expected => [("order",toJson order),("credit_mass",toJson (toString mass)),
      ("law_paths",toJson paths),("expected_energy",toJson (toString expected))]

def statusName : Judgment → String
  | .accepted => "accepted" | .excluded => "excluded" | .undecided => "undecided"

def digest (j : Json) := sha256 j.compress

def certificate (task : Json) (c : Chart) (opts : SearchOptions) (r : Result) (parent : Option String) : Json := Id.run do
  let nf := normalForm c
  let normalId := digest nf
  let taskId := digest task
  let parents := toJson parent.toList
  let root := digest (.arr #[toJson taskId,toJson normalId,parents])
  let mut prev := root
  let mut trace := #[]
  for round in r.trace do
    let node := Json.mkObj [("parent",toJson prev),("normal",toJson normalId),
      ("law",lawJson round),("steps",toJson (round.steps.map actionJson))]
    prev := digest node
    trace := trace.push (node.setObjVal! "id" (toJson prev))
  return Json.mkObj [("format",toJson "GAlgebraPlus/1"),("task",task),("task_id",toJson taskId),
    ("normal",nf),("normal_id",toJson normalId),("options",optionsJson opts),("parents",parents),
    ("root",toJson root),("trace",.arr trace),("head",toJson prev),("weights",vecJson r.weights),
    ("credit",Json.mkObj (r.credit.map fun (name,v) => (name,vecJson v))),
    ("old_span_separator",(r.separator.map vecJson).getD .null),
    ("rule",toJson (if r.extendedRule then "complete-chart" else "basic")),
    ("status",toJson (statusName r.status)),("failed_guards",toJson r.failedGuards)]

end GAlgebraPlus
