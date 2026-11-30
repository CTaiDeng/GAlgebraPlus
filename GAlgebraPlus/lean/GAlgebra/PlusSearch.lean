import GAlgebra.PlusInputs

set_option autoImplicit false
namespace GAlgebra.Plus

local instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
attribute [local instance] lexOrd

abbrev Credit := List (String × Vec)

structure SearchOptions where
  rounds : Nat := 8
  order : Nat := 2
  extend : Bool := true
  proposal : Option (List String) := none
  deriving Repr, Inhabited

structure SearchState where
  active : List Nat
  weights : Vec
  deriving Repr, Inhabited

structure Action where
  operator : String
  before : Vec
  after : Vec
  jacgap : Vec
  pressure : Rat
  credit : Vec
  weights : Vec
  deriving BEq, Repr, Inhabited

inductive Policy where
  | mixture (order : Nat) (creditMass : Rat) (paths : List (List String)) (expected : Rat)
  | proposal (names : List String)
  deriving BEq, Repr, Inhabited

structure Round where
  gain : Rat
  policy : Policy
  steps : List Action
  deriving BEq, Repr, Inhabited

inductive Judgment where
  | accepted | excluded | undecided
  deriving BEq, Repr, Inhabited

structure Result where
  weights : Vec
  credit : Credit
  trace : List Round
  separator : Option Vec
  extendedRule : Bool
  status : Judgment
  failedGuards : List String
  deriving BEq, Repr, Inhabited

def Chart.read (c : Chart) (weights : Vec) : Vec :=
  c.endpoint.rows.map (fun row => plusDot row weights)

def Chart.gap (c : Chart) (weights : Vec) : Vec :=
  c.target.zipWith (· - ·) (c.read weights)

def normSq (v : Vec) : Rat := plusDot v v

private def addMultiple (a : Vec) (q : Rat) (b : Vec) : Vec :=
  a.zipWith (fun x y => x + q*y) b

/-- Modified Gram–Schmidt carries the original column coordinates along every projection. -/
def Chart.fit (c : Chart) (indices : List Nat) : Vec := Id.run do
  let mut basis : List (Vec × Vec × Rat) := []
  let mut weights := List.replicate c.columns.length (0 : Rat)
  for i in indices do
    let mut vector := c.columns[i]!.vector
    let mut coords := unitVector c.columns.length i
    for (u,w,norm) in basis do
      let q := -(plusDot vector u / norm)
      vector := addMultiple vector q u
      coords := addMultiple coords q w
    let norm := normSq vector
    if norm != 0 then
      basis := basis ++ [(vector,coords,norm)]
      weights := addMultiple weights (plusDot c.target vector / norm) coords
  return weights

def Chart.applyColumn (c : Chart) (s : SearchState) (i : Nat) (gain : Rat) : SearchState :=
  let support := if s.active.contains i then s.active else s.active ++ [i]
  let fit := c.fit support
  ⟨support, s.weights.zipWith (fun a b => a + gain*(b-a)) fit⟩

private def lookupCredit (credit : Credit) (name : String) : Vec :=
  ((credit.lookup name).getD [])

private def trajectory (c : Chart) (initial : SearchState) (credit : Credit)
    (available : List Nat) (order : Nat) (gain : Rat) (byCredit : Bool) : List Nat × Rat := Id.run do
  let mut state := initial
  let mut word : List Nat := []
  for _ in [0:order] do
    let before := c.gap state.weights
    let energy := normSq before
    let mut best : Option (Rat × Rat × Nat × SearchState) := none
    for i in available do
      if word.contains i then continue
      let next := c.applyColumn state i gain
      let after := c.gap next.weights
      let drop := energy - normSq after
      if drop ≤ 0 then continue
      let change := before.zipWith (fun a b => (a.abs-b.abs)/gain) after
      let pressure := plusDot (before.map Rat.abs) change
      let history := (lookupCredit credit c.columns[i]!.name).sum
      let score := if byCredit then history + pressure / (1+pressure.abs) else pressure
      if best.all (fun (s,d,j,_) => score > s || (score == s && (drop > d || (drop == d && i < j)))) then
        best := some (score,drop,i,next)
    let some (_,_,i,next) := best | break
    state := next
    word := word ++ [i]
  return (word,normSq (c.gap state.weights))

private structure Choice where
  word : List Nat
  gain : Rat
  policy : Policy

private def choose (c : Chart) (s : SearchState) (credit : Credit) (available : List Nat)
    (order : Nat) : Option Choice := Id.run do
  let mut best : Option ((Rat × Rat × Nat × List Nat × Rat) × Choice) := none
  for size in [1,order].eraseDups do
    for gain in ([1,1/2] : Vec) do
      let first := trajectory c s credit available size gain false
      let second := trajectory c s credit available size gain true
      for theta in ([0,1/2,1] : Vec) do
        let expected := (1-theta)*first.2 + theta*second.2
        let support := ([(1-theta,first),(theta,second)].filter fun (p,(w,_)) => p > 0 && !w.isEmpty)
        let candidates : List (Rat × Nat × List Nat) := support.map fun (_, (w,e)) => (e,w.length,w)
        let some (_,_,word) := (candidates.mergeSort (fun a b => compare a b != .gt)).head? | continue
        let key := (expected,(theta-1/2).abs,word.length,word,-gain)
        if best.all (fun (old,_) => compare key old == .lt) then
          let names := [first.1,second.1].map (·.map (fun i => c.columns[i]!.name))
          best := some (key,⟨word,gain,.mixture size theta names expected⟩)
  return best.map Prod.snd

private def proposalWord (c : Chart) (available : List Nat) (order : Nat) :
    Option (List String) → Except String (List Nat)
  | none => pure []
  | some names => do
    require (!names.isEmpty && names.length ≤ order) "the proposed word must fit the declared order"
    names.mapM fun name => do
      let some i := available.find? (fun i => c.columns[i]!.name == name) | throw "illegal proposed operator"
      return i

private def descends (c : Chart) (s : SearchState) (word : List Nat) : Bool := Id.run do
  let mut state := s
  for i in word do
    let next := c.applyColumn state i 1
    if normSq (c.gap next.weights) ≥ normSq (c.gap state.weights) then return false
    state := next
  return true

def search (c : Chart) (opt : SearchOptions := {}) (prior : Option Result := none) : Except String Result := do
  require (opt.order > 0) "the composition order must be positive"
  require (prior.all (·.status == .accepted)) "a parent needs an accepted endpoint"
  require (c.columns.all (fun col => col.vector.length == c.target.length) &&
    (c.columns.map (·.name)).Nodup) "a chart needs distinct named columns of the target dimension"
  let full := List.range c.columns.length
  let basic := full.filter fun i => c.columns[i]!.basic
  let obstruction := c.gap (c.fit basic)
  let separated := obstruction.any (· != 0) && basic.all (fun i => plusDot obstruction c.columns[i]!.vector == 0)
  require (!separated || plusDot obstruction c.target > 0) "invalid separating functional"
  let inherited := prior.any (·.extendedRule)
  let expanded := inherited || (opt.extend && separated)
  let available := if expanded then full else basic
  let suggested ← proposalWord c available opt.order opt.proposal
  let failed := (c.guards.filter (fun g => !plusSign g.margin g.strict)).map (·.name)
  let mut credit : Credit := []
  if let some p := prior then
    for col in c.columns do
      let values := lookupCredit p.credit col.name
      if values.length == c.target.length then credit := (col.name,values) :: credit
  let mut state : SearchState := ⟨[], List.replicate full.length 0⟩
  let mut trace : List Round := []
  let endpoint := c.endpoint
  for epoch in [0:opt.rounds] do
    if !failed.isEmpty || endpoint.accepts state.weights then break
    let picked := if epoch == 0 && !suggested.isEmpty && descends c state suggested then
      some (⟨suggested,1,.proposal (opt.proposal.getD [])⟩ : Choice)
      else choose c state credit available opt.order
    let some pick := picked | break
    let mut steps : List Action := []
    for i in pick.word do
      let before := c.gap state.weights
      state := c.applyColumn state i pick.gain
      let after := c.gap state.weights
      require (normSq after < normSq before) "non-descending commit"
      let change := before.zipWith (fun x y => x.abs-y.abs) after
      let name := c.columns[i]!.name
      let previous := (credit.lookup name).getD (List.replicate before.length 0)
      let next := previous.zipWith (fun s (ab : Rat × Rat) => plusCredit s ab.1.abs ab.2.abs (1/2) 1 2) (before.zip after)
      credit := (name,next) :: credit.filter (fun entry => entry.1 != name)
      steps := steps ++ [⟨name,before,after,change.map (fun x => -x/pick.gain),
        plusDot (before.map Rat.abs) change / pick.gain,next,state.weights⟩]
    trace := trace ++ [⟨pick.gain,pick.policy,steps⟩]
  let hit := endpoint.accepts state.weights
  let status := if hit then .accepted else if !failed.isEmpty || (separated && !expanded) then .excluded else .undecided
  return ⟨state.weights,credit,trace,if separated then some obstruction else none,
    hit && (inherited || (expanded && separated)),status,failed⟩

/-- Reverse recovery uses normal equations and remembered supports, independent of Gram–Schmidt. -/
def reverseReplay (c : Chart) (r : Result) : Bool := Id.run do
  let mut before := List.replicate c.columns.length (0 : Rat)
  let mut used : List Nat := []
  let mut reverseSteps : List (Vec × Action × Rat × List Nat) := []
  for round in r.trace do
    if round.gain ≤ 0 || round.gain > 1 || round.steps.isEmpty then return false
    for step in round.steps do
      let some i := c.columns.findIdx? (·.name == step.operator) | return false
      if !used.contains i then used := i :: used
      reverseSteps := (before,step,round.gain,used) :: reverseSteps
      before := step.weights
  let mut last := r.weights
  for (start,step,gain,support) in reverseSteps do
    let projected := start.zipWith (fun a b => a + (b-a)/gain) step.weights
    let remainder := c.gap projected
    if step.weights != last || step.weights.length != c.columns.length ||
        !(projected.zipIdx.all (fun (w,i) => support.contains i || w == 0)) ||
        !(support.all (fun i => plusDot remainder c.columns[i]!.vector == 0)) ||
        c.gap start != step.before || c.gap step.weights != step.after ||
        normSq step.after ≥ normSq step.before then return false
    last := start
  return last == List.replicate c.columns.length 0

/-- A positive result must pass both the typed TPH endpoint and an independent trace replay. -/
def checkedHit (t : Task) (c : Chart) (r : Result) : Bool :=
  c.endpoint.accepts r.weights && reverseReplay c r &&
    (plusHit (fun _ => c.endpoint) (fun _ edge => if edge then r.weights else List.replicate r.weights.length 0)
      t.family 1).isSome

end GAlgebra.Plus
