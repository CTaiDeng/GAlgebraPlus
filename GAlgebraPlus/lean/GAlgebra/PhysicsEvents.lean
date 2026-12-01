import GAlgebra.ResearchPhysics

set_option autoImplicit false
namespace GAlgebra.Research.Physics

inductive Trial where
  | sectors | gauge | measurement | radiation | oscillator
  deriving DecidableEq

def Trial.subject : Trial → Nat
  | .sectors => 6 | .gauge => 25 | .measurement => 30 | .radiation => 31 | .oscillator => 39

def Trial.schedule : Trial → Schedule
  | .sectors | .oscillator => .inverse
  | .gauge | .radiation => .joint
  | .measurement => .feedback

private abbrev Input := Bool × Bool
private def inputs : List Input := [(false,false),(false,true),(true,false),(true,true)]
private def probes : List (Int × Int) := [(1,0),(0,1)]
private def sign (b : Bool) : Int := if b then 1 else -1
private def prepared (s : Input) : Qubit Int := ⟨if s.1 then 6 else 2, 3*sign s.2, 0⟩
private def fringe (q : Qubit Int) := 4+q.re
private def rotation : Transfer Int := ⟨0,1,-1,0⟩
private def vacuum (_ k : Bool) : Int := if k then 0 else 1

/-- The two observations are computed from the preparation. For the quantum
    examples the integers are matrix entries in units of one eighth. -/
def Trial.observe (m : Trial) (s : Bool × Bool) : Int × Int :=
  match m with
  | .sectors => (sign s.1, sign s.1 + sign s.2)
  | .gauge => (sign (flux false false false s.1), 8-2*(if s.2 then 2 else 1))
  | .measurement => ((prepared s).pop, fringe (prepared s) - 4)
  | .radiation =>
    let q := prepared s
    (q.pop * envGram [false,true] vacuum id false false,
     q.re * envGram [false,true] vacuum id false true)
  | .oscillator => rotation.samples (1,0) (sign s.1, sign s.2)

/-- Both branches use the same external evolution and preparation. Only the
    measurement protocol actuates the object after recording its input. -/
def Trial.terminal (m : Trial) (act : Bool) (s : Bool × Bool) : Int × Int :=
  match m, act with
  | .measurement, true => ((prepared s).dephase.pop, (prepared s).dephase.re)
  | _, _ => m.observe s

/-- Two independent operator probes of the observable space in transported
    coordinates. In the radiation trial SWAP interchanges which register
    carries the exterior observable. -/
def Trial.carrier (m : Trial) (after : Bool) (v : Int × Int) : Int × Int :=
  match m, after with
  | .gauge, true | .measurement, true | .radiation, true => (v.1,0)
  | .radiation, false => (0,v.2)
  | _, _ => v

private def invert (m : Trial) (record : Int × Int) := inputs.filter (fun s => m.observe s == record)

private def separation (p q : Int × Int) : Nat :=
  max (p.1-q.1).natAbs (p.2-q.2).natAbs

private def allUnique (m : Trial) :=
  inputs.all (fun s => invert m (m.observe s) == [s])

private def forwardReplay (m : Trial) :=
  inputs.all (fun s => (invert m (m.observe s)).map m.observe == [m.observe s])

private def properProjections (m : Trial) :=
  [false,true].all (fun t => probes.all (fun v => m.carrier t (m.carrier t v) == m.carrier t v))

def linearReplay (m : Trial) (after : Bool) (v : Int × Int) : Int × Int :=
  let u := m.carrier after (1,0)
  let w := m.carrier after (0,1)
  (v.1*u.1 + v.2*w.1, v.1*u.2 + v.2*w.2)

theorem carrier_replay_all (m : Trial) (after : Bool) (v : Int × Int) :
    linearReplay m after v = m.carrier after v := by
  cases m <;> cases after <;> simp [linearReplay, Trial.carrier]

private def carrierReplay (m : Trial) :=
  [false,true].all (fun t => probes.all (fun v => linearReplay m t v == m.carrier t v))

private def carrierCoverage (m : Trial) :=
  inputs.all (fun s => [false,true].all (fun t =>
    let v := (sign s.1, sign s.2)
    linearReplay m t v == m.carrier t v))

private def carrierDistance (m : Trial) :=
  (probes.map (fun v => separation (m.carrier false v) (m.carrier true v))).foldl max 0

private def damage (m : Trial) :=
  inputs.any (fun s => 1 < separation (m.terminal false s) (m.terminal true s))

private def erasedPair (m : Trial) :=
  inputs.any (fun s => inputs.any (fun r =>
    m.terminal false s != m.terminal false r && m.terminal true s == m.terminal true r))

private def replayTerminal (m : Trial) :=
  inputs.all (fun s => [false,true].all (fun act =>
    (invert m (m.observe s)).map (m.terminal act) == [m.terminal act s]))

private def stable (m : Trial) :=
  match m with
  | .measurement => inputs.all (fun s =>
      let q := prepared s
      let g : Int := 8
      let h : Int := 8
      q.dephase.dephase == q.dephase && 0 ≤ q.pop && q.pop ≤ 8 &&
      q.re^2 ≤ q.pop*(8-q.pop) &&
      q.pop*g+(8-q.pop)*(g+h) == 8*g+(8-q.dephase.pop)*h)
  | _ => inputs.all (fun s => m.terminal false s == m.terminal true s)

private def atoms (m : Trial) : List Bool :=
  let recorded := inputs.all (fun s => (invert m (m.observe s)).contains s)
  let needsBoth := inputs.all (fun s => inputs.any (fun r =>
    m.observe r != m.observe s && (m.observe r).1 == (m.observe s).1))
  let inverse := [recorded, needsBoth, allUnique m, forwardReplay m]
  let drift := decide (0 < carrierDistance m)
  let frozen := probes.all (fun v => m.carrier false v == m.carrier true v)
  let geometry := if m.schedule == .inverse then [frozen, drift]
    else [properProjections m, drift, carrierCoverage m, carrierReplay m]
  let controlled := inputs.all (fun s => m.terminal false s == m.observe s)
  let instrument := m == .measurement
  let newRead := erasedPair m && inputs.all (fun s =>
    invert m ((prepared s).pop, fringe (prepared s) - 4) == [s])
  let feedback := if m.schedule == .inverse then
      [!instrument && replayTerminal m, instrument, damage m, newRead]
    else [replayTerminal m, damage m, controlled && instrument && damage m, newRead]
  inverse ++ geometry ++ feedback

/-- The dependency indices always point backwards. Raw projections and
    carrier measurements have disjoint roots. Counterfactual attribution
    depends on both the operation and the measured difference. -/
private def parents (m : Trial) (i : Nat) : List Nat :=
  let firstFeedback := if m.schedule == .inverse then 6 else 8
  if i < firstFeedback then
    match i with
    | 1 | 2 => [0] | 3 => [2] | 5 => [4] | 6 => [4,5] | 7 => [6] | _ => []
  else
    match i-firstFeedback with
    | 0 => [3] | 1 => [firstFeedback] | 2 => [firstFeedback+1]
    | _ => [firstFeedback+2]

def Trial.window (m : Trial) : EventWindow m.schedule :=
  let raw := atoms m
  { subject := m.subject, registered := by cases m <;> decide, event := 1
    sourceOK := fun i => (raw[i.val]?).isSome = true
    parentsOK := fun i => (parents m i.val).all (fun j => j < i.val && (raw[j]?).isSome) = true
    fact := fun i => raw[i.val]? = some true
    protocolOK := (allUnique m && forwardReplay m && properProjections m && replayTerminal m &&
      stable m && inputs.all (fun s => probes.all (fun v =>
        (invert m (m.observe s)).map (fun r => (m.terminal true r, m.carrier true v)) ==
        [(m.terminal true s, m.carrier true v)]))) = true }

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem physics_event_certificates (m : Trial) :
    ∃ (t : m.window.Tape) (g : Option (PLift m.window.protocolOK)), m.window.accepts t g = true := by
  apply (certified_event_iff _).2
  cases m <;> dsimp only [Trial.window, Trial.schedule, Schedule.profile] <;> decide

theorem physics_event_replay (m : Trial) :
    ∃ (t : m.window.Tape) (g : PLift m.window.protocolOK),
      m.window.accepts t (some g) = true ∧
      m.window.replay t (some g) = some (m.schedule.coordinates m.schedule.profile.get) := by
  obtain ⟨t,g,passes⟩ := physics_event_certificates m
  cases g with
  | none => simp [EventWindow.accepts] at passes
  | some g =>
    refine ⟨t,g,passes,?_⟩
    simp only [EventWindow.accepts, Bool.and_eq_true, List.all_eq_true] at passes
    exact (event_replay_exact m.window t g.down
      (fun i => eq_of_beq (passes.2 i (List.mem_finRange i)))).1

theorem physics_profiles :
    Family.physics.indices = [6,25,30,31,39] ∧
    [Trial.sectors, .gauge, .measurement, .radiation, .oscillator].map Trial.subject = Family.physics.indices ∧
    [Trial.sectors, .gauge, .measurement, .radiation, .oscillator].map
      (fun m => m.schedule.coordinates m.schedule.profile.get) =
      [(true,false,false),(true,true,false),(true,true,true),(true,true,false),(true,false,false)] := by
  decide

end GAlgebra.Research.Physics
