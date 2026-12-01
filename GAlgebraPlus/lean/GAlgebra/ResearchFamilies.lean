import Init

set_option autoImplicit false

namespace GAlgebra.Research

inductive Family where
  | arithmetic | dynamics | geometry | logic | physics | life | cognition | governance
  deriving DecidableEq, Repr

/-- The eight research families partition all 44 FOS indices. Each index keeps
    its primary assignment when it occurs in another family's applications. -/
def Family.indices : Family → List Nat
  | .arithmetic => [7, 8, 9, 11, 12, 27, 42]
  | .dynamics => [19, 20, 21, 23, 26, 35, 36, 38]
  | .geometry => [3, 4, 5, 13, 14, 15, 16, 17, 18, 22, 24]
  | .logic => [1, 2, 10, 28, 29, 37]
  | .physics => [6, 25, 30, 31, 39]
  | .life => [33, 40]
  | .cognition => [32, 34, 44]
  | .governance => [41, 43]

def families : List Family :=
  [.arithmetic, .dynamics, .geometry, .logic, .physics, .life, .cognition, .governance]

theorem family_partition :
    (families.flatMap Family.indices).length = 44 ∧
    (List.range 44).all (fun i => (families.flatMap Family.indices).count (i+1) == 1) = true ∧
    families.map (fun f => f.indices.length) = [7, 8, 11, 6, 5, 2, 3, 2] := by decide

/-- Atom schedules for reconstruction, drift, their joint occurrence, and causal feedback. -/
inductive Schedule where
  | inverse | drift | joint | feedback
  deriving DecidableEq, Repr

def Schedule.profile : Schedule → List Bool
  | .inverse => [true,true,true,true, true,false, true,false,false,false]
  | .drift   => [true,false, true,true,true,true, true,false,false,false]
  | .joint   => [true,true,true,true, true,true,true,true, true,false,false,false]
  | .feedback => [true,true,true,true, true,true,true,true, true,true,true,true]

instance (s : Schedule) : NeZero s.profile.length := ⟨by cases s <;> decide⟩

def Schedule.coordinates (s : Schedule) (b : Fin s.profile.length → Bool) :
    Bool × Bool × Bool :=
  match s with
  | .inverse => (b 0 && b 1 && b 2 && b 3, b 5, b 7 && b 8 && b 9)
  | .drift   => (b 1, b 3 && b 4, b 6 && b 7 && b 8 && b 9)
  | .joint | .feedback => (b 0 && b 1 && b 2 && b 3, b 4 && b 5 && b 6 && b 7,
                 b 8 && b 9 && b 10 && b 11)

def outstandingSchedule (n : Nat) : Option Schedule :=
  if n ∈ [1,2,6,8,10,12,13,16,18,24,27,28,29,32,34,37,39,42] then some .inverse
  else if n ∈ [35,36,38,40] then some .drift
  else if n ∈ [19,20,23,25,26,31,33] then some .joint
  else if n ∈ [30,41,44] then some .feedback
  else none

/-- Subject 43 has three possible events. Their types belong to distinct keys. -/
def eventSchedule (subject event : Nat) : Option Schedule :=
  if subject = 43 then
    match event with
    | 0 => some .drift
    | 1 => some .joint
    | 2 => some .feedback
    | _ => none
  else outstandingSchedule subject

theorem governance_event_keys (k : Nat) :
    eventSchedule 43 0 = some .drift ∧ eventSchedule 43 1 = some .joint ∧
    eventSchedule 43 2 = some .feedback ∧ eventSchedule 43 (k+3) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A source check and its parent checks refer to this particular atom of
    this particular event. Both signs require evidence at the same key. -/
structure AtomReceipt (subject event atom : Nat) (sourceOK parentsOK fact : Prop) where
  source : sourceOK
  parents : parentsOK
  bit : Bool
  interpretation : bit = true ↔ fact

structure EventWindow (s : Schedule) where
  subject : Nat
  event : Nat
  registered : eventSchedule subject event = some s
  sourceOK : Fin s.profile.length → Prop
  parentsOK : Fin s.profile.length → Prop
  fact : Fin s.profile.length → Prop
  /-- The fixed joint protocol verifies the independent roots and mixed replay here. -/
  protocolOK : Prop

def EventWindow.Tape {s : Schedule} (w : EventWindow s) :=
  (i : Fin s.profile.length) →
    Option (AtomReceipt w.subject w.event i.val (w.sourceOK i) (w.parentsOK i) (w.fact i))

def EventWindow.replay {s : Schedule} (w : EventWindow s) (t : w.Tape)
    (gate : Option (PLift w.protocolOK)) : Option (Bool × Bool × Bool) :=
  if gate.isSome && (List.finRange s.profile.length).all (fun i => (t i).isSome) then
    some (s.coordinates (fun i => ((t i).map AtomReceipt.bit).getD false))
  else none

theorem missing_event_atom {s : Schedule} (w : EventWindow s) (t : w.Tape)
    (gate : Option (PLift w.protocolOK)) (i : Fin s.profile.length) (missing : t i = none) :
    w.replay t gate = none := by
  have absent : ¬ (List.finRange s.profile.length).all (fun j => (t j).isSome) = true := by
    intro h
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    simp [missing] at hi
  simp [EventWindow.replay, absent]

theorem event_replay_exact {s : Schedule} (w : EventWindow s) (t : w.Tape)
    (gate : w.protocolOK) (all : ∀ i, ((t i).map AtomReceipt.bit) = some (s.profile.get i)) :
    w.replay t (some ⟨gate⟩) = some (s.coordinates s.profile.get) ∧
      ∀ i, w.sourceOK i ∧ w.parentsOK i ∧ (s.profile.get i = true ↔ w.fact i) := by
  have receipts (i : Fin s.profile.length) : ∃ r, t i = some r ∧ r.bit = s.profile.get i := by
    have h := all i
    cases eq : t i with
    | none => simp [eq] at h
    | some r => exact ⟨r, rfl, by simpa [eq] using h⟩
  have every : (List.finRange s.profile.length).all (fun i => (t i).isSome) = true :=
    List.all_eq_true.mpr (fun i _ => by obtain ⟨r, h, _⟩ := receipts i; simp [h])
  constructor
  · simp [EventWindow.replay, every, all]
    apply congrArg s.coordinates
    funext i
    exact (List.get_eq_getElem ..).symm
  · intro i
    obtain ⟨r, _, sign⟩ := receipts i
    exact ⟨r.source, r.parents, sign ▸ r.interpretation⟩

def EventWindow.accepts {s : Schedule} (w : EventWindow s) (t : w.Tape)
    (gate : Option (PLift w.protocolOK)) : Bool :=
  gate.isSome && (List.finRange s.profile.length).all
    (fun i => (t i).map AtomReceipt.bit == some (s.profile.get i))

theorem certified_event_iff {s : Schedule} (w : EventWindow s) :
    (∃ (t : w.Tape) (g : Option (PLift w.protocolOK)), w.accepts t g = true) ↔
      w.protocolOK ∧ ∀ i, w.sourceOK i ∧ w.parentsOK i ∧ (s.profile.get i = true ↔ w.fact i) := by
  constructor
  · rintro ⟨t, g, passes⟩
    simp only [EventWindow.accepts, Bool.and_eq_true, List.all_eq_true] at passes
    obtain ⟨g, _⟩ := Option.isSome_iff_exists.mp passes.1
    have each (i : Fin s.profile.length) : (t i).map AtomReceipt.bit = some (s.profile.get i) :=
      eq_of_beq (passes.2 i (List.mem_finRange i))
    exact ⟨g.down, (event_replay_exact w t g.down each).2⟩
  · rintro ⟨gate, h⟩
    let t : w.Tape := fun i => some ⟨(h i).1, (h i).2.1, s.profile.get i, (h i).2.2⟩
    exact ⟨t, some ⟨gate⟩, by simp [EventWindow.accepts, t]⟩

theorem event_profiles :
    Schedule.inverse.coordinates Schedule.inverse.profile.get = (true,false,false) ∧
    Schedule.drift.coordinates Schedule.drift.profile.get = (false,true,false) ∧
    Schedule.joint.coordinates Schedule.joint.profile.get = (true,true,false) ∧
    Schedule.feedback.coordinates Schedule.feedback.profile.get = (true,true,true) ∧
    (List.range 45).filter (fun n => (outstandingSchedule n).isSome) =
      [1,2,6,8,10,12,13,16,18,19,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,44] := by decide

inductive DriftModel where
  | coarse | spins | components
  deriving DecidableEq, Repr

private def DriftModel.subject : DriftModel → Nat
  | .coarse => 35 | .spins => 36 | .components => 38

/-- Four times the orthogonal observation matrix, in the original four-state basis. -/
private def observation (m : DriftModel) (after : Bool) (i j : Nat) : Int :=
  match m, after with
  | .components, false => 1
  | .components, true | .coarse, true => if i%2 = j%2 then 2 else 0
  | .spins, true => if i = j ∧ i/2 = i%2 then 4 else 0
  | _, false => if i = j then 4 else 0

private def probe (m : DriftModel) (j : Nat) : Int :=
  match m with
  | .coarse => if j < 2 then 1 else -1
  | .spins => if j = 1 then 1 else 0
  | .components => if j%2 = 0 then 1 else -1

private def states := List.range 4
private def matrixTest (p : Nat → Nat → Bool) : Bool :=
  states.all (fun i => states.all (p i))

private def archive (m : DriftModel) (i j : Nat) : List Int :=
  [observation m false i j, observation m true i j]

private def wholeGap (m : DriftModel) : Bool :=
  let delta := fun i => (states.map (fun j =>
    (observation m true i j - observation m false i j) * probe m j)).sum
  (states.map (fun j => (probe m j)^2)).sum < (states.map (fun i => (delta i)^2)).sum

private def facts (m : DriftModel) (i : Nat) : Bool :=
  let known := matrixTest (fun a b => (archive m a b).length == 2)
  let covers := matrixTest (fun a b => (archive m a b)[1]? == some (observation m true a b))
  let replays := matrixTest (fun a b => (archive m a b).reverse ==
    [observation m true a b, observation m false a b])
  let action := !matrixTest (fun a b => observation m false a b == observation m true a b)
  let damage := !covers
  match i with
  | 0 => known
  | 1 => !known
  | 2 => states.all (fun j => (j+2+2)%4 == j)
  | 3 => wholeGap m
  | 4 => covers
  | 5 => replays
  | 6 => action
  | 7 => damage
  | 8 => action && damage && !replays
  | 9 => damage && !known
  | _ => false

private def parentsB : Nat → List Nat
  | 1 => [0] | 3 => [2] | 4 | 5 => [3,6] | 7 => [6] | 8 => [7] | 9 => [8] | _ => []

private def levelB : Nat → Nat
  | 0 | 2 | 6 => 0 | 1 | 3 | 7 => 1 | 8 => 2 | _ => 3

/-- This source ledger is recomputed from exact matrix entries at both
    ends. None of the ten observations reads the expected type profile. -/
def DriftModel.window (m : DriftModel) : EventWindow .drift :=
  let log := (List.range 10).map (facts m)
  { subject := m.subject, registered := by cases m <;> decide, event := 1
    sourceOK := fun i => log[i.val]? = some (facts m i.val)
    parentsOK := fun i => (parentsB i.val).all (fun j =>
      levelB j < levelB i.val && log[j]? == some (facts m j)) = true
    fact := fun i => facts m i.val = true
    protocolOK := matrixTest (fun i j => (archive m i j)[0]? == some (observation m false i j)) = true }

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem finite_drift_certificates (m : DriftModel) :
    ∃ (t : m.window.Tape) (g : Option (PLift m.window.protocolOK)),
      m.window.accepts t g = true := by
  apply (certified_event_iff _).2
  cases m <;> dsimp only [DriftModel.window, Schedule.profile] <;> decide

end GAlgebra.Research
