import GAlgebra.ResearchLogic
import GAlgebra.ResearchLife
import GAlgebra.ResearchInformation
import GAlgebra.ResearchGovernance

set_option autoImplicit false
namespace GAlgebra.Research.Remaining

inductive Trial where
  | continuum | arithmetic | polynomial | proofCode | machine | description
  | landscape | emergence | grounding | entropy | report | election
  | supplied | inferred | revision
  deriving DecidableEq

def Trial.subject : Trial → Nat
  | .continuum => 1 | .arithmetic => 2 | .polynomial => 10 | .proofCode => 28
  | .machine => 29 | .description => 37 | .landscape => 33 | .emergence => 40
  | .grounding => 32 | .entropy => 34 | .report => 44 | .election => 41
  | .supplied | .inferred | .revision => 43

def Trial.key : Trial → Nat
  | .supplied => 0 | .revision => 2 | _ => 1

def Trial.layout : Trial → Schedule
  | .emergence | .supplied => .drift
  | .landscape | .inferred => .joint
  | .report | .election | .revision => .feedback
  | _ => .inverse

abbrev State := Bool × Bool
private def domain : List State := [(false,false),(false,true),(true,false),(true,true)]
private def bit (b : Bool) : Int := if b then 1 else 0

/-- These are finite source experiments. In particular the propositional
    valuations are not claimed to be models of ZFC. -/
def Trial.measure (m : Trial) (s : State) : Int × Int :=
  let x := bit s.1
  let y := bit s.2
  match m with
  | .continuum => (x, bit (s.1 == s.2))
  | .arithmetic => (x+1,(x+1)*(y+1))
  | .polynomial => ((x+1)^2, if s.2 then x+1 else -(x+1))
  | .proofCode => (x,2*y+x)
  | .machine => (x,x+1+y)
  | .description => (x+1,2*x+y)
  | .landscape => (2+x,2+x+3*y)
  | .emergence => (x+y,x-y)
  | .grounding => (x,bit (s.1 ^^ s.2))
  | .entropy => (1+x,if s.2 then -(1+x) else 1+x)
  | .report => (x,2*y-x)
  | .election => (2*x-1,x+y)
  | .supplied | .inferred | .revision => (2+x,x-y)

private def provided (m : Trial) (s : State) : Option State :=
  match m with
  | .emergence | .supplied => some s
  | _ => none

/-- Equivalence classes of admissible observations, at the two ends of
    the same calibrated change. The two-spin example is the weight quotient. -/
def Trial.block (m : Trial) (after : Bool) (s : State) : Nat :=
  let u := 2*s.1.toNat+s.2.toNat
  if after then
    match m with
    | .emergence => Life.countBits s.1 s.2
    | .landscape => s.1.toNat
    | .report => s.2.toNat
    | .election => (s.1 == s.2).toNat
    | .supplied | .inferred | .revision => (s.1 || s.2).toNat
    | _ => u
  else u

/-- Both branches share the external change of carrier. Only the applied
    intervention changes the original state in these three protocols. -/
def Trial.intervene (m : Trial) (on : Bool) (s : State) : State :=
  if on then
    match m with
    | .report => (s.2,s.2)
    | .election => (s.1,s.1)
    | .revision => (s.1,s.1 || s.2)
    | _ => s
  else s

private def candidates (m : Trial) (s : State) :=
  domain.filter (fun x => m.measure x == m.measure s)

private def direct (m : Trial) := domain.all (fun s => provided m s == some s)
private def unique (m : Trial) := domain.all (fun s => candidates m s == [s])
private def secondRequired (m : Trial) := domain.all (fun s => domain.any (fun t =>
  s != t && (m.measure s).1 == (m.measure t).1))
private def sourceReplay (m : Trial) := domain.all (fun s =>
  (candidates m s).map m.measure == [m.measure s])
private def changed (m : Trial) := domain.any (fun s => domain.any (fun t =>
  (m.block false s == m.block false t) != (m.block true s == m.block true t)))

private def observedClasses (m : Trial) (endPoint : Bool) (s : State) :=
  domain.filter (fun t => m.block endPoint t == m.block endPoint s)

private def partitions (m : Trial) := [false,true].all (fun k => domain.all (fun s =>
  (observedClasses m k s).contains s && domain.all (fun t =>
    !(observedClasses m k s).contains t || observedClasses m k t == observedClasses m k s)))

private def mixedReplay (m : Trial) := domain.all (fun s =>
  [false,true].all (fun k => (candidates m s).map (observedClasses m k) == [observedClasses m k s]))
private def effects (m : Trial) := domain.any (fun s =>
  m.measure (m.intervene true s) != m.measure (m.intervene false s))
private def erased (m : Trial) := domain.any (fun s => domain.any (fun t =>
  m.measure (m.intervene false s) != m.measure (m.intervene false t) &&
  m.measure (m.intervene true s) == m.measure (m.intervene true t)))

/-- After the operation the new inverse problem uses the terminal observation
    and one independently archived bit. The bit is fixed before either branch. -/
def Trial.archiveBit (m : Trial) (s : State) : Bool :=
  match m with
  | .report => s.1
  | .election | .revision => s.2
  | _ => false

def Trial.postCandidates (m : Trial) (s : State) : List State :=
  domain.filter (fun t => m.measure (m.intervene true t) == m.measure (m.intervene true s) &&
                          m.archiveBit t == m.archiveBit s)

private def counterfactual (m : Trial) := domain.all (fun s =>
  m.intervene false s == s && m.intervene true (m.intervene true s) == m.intervene true s)
private def actionReplay (m : Trial) := domain.all (fun s => [false,true].all (fun a =>
  (candidates m s).map (fun t => m.measure (m.intervene a t)) == [m.measure (m.intervene a s)]))

private def observations (m : Trial) :=
  let reconstructed := unique m && sourceReplay m
  let hasInverse := !direct m && secondRequired m && reconstructed
  let original := domain.all (fun s => (candidates m s).contains s)
  let gap := changed m
  let harm := effects m
  let next := erased m && domain.all (fun s => m.postCandidates s == [s])
  let feedback := [actionReplay m,harm,harm && counterfactual m,next]
  match m.layout with
  | .inverse => [original,hasInverse,unique m,sourceReplay m,!gap,gap,
                 actionReplay m,harm,harm && counterfactual m,next]
  | .drift => [direct m,hasInverse,partitions m,gap,mixedReplay m,partitions m && mixedReplay m] ++ feedback
  | .joint | .feedback => [original,hasInverse,unique m,sourceReplay m,
                          partitions m,gap,mixedReplay m,partitions m && mixedReplay m] ++ feedback

private def dependencies (m : Trial) (i : Nat) : List Nat :=
  match m.layout with
  | .inverse => match i with
    | 1 | 2 => [0] | 3 => [2] | 5 => [4] | 6 => [3] | 7 => [6] | 8 => [6,7] | 9 => [8] | _ => []
  | .drift => match i with
    | 1 => [0] | 3 => [2] | 4 | 5 => [2,3] | 7 => [6] | 8 => [6,7] | 9 => [8] | _ => []
  | _ => match i with
    | 1 | 2 => [0] | 3 => [2] | 5 => [4] | 6 => [2,5] | 7 => [6] | 8 => [3] | 9 => [8]
    | 10 => [8,9] | 11 => [10] | _ => []

def Trial.window (m : Trial) : EventWindow m.layout :=
  let raw := observations m
  { subject := m.subject, event := m.key, registered := by cases m <;> decide
    sourceOK := fun i => (raw[i.val]?).isSome = true
    parentsOK := fun i => (dependencies m i.val).all (fun j => j < i.val && (raw[j]?).isSome) = true
    fact := fun i => raw[i.val]? = some true
    protocolOK := (mixedReplay m && counterfactual m && sourceReplay m) = true }

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem remaining_event_certificates (m : Trial) :
    ∃ (t : m.window.Tape) (g : Option (PLift m.window.protocolOK)), m.window.accepts t g = true := by
  apply (certified_event_iff _).2
  cases m <;> dsimp only [Trial.window,Trial.layout,Schedule.profile] <;> decide

theorem remaining_event_replay (m : Trial) :
    ∃ t : m.window.Tape, ∃ gate : m.window.protocolOK,
      m.window.accepts t (some ⟨gate⟩) = true ∧
      m.window.replay t (some ⟨gate⟩) = some (m.layout.coordinates m.layout.profile.get) := by
  obtain ⟨t,g,ok⟩ := remaining_event_certificates m
  have checked := ok
  simp only [EventWindow.accepts, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨gate,rfl⟩ := Option.isSome_iff_exists.mp checked.1
  exact ⟨t,gate.down,ok,(event_replay_exact _ t gate.down
    (fun i => eq_of_beq (checked.2 i (List.mem_finRange i)))).1⟩

theorem repair_control (m : Trial) :
    (effects m = true ↔ m = .report ∨ m = .election ∨ m = .revision) ∧
    (∀ s, m.intervene true (m.intervene true s) = m.intervene true s) := by
  cases m <;> refine ⟨by decide,?_⟩ <;> rintro ⟨x,y⟩ <;> cases x <;> cases y <;> rfl

theorem feedback_recovery (m : Trial) (active : m = .report ∨ m = .election ∨ m = .revision) :
    (∃ s t : State, s ≠ t ∧ m.intervene true s = m.intervene true t) ∧
    (∀ s, m.postCandidates s = [s]) := by
  rcases active with rfl | rfl | rfl
  · exact ⟨⟨(false,false),(true,false),by decide,rfl⟩,
           fun ⟨x,y⟩ => by cases x <;> cases y <;> rfl⟩
  · exact ⟨⟨(true,false),(true,true),by decide,rfl⟩,
           fun ⟨x,y⟩ => by cases x <;> cases y <;> rfl⟩
  · exact ⟨⟨(true,false),(true,true),by decide,rfl⟩,
           fun ⟨x,y⟩ => by cases x <;> cases y <;> rfl⟩

/-- Distinct chronological interior keys between the initial and final
    observations can only consist of one independently observed middle key. -/
theorem governance_routes (middle : List Nat) (ordered : middle.Pairwise (· < ·))
    (inside : ∀ k ∈ middle, 0 < k ∧ k < 2) : middle = [] ∨ middle = [1] := by
  cases middle with
  | nil => exact Or.inl rfl
  | cons k rest =>
    have hk := inside k (by simp)
    have one : k = 1 := by omega
    cases rest with
    | nil => exact Or.inr (by rw [one])
    | cons j tail =>
      have hj := inside j (by simp)
      have lt := (List.pairwise_cons.mp ordered).1 j (by simp)
      omega

end GAlgebra.Research.Remaining
