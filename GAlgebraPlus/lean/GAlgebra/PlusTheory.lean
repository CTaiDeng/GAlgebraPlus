import GAlgebra.PlusSearch
import GAlgebra.SpectralMoments
import GAlgebra.KineticLimit

set_option autoImplicit false
namespace GAlgebra.Plus

/-- The mathematical endpoint has exact row equations, width and scalar sign conditions. -/
def ScalarSign (x : Rat) (strict : Bool) : Prop := if strict then 0 < x else 0 ≤ x

def EndpointSpec (m : PlusChart) (w : Vec) : Prop :=
  m.strict.length = w.length ∧ (∀ row ∈ m.rows, row.length = w.length) ∧
  m.rows.map (fun row => plusDot row w) = m.rhs ∧
  (∀ entry ∈ w.zip m.strict, ScalarSign entry.1 entry.2) ∧
  (∀ entry ∈ m.guards, ScalarSign entry.1 entry.2)

private theorem sign_correct (x : Rat) (s : Bool) : plusSign x s = true ↔ ScalarSign x s := by
  cases s <;> simp [plusSign, ScalarSign]

private theorem column_signs (w : Vec) (s : List Bool) :
    (w.zipWith plusSign s).all id = true ↔ ∀ p ∈ w.zip s, ScalarSign p.1 p.2 := by
  induction w generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases s with
    | nil => simp
    | cons h t => simp [List.zipWith, List.zip, sign_correct, ih]

theorem accepts_iff (m : PlusChart) (w : Vec) : m.accepts w = true ↔ EndpointSpec m w := by
  simp only [PlusChart.accepts, Bool.and_eq_true]
  rw [column_signs]
  simp only [beq_iff_eq, List.all_eq_true, Prod.forall, sign_correct, EndpointSpec, and_assoc]

/-- Recompute the normal form from the typed input, including its domain checks. -/
def taskAccepts (t : Task) (w : Vec) : Bool :=
  match t.chart with
  | .ok c => c.endpoint.accepts w
  | .error _ => false

def taskHit (t : Task) (w : Vec) : Bool :=
  match t.chart with
  | .ok c => (plusHit (fun _ => c.endpoint)
      (fun _ edge => if edge then w else List.replicate w.length 0) t.family 1).isSome
  | .error _ => false

theorem task_accepts_iff (t : Task) (w : Vec) :
    taskAccepts t w = true ↔ ∃ c, t.chart = .ok c ∧ EndpointSpec c.endpoint w := by
  cases h : t.chart with
  | error e => simp [taskAccepts,h]
  | ok c => simp [taskAccepts,h,accepts_iff]

/-- Completeness of the coordinate map for a fixed input is a separate mathematical hypothesis. -/
structure Readback (t : Task) (M P : Prop) where
  lift : ∀ c w, t.chart = .ok c → EndpointSpec c.endpoint w → M
  project : M → P

theorem checked_readback {t : Task} {c : Chart} {r : Result} {M P : Prop}
    (fixed : t.chart = .ok c) (hit : checkedHit t c r = true) (read : Readback t M P) : P := by
  have accepted : c.endpoint.accepts r.weights = true := by
    simp only [checkedHit, Bool.and_eq_true] at hit
    exact hit.1.1
  exact read.project (read.lift c r.weights fixed ((accepts_iff _ _).mp accepted))

/-- In every row r is the projected residual and d the newly captured direction. -/
theorem orthogonal_energy (pairs : List (Rat × Rat)) (gain : Rat)
    (orthogonal : (pairs.map (fun (r,d) => r*d)).sum = 0) :
    (pairs.map (fun (r,d) => (r+d)^2)).sum - (pairs.map (fun (r,d) => (r+(1-gain)*d)^2)).sum =
      gain*(2-gain)*(pairs.map (fun p => p.2^2)).sum := by
  have expansion (xs : List (Rat × Rat)) :
      (xs.map (fun (r,d) => (r+d)^2)).sum - (xs.map (fun (r,d) => (r+(1-gain)*d)^2)).sum =
        2*gain*(xs.map (fun (r,d) => r*d)).sum + gain*(2-gain)*(xs.map (fun p => p.2^2)).sum := by
    induction xs with
    | nil => simp <;> grind
    | cons a rest ih =>
      obtain ⟨r,d⟩ := a
      simp only [List.map_cons, List.sum_cons]
      grind
  simpa [orthogonal] using expansion pairs

/-- The endpoint itself certifies exactly the two weighted-square tests on the supplied atoms. -/
theorem atomic_weights {atoms : List (Rat × Rat)}
    (pass : ∀ g ∈ atomicGuards atoms, ScalarSign g.margin g.strict) (read : Rat → Rat) :
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => (z*w) * (read z)^2)).sum ∧
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => ((4/9-z)*w) * (read z)^2)).sum := by
  have atPoint (a : Rat × Rat) (ha : a ∈ mergeAtoms atoms) :
      0 ≤ a.1*a.2 ∧ 0 ≤ (4/9-a.1)*a.2 := by
    obtain ⟨z,w⟩ := a
    constructor
    · exact pass ⟨s!"lower@{z}",z*w,false⟩ (List.mem_flatMap.mpr ⟨(z,w),ha,by simp⟩)
    · exact pass ⟨s!"upper@{z}",(4/9-z)*w,false⟩ (List.mem_flatMap.mpr ⟨(z,w),ha,by simp⟩)
  constructor
  · have h := plus_gram_nonnegative ((mergeAtoms atoms).map (fun (z,w) => (z*w,read z))) (by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact (atPoint a ha).1)
    simpa [List.map_map, Function.comp_def] using h
  · have h := plus_gram_nonnegative ((mergeAtoms atoms).map (fun (z,w) => ((4/9-z)*w,read z))) (by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact (atPoint a ha).2)
    simpa [List.map_map, Function.comp_def] using h

theorem atomic_readback (rank : Nat) (fiber : String) (atoms : List (Rat × Rat))
    (hit : taskAccepts (.spectral rank fiber none (.atoms atoms)) [] = true) (read : Rat → Rat) :
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => (z*w) * (read z)^2)).sum ∧
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => ((4/9-z)*w) * (read z)^2)).sum := by
  apply atomic_weights
  by_cases valid : (rank > 0 && hasFiberName fiber) = true
  · simp [taskAccepts, Task.chart, momentChart, require, valid] at hit
    change ((atomicGuards atoms).map (fun g => (g.margin,g.strict))).all
      (fun (x,s) => plusSign x s) = true at hit
    intro g hg
    exact (sign_correct _ _).mp (List.all_eq_true.mp hit _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  · simp [taskAccepts, Task.chart, momentChart, require, valid] at hit
    contradiction

theorem bernstein_lower (x lower : Rat) (unit : 0 ≤ x ∧ x ≤ 1) (n : Nat) (f : Nat → Rat)
    (weights : ∀ i, i ≤ n → lower ≤ f i) : lower ≤ bernsteinAverage x n f := by
  induction n generalizing f with
  | zero => exact weights 0 (Nat.zero_le _)
  | succ n ih =>
    have left := ih f (fun i hi => weights i (by omega))
    have right := ih (fun i => f (i+1)) (fun i hi => weights (i+1) (by omega))
    have a := Rat.mul_le_mul_of_nonneg_left left (show 0 ≤ 1-x by grind)
    have b := Rat.mul_le_mul_of_nonneg_left right unit.1
    simp only [bernsteinAverage]
    grind

/-- All rational radii in the normalized unit interval use the same three exact weights. -/
theorem curl_interval (x : Rat) (h : 1 ≤ x ∧ x ≤ 2) :
    56 ≤ 5*(-88+64*x-8*x^2) - 8*(5-2*x)*(2*x-11) := by
  rw [cubic_poloidal_residual_polynomial]
  have prod := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ 7-x by grind)
  grind

theorem curl_bernstein_identity (u : Rat) :
    8*(1+u)*(8-(1+u)) = 56*(1-u)^2 + 2*80*u*(1-u) + 96*u^2 := by grind

theorem curl_certified :
    taskAccepts (.poloidal 1 2) [56,80,96] = true ∧
    taskAccepts (.poloidal 1 2) [55,80,96] = false := by decide +kernel

theorem curl_old_span (a b : Rat) : ¬ (a = 56 ∧ -2*a = 48 ∧ a+b = -8) := by grind

theorem xi_zero_cutoff : (∀ w, taskAccepts (.spectral 1 "trivial-Q" (some 0) (.xiStage 0)) w = false) ∧
    (4/9 : Rat)*(2/15)-19/135 = -11/135 := by
  constructor
  · intro w
    let task := Task.spectral 1 "trivial-Q" (some 0) (.xiStage 0)
    have bad : (match task.chart with
        | .ok c => c.endpoint.guards.all (fun (x,s) => plusSign x s)
        | .error _ => false) = false := by decide +kernel
    change taskAccepts task w = false
    cases h : task.chart with
    | error _ => simp [taskAccepts,h]
    | ok c =>
      simp only [h] at bad
      simp [taskAccepts,h,PlusChart.accepts,bad]
  · decide +kernel

theorem kinetic_interval (gamma q β right : Rat) (loss : 0 ≤ q) (within : β ≤ right)
    (margin : 0 < gamma-(1+q)*right) : 0 < gamma-(1+q)*β := by
  have h := Rat.mul_le_mul_of_nonneg_left within (show 0 ≤ 1+q by grind)
  grind

theorem signed_enclosure (bounds : List (Rat × Rat × Rat))
    (valid : ∀ a ∈ bounds, a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2) :
    (bounds.map Prod.fst).sum ≤ (bounds.map (fun a => a.2.1)).sum ∧
    (bounds.map (fun a => a.2.1)).sum ≤ (bounds.map (fun a => a.2.2)).sum := by
  induction bounds with
  | nil => decide
  | cons a tail ih =>
    have h := valid a (List.mem_cons_self ..)
    have rest := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    grind

theorem prime_support_iff (xs : List Nat) : 0 < (xs.filter trialPrime).length ↔ ∃ p ∈ xs, TrialPrime p := by
  simp [List.length_pos_iff_exists_mem, trial_prime_correct]

theorem restart_crosses (start finish lifetime : Rat) :
    ScalarSign (start+lifetime-finish) true ↔ finish < start+lifetime := by
  simp [ScalarSign]
  grind

end GAlgebra.Plus
