import GAlgebra.SatCapacity
import GAlgebra.TransportBoundary

set_option autoImplicit false

namespace GAlgebra.JointRadius

/-- Finite weighted sums; the same row carries both its weight and its target. -/
def weighted (f : Rat → Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (w,x) :: tail => w * f x + weighted f tail

theorem shift_square (rows : List (Rat × Rat)) (a : Rat) :
    weighted (fun x => (x-a)^2) rows = weighted (fun x => x^2) rows -
      2*a*weighted id rows + a^2 * weighted (fun _ => 1) rows := by
  induction rows with
  | nil => simp [weighted] <;> grind
  | cons p tail ih =>
    rcases p with ⟨w,x⟩
    simp only [weighted, ih, id_eq]
    grind

theorem variance_center (rows : List (Rat × Rat)) (a m : Rat)
    (mass : weighted (fun _ => 1) rows = 1) (mean : weighted id rows = m) :
    weighted (fun x => (x-a)^2) rows =
      weighted (fun x => (x-m)^2) rows + (a-m)^2 := by
  rw [shift_square, shift_square, mass, mean]
  grind

theorem smaller_weight (r w : Rat) (small : r*w ≤ 1) :
    (r-1)*w ≤ 1-w := by grind

theorem dropped_mean (w m x remaining : Rat)
    (bary : m = w*x+(1-w)*remaining) :
    (1-w)*(remaining-m) = w*(m-x) := by grind

theorem deletion_factor (r : Rat) : (r-1)^2 - 1 = r*(r-2) := by grind

theorem telescope_factors (r k : Rat) :
    (r*(r-2))*((r-1)*(k-1))*(k*(r-1)) =
      (r*(k-1))*((r-1)^2)*(k*(r-2)) := by grind

/-- One report coordinate can be shared by a finite set precisely when its
    extreme lower and upper endpoints are ordered. Assumes both are attained. -/
theorem interval_report {I : Type} (S : I → Prop) (lo hi : I → Rat) (a b : I)
    (ha : S a) (hb : S b) (highest : ∀ i, S i → lo i ≤ lo a)
    (lowest : ∀ i, S i → hi b ≤ hi i) :
    (∃ y, ∀ i, S i → lo i ≤ y ∧ y ≤ hi i) ↔ lo a ≤ hi b := by
  constructor
  · rintro ⟨y, h⟩
    exact Rat.le_trans (h a ha).1 (h b hb).2
  · intro h
    exact ⟨lo a, fun i hi' => ⟨highest i hi', Rat.le_trans h (lowest i hi')⟩⟩

/-- Uniform weights on r standard basis vectors give the squared distance to
    their barycentre, with both sides multiplied by r squared. -/
theorem simplex_distance (r : Rat) :
    (r-1)^2+(r-1) = r*(r-1) := by grind

theorem forbidden_coordinate : ¬∃ y : Rat, -1 ≤ 2*y+2 ∧ 2*y+2 ≤ 1 ∧
    -1 ≤ 2*y-2 ∧ 2*y-2 ≤ 1 := by
  rintro ⟨y, _, h, k, _⟩
  grind

theorem two_levels (m : Rat) : (m-1)^2-m*(m-2) = 1 := by grind

open GAlgebra.SatReadback

/-- Coherent literal choices, including repeated and empty source clauses. -/
theorem source_choice (f : Formula) :
    (∃ x : Nat → Bool, ∀ c ∈ f, evalClause x c = true) ↔
    ∃ choose : Clause → Literal, (∀ c ∈ f, choose c ∈ c) ∧
      ∀ c ∈ f, ∀ d ∈ f, (choose c).1 = (choose d).1 → (choose c).2 = (choose d).2 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hit (c : Clause) (hc : c ∈ f) : ∃ l ∈ c, x l.1 = l.2 := by
      simpa [evalClause] using hx c hc
    let choose (c : Clause) : Literal :=
      if hc : c ∈ f then Classical.choose (hit c hc) else (0,false)
    have valid (c : Clause) (hc : c ∈ f) : choose c ∈ c ∧ x (choose c).1 = (choose c).2 := by
      simpa [choose,hc] using Classical.choose_spec (hit c hc)
    refine ⟨choose,fun c hc => (valid c hc).1,?_⟩
    intro c hc d hd same
    exact (valid c hc).2.symm.trans ((congrArg x same).trans (valid d hd).2)
  · rintro ⟨choose, mem, same⟩
    let x (v : Nat) := decide (∃ c ∈ f, (choose c).1 = v ∧ (choose c).2 = true)
    refine ⟨x,?_⟩
    intro c hc
    suffices h : x (choose c).1 = (choose c).2 by
      simpa [evalClause] using (show ∃ l ∈ c, x l.1 = l.2 from ⟨choose c,mem c hc,h⟩)
    cases s : (choose c).2 with
    | true =>
      exact decide_eq_true ⟨c,hc,rfl,s⟩
    | false =>
      apply decide_eq_false
      rintro ⟨d,hd,hdc,t⟩
      have e := same d hd c hc hdc
      rw [t,s] at e
      contradiction

theorem eliminate_one (A : Type) (value : A → Bool → Nat) (bound : Nat) :
    (∀ a b, value a b ≤ bound) ↔ (∀ a, max (value a false) (value a true) ≤ bound) := by
  constructor
  · intro h a
    exact Nat.max_le.mpr ⟨h a false,h a true⟩
  · intro h a b
    have both := Nat.max_le.mp (h a)
    cases b <;> simp_all

end GAlgebra.JointRadius
