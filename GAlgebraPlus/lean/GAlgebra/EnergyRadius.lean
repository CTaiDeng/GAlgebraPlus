import GAlgebra.JointRadius

set_option autoImplicit false

namespace GAlgebra.EnergyRadius

open JointRadius (weighted)

/-- Moving the origin inside a weighted finite list gives the pairwise form of variance. -/
theorem weighted_affine (rows : List (Rat × Rat)) (a b c : Rat) :
    weighted (fun x => a*x^2+b*x+c) rows =
      a*weighted (fun x => x^2) rows + b*weighted id rows +
      c*weighted (fun _ => 1) rows := by
  induction rows with
  | nil => simp [weighted]
  | cons p _ ih =>
    rcases p with ⟨w,x⟩
    simp only [weighted, ih, id_eq]
    grind

theorem pair_variance (rows : List (Rat × Rat))
    (one : weighted (fun _ => 1) rows = 1) :
    weighted (fun y => weighted (fun x => (x-y)^2) rows) rows =
      2*(weighted (fun x => x^2) rows - (weighted id rows)^2) := by
  let m := weighted id rows
  let q := weighted (fun x => x^2) rows
  have eqn : (fun y => weighted (fun x => (x-y)^2) rows) =
      (fun y => 1*y^2+(-2*m)*y+q) := by
    funext y
    rw [JointRadius.shift_square, one]
    dsimp [m,q]
    grind
  rw [eqn, weighted_affine, one]
  dsimp [m,q]
  grind

theorem pair_midpoint (a b : Rat) : (2*a-(a+b))^2=(a-b)^2 ∧
    (2*b-(a+b))^2=(a-b)^2 := by constructor <;> grind

theorem spectral_gap (k p q : Rat) :
    k^2+p*q-(p+q)*k = (k-p)*(k-q) := by grind

theorem adjacent_squares (j k : Nat) : k*k ≤ j*j ∨ (j+1)*(j+1) ≤ k*k := by
  by_cases h : k ≤ j
  · exact Or.inl (Nat.mul_le_mul h h)
  · have h' : j+1 ≤ k := by omega
    exact Or.inr (Nat.mul_le_mul h' h')

theorem completed_filter (a b k x y z : Rat)
    (stationary : (a*k^2+b)*z=b*y) :
    a*k^2*x^2+b*(x-y)^2 =
    (a*k^2+b)*(x-z)^2 + a*k^2*z^2+b*(z-y)^2 := by
  grind

theorem chord_mix (p q th : Rat) :
    (p+q)*(th*q+(1-th)*p)*p*q =
    p^2*q^2 + p*q*(th*q^2+(1-th)*p^2) := by grind

theorem tail_slope (t x : Rat) : 4*x*(t-x)=t^2-(2*x-t)^2 := by grind

theorem gram_split (a b c t : Rat) :
    (a+b-2*c)*(a*t^2+b*(1-t)^2+2*c*t*(1-t)) =
      a*b-c^2+((a+b-2*c)*t-(b-c))^2 := by grind

theorem pair_excess (a r : Rat) :
    a*(r*(a-1)+2)-r*a*(a-1)=2*a := by grind

theorem missing_pair_weights (a r : Rat) :
    2*a+(r-2)*(a-1)=r*(a-1)+2 := by grind

theorem energy_window (v w b e : Rat)
    (low : v ≤ b-e) (high : b+e < w) (nonneg : 0 ≤ e) :
    v ≤ b ∧ b < w := by grind

end GAlgebra.EnergyRadius
