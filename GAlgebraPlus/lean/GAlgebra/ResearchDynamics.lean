import GAlgebra.Coverage

set_option autoImplicit false
namespace GAlgebra.Research

theorem poisson_mode (eigenvalue rhs : Rat) (positive : 0 < eigenvalue) :
    (rhs / eigenvalue) * eigenvalue = rhs :=
  Rat.div_mul_cancel (Rat.ne_of_gt positive)

/-- A shear with one velocity component and zero derivative in that direction. -/
theorem shear_advection (u dy dz : Rat) :
    u*0 + 0*dy + 0*dz = 0 := by grind

theorem planar_transport (u v w dx dy : Rat) :
    u*dx + v*dy + w*0 = u*dx + v*dy := by grind

theorem elliptic_segment (lower upper a b s : Rat) (ha : lower ≤ a ∧ a ≤ upper)
    (hb : lower ≤ b ∧ b ≤ upper) (hs : 0 ≤ s ∧ s ≤ 1) :
    lower ≤ (1-s)*a + s*b ∧ (1-s)*a + s*b ≤ upper := by
  have hc : 0 ≤ 1-s := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left ha.1 hc
  have h₂ := Rat.mul_le_mul_of_nonneg_left ha.2 hc
  have h₃ := Rat.mul_le_mul_of_nonneg_left hb.1 hs.1
  have h₄ := Rat.mul_le_mul_of_nonneg_left hb.2 hs.1
  grind

theorem entropy_first_moment (moment entropy cost t : Rat) (pos : 0 < t)
    (bound : moment*t ≤ entropy + cost*t^2) (budget : entropy ≤ t^2) :
    moment ≤ (1+cost)*t := by
  apply Rat.le_of_mul_le_mul_right _ pos
  grind

/-- Toggle one optional graph edge. Each pair contributes opposite weights. -/
theorem optional_edge_cancellation {I : Type _} (without : List I) (weight : I → Int) :
    (without.map weight).sum + (without.map (fun i => -(weight i))).sum = 0 := by
  induction without with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Squared norm of one coercive iteration. The bounds are uniform in the input. -/
theorem coercive_step (energy inner square alpha bound step : Rat)
    (coercive : alpha*energy ≤ inner) (bounded : square ≤ bound*energy)
    (positive : 0 ≤ step) :
    energy - 2*step*inner + step^2*square ≤ (1-2*step*alpha+step^2*bound)*energy := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left coercive (show 0 ≤ 2*step by grind)
  have square_pos : 0 ≤ step*step := Rat.mul_nonneg positive positive
  have h₂ := Rat.mul_le_mul_of_nonneg_left bounded square_pos
  grind

theorem residues_close {A : Type _} [Abelian A] (residues : List A) :
    finiteSum id (residues ++ [-finiteSum id residues]) = 0 := by
  simp [finiteSum_append, finiteSum]

abbrev Column4 := Int × Int × Int × Int

def firstMonodromy : Column4 → Column4
  | (a,b,c,d) => (a+b,b+c,c+d,d)

def secondMonodromy : Column4 → Column4
  | (a,b,c,d) => (3*a+b+c-d,-4*a-b+c+2*d,3*c+d,-4*c-d)

def thirdMonodromy : Column4 → Column4
  | (a,b,c,d) => (-a+2*c-d,4*a-b+d,-c,4*c-d)

private def shifted (action : Column4 → Column4) (eigenvalue : Int) (v : Column4) : Column4 :=
  let (a,b,c,d) := v
  let (p,q,r,s) := action v
  (p-eigenvalue*a,q-eigenvalue*b,r-eigenvalue*c,s-eigenvalue*d)

private def cubeOnOnes (action : Column4 → Column4) (eigenvalue : Int) : Column4 :=
  let n := shifted action eigenvalue
  n (n (n (1,1,1,1)))

theorem monodromy_product (v : Column4) :
    firstMonodromy (secondMonodromy (thirdMonodromy v)) = v := by
  obtain ⟨a,b,c,d⟩ := v
  simp only [firstMonodromy, secondMonodromy, thirdMonodromy, Prod.mk.injEq]
  omega

theorem monodromy_jordan_cubes :
    cubeOnOnes firstMonodromy 1 = (1,0,0,0) ∧
    cubeOnOnes secondMonodromy 1 = (9,-18,0,0) ∧
    cubeOnOnes thirdMonodromy (-1) = (0,-16,0,0) := by decide

theorem midpoint_deficit (a b mid infimum penalty eps : Rat)
    (lower : infimum ≤ mid) (convex : 2*mid + 2*penalty ≤ a+b)
    (nearA : a ≤ infimum+eps) (nearB : b ≤ infimum+eps) : penalty ≤ eps := by grind

/-- For two equal-weight microscopic states this is exactly the loss of
    squared norm on averaging. No trajectory or mixing assumption is used. -/
theorem pair_averaging_loss (x y : Rat) :
    2*(x*x+y*y) - (x+y)^2 = (x-y)^2 := by grind

private theorem solve_add {A : Type _} [Abelian A] (a b c : A) :
    a+b=c ↔ b=(-a)+c := by
  constructor
  · rintro rfl
    simp [← Abelian.assoc]
  · rintro rfl
    simp [← Abelian.assoc]

/-- Exact elimination of a complementary block. Coupling can be arbitrarily
    large; only the eliminated block needs a two-sided inverse. -/
theorem schur_fibre {U W : Type _} [Abelian U] [Abelian W]
    (a : U → U) (b : W → U) (c : U → W) (d inverse : W → W)
    (left : ∀ v, inverse (d v) = v) (right : ∀ t, d (inverse t) = t)
    (u : U) (v : W) (f : U) (g : W) :
    (a u + b v = f ∧ c u + d v = g) ↔
    (a u + b (inverse (-(c u)+g)) = f ∧ v = inverse (-(c u)+g)) := by
  constructor
  · rintro ⟨first, second⟩
    have hv := congrArg inverse ((solve_add _ _ _).mp second)
    rw [left] at hv
    exact ⟨hv ▸ first, hv⟩
  · rintro ⟨first, rfl⟩
    exact ⟨first, (solve_add _ _ _).mpr (right _)⟩

def orbitSum (read : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => orbitSum read n + read n

/-- All orbit lengths, with an explicit primitive from the partial sums. -/
theorem periodic_coboundary (read : Nat → Int) (n : Nat) :
    (∃ g : Nat → Int, g n = g 0 ∧ ∀ i < n, g (i+1)-g i = read i) ↔
    orbitSum read n = 0 := by
  constructor
  · rintro ⟨g, closes, steps⟩
    have telescopes (k : Nat) (hk : k ≤ n) : orbitSum read k = g k - g 0 := by
      induction k with
      | zero => simp [orbitSum]
      | succ k ih =>
        have h₁ := steps k (by omega)
        have h₂ := ih (by omega)
        simp only [orbitSum]; omega
    rw [telescopes n (by omega), closes]; omega
  · intro h
    exact ⟨orbitSum read, h, fun i _ => by simp only [orbitSum]; omega⟩

/-- A failed tower law produces a residual invisible to the first observer
    and visible to the transported second observer. -/
theorem observation_tower_iff {A : Type _} [Abelian A] (p q : AddMap A A)
    (projection : ∀ x, p (p x) = p x) :
    (∀ x, p x = 0 → q x = 0) ↔ ∀ x, q (p x) = q x := by
  constructor
  · intro h x
    have residual : p (x + -(p x)) = 0 := by simp [projection]
    have invisible := h _ residual
    exact (Abelian.eq_of_difference_zero (by simpa using invisible)).symm
  · intro h x hx
    rw [← h x, hx, q.map_zero]

theorem baker_dyadic_counts (m j : Nat) :
    2^(j-m) * 2^m = 2^j * 2^(m-j) ∧ m-(m-j) = min j m := by
  constructor
  · rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  · omega

theorem singular_schur_fibre {U W : Type _} [Abelian U] [Abelian W]
    (a : U → U) (b : W → U) (c : U → W) (d : AddMap W W) (s : W → W)
    (innerInverse : ∀ w, d (s (d w)) = d w) (u : U) (v : W) (f : U) (g : W) :
    let r := -(c u) + g
    (a u + b v = f ∧ c u + d v = g) ↔
      d (s r) = r ∧ ∃ k, d k = 0 ∧ v = s r + k ∧ a u + b (s r + k) = f := by
  dsimp only
  constructor
  · rintro ⟨first, second⟩
    have hv := (solve_add _ _ _).mp second
    rw [← hv]
    have kernel : d (-(s (d v)) + v) = 0 := by simp [innerInverse]
    have back : s (d v) + (-(s (d v)) + v) = v := by simp [← Abelian.assoc]
    exact ⟨innerInverse v, -(s (d v)) + v, kernel, back.symm, by rw [back]; exact first⟩
  · rintro ⟨compatible, k, hk, rfl, first⟩
    exact ⟨first, (solve_add _ _ _).mpr (by simp [hk, compatible])⟩

section DoubleWell
open Lean.Grind Std
variable {R : Type _} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem well_barrier (p q e : R) (kinetic : 0 ≤ p*p)
    (energy : p*p + 2*(q*q-1)^2 = 2*e) (low : e < 1) : q ≠ 0 := by
  intro h
  rw [h] at energy
  grind
end DoubleWell

theorem well_reflection {R : Type _} [Lean.Grind.CommRing R] (p q : R) :
    (-p)*(-p) + 2*((-q)*(-q)-1)^2 = p*p + 2*(q*q-1)^2 := by grind

/-- Tangent defect in the analytic but degenerate quartic gradient energy. -/
theorem quartic_flux_defect {R : Type _} [Lean.Grind.CommRing R] (x y : R) :
    y^4 - x^4 - 4*x^3*(y-x) = (y-x)^2*((y+x)^2 + 2*x^2) := by grind

theorem adjoint_range_functional {Y H K : Type _} [Abelian Y] [Abelian H] [Abelian K]
    (adj : AddMap Y H) (load : AddMap Y K)
    (annihilates : ∀ y, adj y = 0 → load y = 0) (point : H)
    (inRange : ∃ y, adj y = point) :
    ∃ value, (∀ y, adj y = point → load y = value) ∧
      ∀ v, (∀ y, adj y = point → load y = v) → v = value := by
  obtain ⟨x, hx⟩ := inRange
  refine ⟨load x, ?_, fun v h => (h x hx).symm⟩
  intro y hy
  have hz : adj (y + -x) = 0 := by simp [hy, hx]
  exact Abelian.eq_of_difference_zero (by simpa using annihilates _ hz)

theorem two_well_mixture (s : Rat) (lower : -1 ≤ s) (upper : s ≤ 1) :
    let plus := (1+s)/2
    let minus := (1-s)/2
    0 ≤ plus ∧ 0 ≤ minus ∧ plus+minus=1 ∧ plus-minus=s := by
  dsimp only
  grind

/-- Absorption at all times with the same strictly positive viscosity margin. -/
theorem critical_energy_absorption (nu c b current integral energy initial : Rat)
    (positive : 0 ≤ c) (small : c*b < nu) (below : current ≤ b) (dissipation : 0 ≤ integral)
    (estimate : energy + 2*nu*integral ≤ initial + 2*(c*current)*integral) :
    0 < nu-c*b ∧ energy + 2*(nu-c*b)*integral ≤ initial := by
  have h := Rat.mul_le_mul_of_nonneg_left below positive
  have h' := Rat.mul_le_mul_of_nonneg_right h dissipation
  grind

private def spinPairs : List Int → Int
  | [] => 0
  | s :: tail => s*tail.sum + spinPairs tail

theorem magnetization_pair_energy (spins : List Int) (unit : ∀ s ∈ spins, s*s=1) :
    spins.sum^2 = (spins.length : Int) + 2*spinPairs spins := by
  induction spins with
  | nil => decide
  | cons s tail ih =>
    have square := unit s (by simp)
    have remaining := ih (fun t ht => unit t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons, spinPairs, Int.natCast_succ]
    grind

/-- Two measured perturbation terms, including the cross term. This is
    the Young inequality used with the square-root residual and viscosity. -/
theorem residual_young {R : Type _} [Lean.Grind.CommRing R] (z a b : R) :
    (z-2*a)^2 + (z-2*b)^2 = 2*z^2 - 4*(a+b)*z + 4*(a^2+b^2) := by grind

theorem residual_first_crossing {T : Type _} (energy : T → Rat) (budget radius : Rat)
    (inside : budget < radius)
    (bound : ∀ t, energy t = radius → energy t ≤ budget)
    (first : ∀ t, radius ≤ energy t → ∃ s, energy s = radius) :
    ∀ t, energy t < radius := by
  intro t
  by_cases h : radius ≤ energy t
  · obtain ⟨s, hs⟩ := first t h
    have contradiction := bound s hs
    grind
  · grind

/-- An approximate minimizer and a continuous constraint are recovered
    at one and the same limit by closed sublevels, including the boundary. -/
theorem closed_sublevel_readback {X I : Type _} (closedTests : I → X → Prop)
    (admissible : X → Prop) (cost : X → Rat) (lower : Rat) (x : X)
    (closed : ∀ i, closedTests i x) (boundary : (∀ i, closedTests i x) → admissible x)
    (lowerBound : ∀ y, admissible y → lower ≤ cost y)
    (sublevels : ∀ e : Rat, 0 < e → cost x ≤ lower+e) :
    admissible x ∧ cost x = lower ∧ ∀ y, admissible y → cost x ≤ cost y := by
  have ax := boundary closed
  have lo := lowerBound x ax
  have hi : cost x ≤ lower := by
    by_cases h : lower < cost x
    · have bad := sublevels ((cost x-lower)/2) (by grind)
      grind
    · grind
  exact ⟨ax, by grind, fun y hy => by have h := lowerBound y hy; grind⟩

/-- Each branch of the squared projection discrepancy is measured on the
    same original input. Cross terms cancel without a commutation assumption. -/
theorem projection_square_split {V : Type _} [Abelian V] (p q : AddMap V V)
    (pp : ∀ x, p (p x) = p x) (qq : ∀ x, q (q x) = q x) (x : V) :
    let diff := fun v => p v + -(q v)
    diff (diff x) = (p x + -(p (q (p x)))) +
      ((q (x + -(p x))) + -(p (q (x + -(p x))))) := by
  dsimp only
  simp only [AddMap.map_add, AddMap.map_neg, pp, qq, Abelian.neg_add_rev, Abelian.neg_neg]
  letI : Std.Associative ((·+·) : V → V → V) := ⟨Abelian.assoc⟩
  letI : Std.Commutative ((·+·) : V → V → V) := ⟨Abelian.comm⟩
  calc
    _ = ((p x + -(p (q x))) + (q x + -(q (p x)))) +
        (-(p (q (p x))) + p (q (p x))) := by rw [Abelian.neg_add, Abelian.add_zero]
    _ = _ := by ac_rfl

private def geomPrefix {R : Type _} [Lean.Grind.CommRing R] (z : R) : Nat → R
  | 0 => 0
  | n+1 => geomPrefix z n + z^n

theorem coefficient_geometric_tail {R : Type _} [Lean.Grind.CommRing R]
    (z : R) (start length : Nat) :
    (1-z)*(z^start * geomPrefix z length) = z^start - z^(start+length) := by
  induction length with
  | zero => simp only [geomPrefix, Nat.add_zero]; grind
  | succ n ih =>
    rw [geomPrefix, Nat.add_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_add] at *
    grind

/-- A proper ultrafilter containing a finite union of balls chooses
    one of the original centres. No countability of the constraints is used. -/
theorem finite_filter_center {X : Type _} (large : (X → Prop) → Prop)
    (empty : ¬ large (fun _ => False))
    (split : ∀ a b : X → Prop, large (fun x => a x ∨ b x) → large a ∨ large b)
    (near : X → X → Prop) (centers : List X)
    (covered : large (fun x => ∃ c ∈ centers, near x c)) :
    ∃ c ∈ centers, large (fun x => near x c) := by
  induction centers with
  | nil => simp at covered; exact (empty covered).elim
  | cons c cs ih =>
    have union : (fun x => ∃ y ∈ c :: cs, near x y) =
        (fun x => near x c ∨ ∃ y ∈ cs, near x y) := by
      funext x
      apply propext
      simp
    rw [union] at covered
    rcases split _ _ covered with head | tail
    · exact ⟨c, by simp, head⟩
    · obtain ⟨y, hy, ok⟩ := ih tail
      exact ⟨y, by simp [hy], ok⟩

/-- Equality of all source Gram pairings makes the map between generated
    vectors single valued whenever zero norm detects zero in the target. -/
theorem spectral_gram_descends {S H K : Type _} [Abelian S] [Abelian H] [Abelian K]
    (first : AddMap S H) (second : AddMap S K) (normH : H → Rat) (normK : K → Rat)
    (zero : normH 0 = 0) (faithful : ∀ v, normK v = 0 → v = 0)
    (gram : ∀ s, normK (second s) = normH (first s)) (a b : S)
    (same : first a = first b) : second a = second b := by
  have null : first (a + -b) = 0 := by simp [same]
  have vanishes := faithful _ ((gram (a + -b)).trans (null ▸ zero))
  exact Abelian.eq_of_difference_zero (by simpa using vanishes)

theorem invariant_component_projection {V : Type _} [Abelian V] (p q : AddMap V V)
    (pp : ∀ x, p (p x) = p x) (qq : ∀ x, q (q x) = q x)
    (pq : ∀ x, p (q x) = q x) (qp : ∀ x, q (p x) = q x) (x : V) :
    let diff := fun v => p v + -(q v)
    diff (diff x) = diff x := by
  dsimp only
  simp [pp, qq, pq, qp]

end GAlgebra.Research
