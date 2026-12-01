import GAlgebra.ResearchFamilies
import GAlgebra.Core

set_option autoImplicit false
namespace GAlgebra.Research

/-- Rational and algebraic dependence of two logarithms, with the analytic
    independence theorem supplied on the logarithms of algebraic values. -/
theorem logarithm_exclusion {V : Type _} (algebraicExp : V → Prop)
    (rationalLine algebraicLine : V → V → Prop) {u v : V}
    (independence : ∀ a b, algebraicExp a → algebraicExp b →
      ¬ rationalLine a b → ¬ algebraicLine a b)
    (base : algebraicExp u) (irrational : ¬ rationalLine u v)
    (dependent : algebraicLine u v) : ¬ algebraicExp v :=
  fun value => independence u v base value irrational dependent

/-- Count the two sides of the off-diagonal lattice rectangle in reciprocity. -/
theorem reciprocity_count {I : Type _} (a b : I → Nat) (xs : List I)
    (off : ∀ i ∈ xs, a i ≠ b i) :
    (xs.filter (fun i => decide (a i < b i))).length +
      (xs.filter (fun i => decide (b i < a i))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne := off x (by simp)
    have tail := ih (fun i hi => off i (by simp [hi]))
    by_cases h : a x < b x
    · have h' : ¬ b x < a x := by omega
      simp [h, h']; omega
    · have h' : b x < a x := by omega
      simp [h, h']; omega

/-- Lower bound on the size of the high-count set from its second moment. -/
theorem threshold_mass (total low high count second : Rat)
    (split : total = low + high) (nonneg : 0 ≤ total)
    (small : 2*low ≤ total) (secondMoment : high^2 ≤ count*second) :
    total^2 ≤ 4*count*second := by
  have h : total ≤ 2*high := by grind
  have a := Rat.mul_le_mul_of_nonneg_right h nonneg
  have b := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 2*high by grind)
  grind

/-- Homogeneous coordinates avoid any convention for division by zero. -/
theorem norm_conic_coordinates (d s t : Rat) :
    (s*s + d*t*t)^2 - d*(2*s*t)^2 = (s*s - d*t*t)^2 := by grind

theorem norm_conic_inverse (d x y : Rat) (onConic : x*x - d*y*y = 1) :
    (x+1)^2 + d*y*y = 2*x*(x+1) ∧
    (x+1)^2 - d*y*y = 2*(x+1) := by constructor <;> grind

theorem cyclotomic_exponent_composition (m a b k : Nat) :
    (a * ((b*k) % m)) % m = ((a*b)*k) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

/-- Cardinalities in a two-isogeny descent, for the rank-zero fibre. -/
theorem rank_zero_of_two_isogenies (rank : Nat) (index : 2^rank * 4 = 2*2) :
    rank = 0 := by
  cases rank with
  | zero => rfl
  | succ r => rw [Nat.pow_succ] at index; omega

theorem selmer_rank_sandwich (rank torsion sha selmer analytic : Nat)
    (kummer : selmer = rank + torsion + sha)
    (points : analytic ≤ rank) (upper : selmer ≤ analytic + torsion) :
    rank = analytic ∧ sha = 0 := by omega

/-- The extra point is the point at infinity on y² = x³ - x. -/
theorem elliptic_five_points :
    1 + ((List.range 5).flatMap (fun x => (List.range 5).filter
      (fun y => (y*y+x)%5 == (x*x*x)%5))).length = 8 := by decide

private theorem lift_keys {B K : Type _} (read : B → K) (keys : List K)
    (lift : ∀ k ∈ keys, ∃ b, read b = k) :
    ∃ table : List B, table.map read = keys := by
  induction keys with
  | nil => exact ⟨[], rfl⟩
  | cons k ks ih =>
    obtain ⟨b, hb⟩ := lift k (by simp)
    obtain ⟨bs, hbs⟩ := ih (fun j hj => lift j (by simp [hj]))
    exact ⟨b :: bs, by simp [hb, hbs]⟩

/-- A finite dictionary is equivalent to a finite cover of the arithmetic
    image by realised automorphic readings, even for an infinite source set. -/
theorem finite_dictionary_iff {A B K : Type _} (source : A → K) (target : B → K) :
    (∃ table : List B, ∀ a, ∃ b ∈ table, target b = source a) ↔
    ∃ keys : List K, (∀ a, source a ∈ keys) ∧ (∀ k ∈ keys, ∃ b, target b = k) := by
  constructor
  · rintro ⟨table, h⟩
    refine ⟨table.map target, fun a => List.mem_map.mpr (h a), ?_⟩
    intro k hk
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hk
    exact ⟨b, hb⟩
  · rintro ⟨keys, covers, lift⟩
    obtain ⟨table, h⟩ := lift_keys target keys lift
    exact ⟨table, fun a => List.mem_map.mp (h ▸ covers a)⟩

/-- Simultaneous congruence of all outside-S valuations. The coefficients
    encode the difference of divisors in units of n. -/
theorem kummer_valuation_fibre {I : Type _} (n : Int) (v w : I → Int) :
    (∀ i, n ∣ v i - w i) ↔ ∃ k : I → Int, ∀ i, v i = w i + n * k i := by
  classical
  constructor
  · intro h
    refine ⟨fun i => (h i).choose, fun i => ?_⟩
    change v i = w i + n * (h i).choose
    have hi := (h i).choose_spec
    omega
  · rintro ⟨k, h⟩ i
    exact ⟨k i, by have hi := h i; omega⟩

theorem kummer_unit_and_lift {U V C : Type _} [Abelian U] [Abelian V] [Abelian C]
    (unit : AddMap U V) (ideal : AddMap V C) (lift : C → V)
    (sectionLaw : ∀ c, ideal (lift c) = c)
    (kernelUnits : ∀ v, ideal v = 0 → ∃ u, unit u = v) (v : V) :
    ∃ u, v = unit u + lift (ideal v) := by
  have hz : ideal (v + -(lift (ideal v))) = 0 := by simp [sectionLaw]
  obtain ⟨u, hu⟩ := kernelUnits _ hz
  exact ⟨u, by rw [hu, Abelian.assoc, Abelian.neg_add, Abelian.add_zero]⟩

/-- Outside powers of 2, the two real signs distinguish the remaining
    squareclasses in Q(√5). The coordinates are valuation and signs. -/
theorem quadratic_radical_coordinates (minusUnit goldenUnit primeTwo : Bool) :
    (primeTwo = false ∧ minusUnit = false ∧ (minusUnit ^^ goldenUnit) = false) ↔
    (minusUnit = false ∧ goldenUnit = false ∧ primeTwo = false) := by
  cases minusUnit <;> cases goldenUnit <;> cases primeTwo <;> decide

theorem high_rank_parity_gate (analytic algebraic : Nat)
    (rank : algebraic = 2 ∨ algebraic = 3)
    (lowRank : analytic ≤ 1 → algebraic = analytic)
    (sign : analytic % 2 = algebraic % 2) :
    analytic = algebraic ↔ analytic ≤ algebraic := by omega

private def onCurve5077 (x y : Int) := y^2 + y = x^3 - 7*x + 6

set_option exponentiation.threshold 2600 in
set_option maxRecDepth 8192 in
theorem curve5077_data :
    onCurve5077 0 2 ∧ onCurve5077 1 0 ∧ onCurve5077 2 0 ∧
    -8*(-14 : Int)^3-27*25^2 = 5077 ∧
    ((List.range 70).map (· + 2)).all (fun p => 5077 % p != 0) = true ∧
    (6 : Nat)^2538 % 5077 = 5076 := by
  unfold onCurve5077
  decide

theorem euler_phase_square {R : Type _} [Lean.Grind.CommRing R] (c : R) :
    3 + 4*c + (2*c^2-1) = 2*(1+c)^2 := by grind

theorem euler_zero_order (zeroOrder : Nat) (zeroAtBoundary : 0 < zeroOrder) :
    3 < 4*zeroOrder := by omega

private def orbitProduct {R : Type _} [One R] [Mul R] (weight : Nat → R) : Nat → R
  | 0 => 1
  | n+1 => orbitProduct weight n * weight n

/-- Elimination around an unramified weighted Frobenius orbit of any length. -/
theorem weighted_cycle_factor {R : Type _} [Lean.Grind.CommRing R] (t : R)
    (weight coord : Nat → R) (n : Nat)
    (steps : ∀ j < n, coord (j+1) = t * weight j * coord j) (closes : coord n = coord 0) :
    (1 - t^n * orbitProduct weight n) * coord 0 = 0 := by
  have transport (k : Nat) (hk : k ≤ n) : coord k = t^k * orbitProduct weight k * coord 0 := by
    induction k with
    | zero => simp only [orbitProduct]; grind
    | succ k ih =>
      rw [steps k (by omega), ih (by omega), orbitProduct, Lean.Grind.Semiring.pow_succ]
      grind
  have circuit := transport n (by omega)
  rw [closes] at circuit
  grind

theorem cubic_frobenius_at_five :
    (List.range 5).filter (fun x => x^3 % 5 == 2) = [3] ∧ 5 % 3 = 2 := by decide

/-- Adjacent possible exponents of the fourfold height-scale test are
    separated by more than the entire open acceptance window. -/
theorem height_scale_gap (r m : Nat) :
    (4^r < 2*4^m ∧ 4^m < 2*4^r) ↔ r = m := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => decide
    | succ m =>
      have pos : 0 < 4^m := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ, Nat.pow_zero]
      omega
  | succ r ih =>
    cases m with
    | zero =>
      have pos : 0 < 4^r := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ, Nat.pow_zero]
      omega
    | succ m =>
      specialize ih m
      simp only [Nat.pow_succ, Nat.succ.injEq]
      omega

/-- A finite family of actual analytic values separates the conjugates
    exactly when its simultaneous restriction has singleton fibres. -/
theorem artin_separation {G I V : Type _} (value : G → I → V) :
    (∀ g h, (∀ i, value g i = value h i) → g = h) ↔
    ∀ g h, g ≠ h → ∃ i, value g i ≠ value h i := by
  classical
  constructor
  · intro injective g h different
    exact Classical.byContradiction (fun absent =>
      different (injective g h (fun i => Classical.byContradiction (fun hi => absent ⟨i, hi⟩))))
  · intro separates g h agree
    exact Classical.byContradiction (fun different => by
      obtain ⟨i, hi⟩ := separates g h different
      exact hi (agree i))

/-- On a finite list of actual global candidates, a failed full match
    gives one finite collection of separating local observations. -/
theorem finite_partner_tests {A I : Type _} (testPass : A → I → Prop) (pool : List A) :
    (∃ a ∈ pool, ∀ i, testPass a i) ↔
    ∀ tests : List I, ∃ a ∈ pool, ∀ i ∈ tests, testPass a i := by
  classical
  constructor
  · rintro ⟨a, ha, ok⟩ tests
    exact ⟨a, ha, fun i _ => ok i⟩
  · intro finiteTests
    apply Classical.byContradiction
    intro none
    have fails (a : A) (ha : a ∈ pool) : ∃ i, ¬ testPass a i :=
      Classical.byContradiction (fun h => none
        ⟨a, ha, fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)⟩)
    let tests := pool.attach.map (fun x => (fails x.val x.property).choose)
    obtain ⟨a, ha, passes⟩ := finiteTests tests
    have hit : (fails a ha).choose ∈ tests :=
      List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩
    exact (fails a ha).choose_spec (passes _ hit)

section ScaleWindow
open Lean.Grind Std
variable {R : Type _} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem height_window_separation (observed limit : R)
    (spectrum : 4*limit ≤ 1 ∨ limit = 1 ∨ 4 ≤ limit)
    (lower : 2*limit ≤ 3*observed) (upper : 2*observed ≤ 3*limit) :
    (1 < 2*observed ∧ observed < 2) ↔ limit = 1 := by
  rcases spectrum with h | h | h <;> grind
end ScaleWindow

end GAlgebra.Research
