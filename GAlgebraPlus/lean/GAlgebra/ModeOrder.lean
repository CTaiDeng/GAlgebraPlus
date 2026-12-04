import GAlgebra.EnergyRadius

set_option autoImplicit false

namespace GAlgebra.ModeOrder

/-- The new point is no farther from every third point in the specified distance table. -/
def exchange {I : Type} (d : I → I → Rat) (i j : I) : Prop :=
  ∀ k, k ≠ i → k ≠ j → d j k ≤ d i k

theorem exchange_trans {I : Type} {d : I → I → Rat} (symm : ∀ i j, d i j = d j i)
    {i j k : I} (first : exchange d i j) (next : exchange d j k) : exchange d i k := by
  intro x hxi hxk
  by_cases h : x = j
  · subst x
    by_cases eq : i = k
    · subst k; exact Rat.le_refl
    have a := first k (Ne.symm eq) (Ne.symm hxk)
    have b := next i (Ne.symm hxi) eq
    calc
      d k j = d j k := symm k j
      _ ≤ d i k := a
      _ = d k i := symm i k
      _ ≤ d j i := b
      _ = d i j := symm j i
  · exact Rat.le_trans (next x h hxk) (first x hxi h)

theorem variance_order (terms : List (Rat × Rat × Rat))
    (ok : ∀ p ∈ terms, 0 ≤ p.1 ∧ p.2.1 ≤ p.2.2) :
    (terms.map (fun p => p.1 * p.2.1)).sum ≤ (terms.map (fun p => p.1 * p.2.2)).sum := by
  induction terms with
  | nil => simp
  | cons p tail ih =>
    have h := ok p (by simp)
    have ht := ih (fun t mem => ok t (by simp [mem]))
    simp only [List.map_cons, List.sum_cons]
    have summand := Rat.mul_le_mul_of_nonneg_left h.2 h.1
    grind

theorem contact_forced (w dist rest : Rat) (weight : 0 < w) (apart : 0 < dist)
    (remaining : 0 ≤ rest) : ¬w*dist+rest ≤ 0 := by
  have pos := Rat.mul_pos weight apart
  grind

/-- Removing all but the dominant subsets preserves every threshold in both directions. -/
theorem retained_threshold {I : Type} (keep : I → Prop) (energy loss : I → Rat)
    (replace : ∀ i, ∃ j, keep j ∧ energy j ≤ energy i ∧ loss i ≤ loss j) (b a : Rat) :
    (∃ i, energy i ≤ b ∧ a ≤ loss i) ↔ ∃ j, keep j ∧ energy j ≤ b ∧ a ≤ loss j := by
  constructor
  · rintro ⟨i, hi, ha⟩
    obtain ⟨j, ok, cheap, high⟩ := replace i
    exact ⟨j, ok, Rat.le_trans cheap hi, Rat.le_trans ha high⟩
  · rintro ⟨j, _, hb, ha⟩
    exact ⟨j, hb, ha⟩

theorem two_moves (a b c e : Rat) (first : b ≤ a+e) (second : c ≤ b+e) :
    c ≤ a+2*e := by grind

theorem instrument_ball (s a b r : Rat) (gain : 0 < s) (signal : a ≤ r)
    (noise : s*a ≤ b) : a ≤ r ∧ a ≤ b/s := by
  refine ⟨signal, ?_⟩
  apply Rat.le_of_mul_le_mul_right _ gain
  rw [Rat.div_mul_cancel (Rat.ne_of_gt gain)]
  simpa [Rat.mul_comm] using noise

private def adjacent (rook : Bool) (i j : Nat) : Bool := Id.run do
  if i == j then return false
  let x := (j/4 + 4 - i/4) % 4
  let y := (j%4 + 4 - i%4) % 4
  if rook then return x == 0 || y == 0
  return (x == 0 && (y == 1 || y == 3)) || (y == 0 && (x == 1 || x == 3)) ||
    (x == y && (x == 1 || x == 3))

private def points := List.range 16
private def ns (rook : Bool) (i : Nat) := points.filter (adjacent rook i)
private def parameters (rook : Bool) : Bool := points.all fun i =>
  (ns rook i).length == 6 && points.all fun j =>
    i == j || ((ns rook i).filter (adjacent rook j)).length == 2

private def hasFour (rook : Bool) : Bool := points.any fun i =>
  (ns rook i).any fun j => (ns rook i).any fun k => adjacent rook j k &&
    (ns rook i).any fun l => adjacent rook k l && adjacent rook j l

set_option maxRecDepth 30000 in
theorem base_parameters : parameters true = true ∧ parameters false = true := by decide

set_option maxRecDepth 30000 in
theorem base_four : hasFour true = true ∧ hasFour false = false := by decide

theorem twin_diagonal (c d k : Rat) : c*k^2 + (d-c)*k = d*k+c*k*(k-1) := by grind

theorem joined_spectral_floor (b : Rat) : (8*b)*(3*b-1)-(4*b)^2 = 8*b*(b-1) := by grind

theorem opposite_rows (rest tag : Bool) :
    ((rest || tag) && (rest || !tag)) = rest := by cases rest <;> cases tag <;> rfl

end GAlgebra.ModeOrder
