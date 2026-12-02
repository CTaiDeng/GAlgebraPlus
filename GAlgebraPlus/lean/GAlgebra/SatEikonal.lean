import GAlgebra.SatReadback

namespace GAlgebra.SatReadback.Eikonal

abbrev Assignment := Nat → Bool
abbrev Field := Assignment → Nat

def flip (i : Nat) (x : Assignment) (v : Nat) : Bool := if v = i then !x v else x v

private theorem flip_twice (i : Nat) (x : Assignment) : flip i (flip i x) = x := by
  funext v
  by_cases h : v = i <;> simp [flip, h]

private theorem flip_swap (i j : Nat) (x : Assignment) : flip j (flip i x) = flip i (flip j x) := by
  funext v
  unfold flip
  split <;> split <;> rfl

/-- One directional step of the min-plus difference equation. -/
def direction (i : Nat) (h : Field) (x : Assignment) : Nat :=
  min (h x) (h (flip i x) + 1)

theorem direction_idem (i : Nat) (h : Field) : direction i (direction i h) = direction i h := by
  funext x
  simp only [direction, flip_twice]
  omega

theorem direction_comm (i j : Nat) (h : Field) :
    direction i (direction j h) = direction j (direction i h) := by
  funext x
  simp only [direction, flip_swap i j]
  omega

/-- The list names the free coordinate directions. Its order does not change the solution. -/
def solve (q : Field) : List Nat → Field
  | [] => q
  | i :: s => direction i (solve q s)

def Equation (q : Field) (u : List Nat → Field) : Prop :=
  u [] = q ∧ ∀ i s, u (i :: s) = direction i (u s)

theorem unique_solution (q : Field) :
    Equation q (solve q) ∧ ∀ u, Equation q u → u = solve q := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro u hu
  funext s
  induction s with
  | nil => exact hu.1
  | cons i s ih => rw [hu.2, ih, solve]

theorem solve_perm (q : Field) {s t : List Nat} (p : s.Perm t) : solve q s = solve q t := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (direction i) ih
  | swap i j s => exact direction_comm j i (solve q s)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def applyFlips : List Nat → Assignment → Assignment
  | [], x => x
  | i :: rest, x => applyFlips rest (flip i x)

/-- A threshold is attained precisely by paying for a subset of coordinate flips. -/
theorem solve_threshold (q : Field) (s : List Nat) (x : Assignment) (k : Nat) :
    solve q s x ≤ k ↔ ∃ edits : List Nat, edits.Sublist s ∧
      q (applyFlips edits x) + edits.length ≤ k := by
  induction s generalizing x k with
  | nil => simp [solve, applyFlips]
  | cons i s ih =>
    change min (solve q s x) (solve q s (flip i x) + 1) ≤ k ↔ _
    constructor
    · intro hit
      by_cases skip : solve q s x ≤ k
      · obtain ⟨a, ha, cost⟩ := (ih x k).mp skip
        exact ⟨a, ha.cons i, cost⟩
      · have take : solve q s (flip i x) ≤ k-1 := by omega
        obtain ⟨a, ha, cost⟩ := (ih (flip i x) (k-1)).mp take
        refine ⟨i :: a, ha.cons_cons i, ?_⟩
        simp only [applyFlips, List.length_cons]
        omega
    · rintro ⟨a, ha, cost⟩
      rcases List.sublist_cons_iff.mp ha with hs | ⟨b, rfl, hb⟩
      · have := (ih x k).mpr ⟨a, hs, cost⟩
        omega
      · simp only [applyFlips, List.length_cons] at cost
        have := (ih (flip i x) (k-1)).mpr ⟨b, hb, by omega⟩
        omega

private theorem unedited (a : List Nat) (x : Assignment) (v : Nat) (h : v ∉ a) :
    applyFlips a x v = x v := by
  induction a generalizing x with
  | nil => rfl
  | cons i s ih =>
    simp only [List.mem_cons, not_or] at h
    exact (ih (flip i x) h.2).trans (by simp [flip, h.1])

private theorem align (s : List Nat) (x y : Assignment) :
    ∃ a : List Nat, a.Sublist s ∧ ∀ v ∈ s, applyFlips a x v = y v := by
  induction s generalizing x with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons i s ih =>
    by_cases old : i ∈ s
    · obtain ⟨a, ha, same⟩ := ih x
      exact ⟨a, ha.cons i, fun v hv => same v ((List.mem_cons.mp hv).elim (fun h => h ▸ old) id)⟩
    · let z := if x i = y i then x else flip i x
      obtain ⟨a, ha, same⟩ := ih z
      have hi : i ∉ a := fun mem => old (ha.subset mem)
      have atHead : z i = y i := by
        cases hx : x i <;> cases hy : y i <;> simp [z, hx, hy, flip]
      have all : ∀ v ∈ i :: s, applyFlips a z v = y v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | ht
        · exact (unedited a z _ hi).trans atHead
        · exact same v ht
      by_cases h : x i = y i
      · exact ⟨a, ha.cons i, by simpa [z, h] using all⟩
      · exact ⟨i :: a, ha.cons_cons i, by simpa [applyFlips, z, h] using all⟩

private theorem models_of_agree (f : Formula) (x y : Assignment)
    (h : ∀ v ∈ variables f, x v = y v) (hy : f.all (evalClause y) = true) :
    f.all (evalClause x) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l, hl, held⟩ := List.any_eq_true.mp (List.all_eq_true.mp hy c hc)
  apply List.any_eq_true.mpr
  refine ⟨l, hl, ?_⟩
  have hv : l.1 ∈ variables f := by
    simp only [variables, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, l, hl, rfl⟩
  simpa only [h l.1 hv] using held

/-- The initial field is a local check of one actual assignment on the raw input. -/
def obstacle (f : Formula) (x : Assignment) : Nat :=
  if f.all (evalClause x) then 0 else (variables f).length + 1

theorem zero_readback (f : Formula) (s : List Nat) (x : Assignment) :
    solve (obstacle f) s x = 0 ↔ f.all (evalClause x) = true := by
  induction s with
  | nil => cases h : f.all (evalClause x) <;> simp [solve, obstacle, h]
  | cons i s ih =>
    change min (solve (obstacle f) s x) (solve (obstacle f) s (flip i x) + 1) = 0 ↔ _
    rw [← ih]
    omega

theorem terminal_readback (f : Formula) (x : Assignment) :
    solve (obstacle f) (variables f) x ≤ (variables f).length ↔
      ∃ y : Assignment, f.all (evalClause y) = true := by
  rw [solve_threshold]
  constructor
  · rintro ⟨a, _, cost⟩
    refine ⟨applyFlips a x, ?_⟩
    cases check : f.all (evalClause (applyFlips a x)) with
    | true => rfl
    | false =>
      simp [obstacle, check] at cost
      omega
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha, same⟩ := align (variables f) x y
    have hm := models_of_agree f _ y same hy
    exact ⟨a, ha, by simpa [obstacle, hm] using ha.length_le⟩

def ResidualEquation (e : Nat) (u : Formula → List Nat → Field) : Prop :=
  ∀ f, residualRegion e f = true → Equation (obstacle f) (u f)

theorem residual_unique (e : Nat) :
    ResidualEquation e (fun f => solve (obstacle f)) ∧
    ∀ u, ResidualEquation e u → ∀ f, residualRegion e f = true → u f = solve (obstacle f) :=
  ⟨fun f _ => (unique_solution (obstacle f)).1,
   fun _ hu f h => (unique_solution _).2 _ (hu f h)⟩

theorem residual_root_readback (e : Nat) (u : Formula → List Nat → Field)
    (hu : ResidualEquation e u) (f : Formula) (hf : residualRegion e f = true) (x : Assignment) :
    u f (variables f) x ≤ (variables f).length ↔ ∃ y, f.all (evalClause y) = true := by
  rw [(residual_unique e).2 u hu f hf]
  exact terminal_readback f x

end GAlgebra.SatReadback.Eikonal
