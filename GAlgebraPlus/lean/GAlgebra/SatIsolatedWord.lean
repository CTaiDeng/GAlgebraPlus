import GAlgebra.SatExteriorFields

namespace GAlgebra.SatReadback.IsolatedWord

theorem guard_read (t a b c z : Bool) :
    ((!t || a || z) && (!z || !a) && (!z || b || c) && (!z || t)) =
      (decide (z=(t && !a)) && (!t || a || b || c)) := by
  cases t <;> cases a <;> cases b <;> cases c <;> cases z <;> decide

abbrev Triple := Bool × Bool × Bool
def link (r : Triple) := (r.1 != r.2.1).toNat + (r.2.1 != r.2.2).toNat + (r.2.2 != r.1).toNat
def diagonal (w : List Bool) := w.map fun b => (b,b,b)
def penalty (b : Bool) := (!b).toNat
def charge (rs : List Triple) := (rs.map link).sum
def energy (bad : List Bool → Nat) (enabled : List Bool → Bool) (rs : List Triple) :=
  let a := rs.map Prod.fst
  charge rs + bad a + bad (rs.map fun r => r.2.1) + bad (rs.map fun r => r.2.2) + penalty (enabled a)

theorem link_read (r : Triple) : link r = if r.1=r.2.1 ∧ r.1=r.2.2 then 0 else 2 := by
  rcases r with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem agree (rs : List Triple) (h : charge rs≤1) : rs=diagonal (rs.map Prod.fst) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have bound : link r + charge rs ≤ 1 := by simpa [charge] using h
    have rest := ih (by omega)
    have same : r.1=r.2.1 ∧ r.1=r.2.2 := by
      by_cases h : r.1=r.2.1 ∧ r.1=r.2.2
      · exact h
      · simp only [link_read,h,↓reduceIte] at bound
        omega
    rcases r with ⟨a,b,c⟩
    change a=b ∧ a=c at same
    obtain ⟨rfl,rfl⟩ := same
    simpa [diagonal] using congrArg (List.cons (a,a,a)) rest

private theorem charge_diagonal (w : List Bool) : charge (diagonal w)=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [charge,diagonal,link] using ih

theorem diagonal_read (bad : List Bool → Nat) (enabled : List Bool → Bool) (w : List Bool) :
    energy bad enabled (diagonal w) = 3*bad w + penalty (enabled w) := by
  simp only [energy,charge_diagonal]
  simp [diagonal,List.map_map,Function.comp_def]
  omega

theorem low_read (bad : List Bool → Nat) (enabled : List Bool → Bool) (rs : List Triple) :
    energy bad enabled rs ≤ 1 ↔ ∃ w, rs=diagonal w ∧ bad w=0 := by
  constructor
  · intro h
    let w := rs.map Prod.fst
    have s : charge rs ≤ 1 := by dsimp only [energy] at h; omega
    have same := agree rs s
    refine ⟨w,same,?_⟩
    change rs=diagonal w at same
    rw [same,diagonal_read] at h
    omega
  · rintro ⟨w,rfl,zero⟩
    rw [diagonal_read,zero]
    cases enabled w <;> decide

theorem paired_tests {A : Type} (pairs : List (A×A)) (test : A→Bool)
    (swaps : ∀ p∈pairs, (test p.1 != test p.2) = true) :
    (pairs.flatMap fun p => [p.1,p.2]).countP test = pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have opp := swaps p List.mem_cons_self
    have rest := ih (fun r h => swaps r (List.mem_cons_of_mem _ h))
    cases a : test p.1 <;> cases b : test p.2 <;>
      simp_all [List.flatMap_cons]

theorem distance_eighth (h mass changed other : Nat) (paid : h≤mass) (apart : mass≤4*changed) :
    3*(h+mass) ≤ 8*(3*(changed+other)) := by omega

end GAlgebra.SatReadback.IsolatedWord
