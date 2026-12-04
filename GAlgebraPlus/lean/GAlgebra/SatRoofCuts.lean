import GAlgebra.SatCutProjection
import GAlgebra.SatChoiceProjection

namespace GAlgebra.SatReadback.RoofCuts

private def b (x : Bool) : Int := if x then 1 else 0

def pos (x nx y ny : Bool) : Int := b x*(1-b ny) + b y*(1-b nx)
def neg (x nx y ny : Bool) : Int := b x*b y + (1-b nx)*(1-b ny)

theorem paired_read (x y : Bool) :
    pos x (!x) y (!y) = 2*b x*b y ∧ neg x (!x) y (!y) = 2*b x*b y := by
  cases x <;> cases y <;> decide

theorem paired_symmetry (x nx y ny : Bool) :
    pos (!nx) (!x) (!ny) (!y) = pos x nx y ny ∧
    neg (!nx) (!x) (!ny) (!y) = neg x nx y ny := by
  cases x <;> cases nx <;> cases y <;> cases ny <;> decide

theorem clipping_bits (x p q : Bool) (h : (p && q)=false) :
    (((!x || q) && !p) = !((x || p) && !q)) ∧
    (p=true → ((x || p) && !q)=true) ∧ (q=true → ((x || p) && !q)=false) := by
  cases x <;> cases p <;> cases q <;> simp_all

theorem clip_cost {α : Type} (cost : α → Int) (meet join : α → α → α)
    (sub : ∀ a b, cost (meet a b) + cost (join a b) ≤ cost a + cost b)
    (p q x : α) (hp : ∀ y, cost p ≤ cost y) (hq : ∀ y, cost q ≤ cost y) :
    cost (meet (join x p) q) ≤ cost x := by
  have a := sub x p
  have b := hp (meet x p)
  have c := sub (join x p) q
  have d := hq (join (join x p) q)
  omega

theorem minimum_face {α β : Type} (realize : α → β) (q : α → Int) (cut : β → Int)
    (h : ∀ x, cut (realize x)=2*q x) (t : Int) (lower : ∀ z, 2*t ≤ cut z) :
    (∃ x, q x ≤ t) ↔ ∃ x, cut (realize x)=2*t := by
  constructor
  · rintro ⟨x,small⟩
    exact ⟨x, by have := lower (realize x); rw [h] at *; omega⟩
  · rintro ⟨x,eq⟩
    exact ⟨x, by rw [h] at eq; omega⟩

theorem gap_drop (target parent child : Int) (up : parent < child) (live : child ≤ target) :
    (target-child).toNat < (target-parent).toNat := by omega

def mono (x y z : Bool) : Int := if x=y ∧ y=z then 1 else 0

theorem wire_read (x y z : Bool) :
    mono x (!y) z + mono x (!y) (!z) = (if x=y then 0 else 1) := by
  cases x <;> cases y <;> cases z <;> decide

def triangle (x nx y ny z nz : Bool) : Int :=
  2 - (b x+1-b nx) - (b y+1-b ny) - (b z+1-b nz)
    + pos x nx y ny + pos x nx z nz + pos y ny z nz

theorem triangle_bound (x nx y ny z nz : Bool) :
    -1 ≤ triangle x nx y ny z nz ∧ triangle false false false false false false = -1 := by
  cases x <;> cases nx <;> cases y <;> cases ny <;> cases z <;> cases nz <;> decide

def flowWord (a b c d : Int) : List Int := [a,b,-a-b,c,d,-c-d,-a-c,-b-d,a+b+c+d]

def cycles : List (List Int) := Id.run do
  let mut found := []
  for a in ([-1,0,1] : List Int) do
    for v in ([-1,0,1] : List Int) do
      for c in ([-1,0,1] : List Int) do
        for d in ([-1,0,1] : List Int) do
          let w := flowWord a v c d
          if w.any (· != 0) && w.all (fun i => i.natAbs ≤ 1) then found := w :: found
  return found

set_option maxRecDepth 4096 in
theorem cycle_inventory :
    cycles.length=30 ∧ (cycles.filter (fun v => (v.filter (· != 0)).length=4)).length=18 ∧
    (cycles.filter (fun v => (v.filter (· != 0)).length=6)).length=12 := by decide

theorem incidence_obstruction (uses : Nat) (five : 5*4 ≤ uses) (nine : uses ≤ 9*2) : False := by omega

theorem layered_optimal (base target : Int) (increments cross : List Int)
    (h : target-base=increments.sum+cross.sum)
    (hc : ∀ n ∈ increments, 0 ≤ n) (hw : ∀ n ∈ cross, 0 ≤ n) : base ≤ target := by
  have nonneg (xs : List Int) (ok : ∀ n ∈ xs, 0 ≤ n) : 0 ≤ xs.sum := by
    induction xs with
    | nil => decide
    | cons x xs ih =>
      have a := ok x (by simp)
      have b := ih (fun y hy => ok y (by simp [hy]))
      simp only [List.sum_cons]; omega
  have a := nonneg increments hc
  have b := nonneg cross hw
  omega

end GAlgebra.SatReadback.RoofCuts
