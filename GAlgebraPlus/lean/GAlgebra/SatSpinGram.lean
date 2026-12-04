import GAlgebra.SatSignedInterface

namespace GAlgebra.SatReadback.SpinGram

open MedianResidual

abbrev balance (a b c d : Bool) : Prop := spin a + spin b + spin c + spin d = 0

abbrev facets (a b c d : Bool) : Prop :=
  Mixed a b c ∧ Mixed a b d ∧ Mixed a c d ∧ Mixed b c d

theorem facets_iff (a b c d : Bool) : facets a b c d ↔ balance a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fourth_spin (a b c : Bool) : Mixed a b c ↔ ∃ d, balance a b c d := by
  cases a <;> cases b <;> cases c <;> decide

theorem unique_fourth (a b c d e : Bool) (h : balance a b c d) (k : balance a b c e) : d=e := by
  revert h k
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- The scaled ternary Gram determinant on the exact local NAE face. -/
theorem gram_factor (s p q r : Int) (row : p+q+r = -s) :
    s^3+2*p*q*r-s*(p^2+q^2+r^2) = 2*(s+p)*(s+q)*(s+r) := by
  have h : r = -s-p-q := by omega
  rw [h]
  grind

theorem planar_pair (s p q r : Int) (row : p+q+r = -s)
    (plane : s^3+2*p*q*r-s*(p^2+q^2+r^2)=0) : p = -s ∨ q = -s ∨ r = -s := by
  have h := (gram_factor s p q r row).symm.trans plane
  simp only [Int.mul_eq_zero] at h
  omega

theorem opposite_round {V : Type} (neg : V → V) (read : V → Bool)
    (flip : ∀ v, read (neg v) = !(read v)) (a b c : V)
    (pair : a=neg b ∨ a=neg c ∨ b=neg c) : Mixed (read a) (read b) (read c) := by
  have no (v : Bool) : (!v) ≠ v := by cases v <;> decide
  rintro ⟨ab,bc⟩
  rcases pair with h|h|h
  · rw [h,flip] at ab
    exact no _ ab
  · have eq := ab.trans bc
    rw [h,flip] at eq
    exact no _ eq
  · rw [h,flip] at bc
    exact no _ bc

abbrev V := Int × Int × Int
private def norm (v : V) : Int := v.1^2+v.2.1^2+v.2.2^2
private def add (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
private def neg (a : V) : V := (-a.1,-a.2.1,-a.2.2)
private abbrev zeroFour (a b c d : V) := add (add a b) (add c d) = (0,0,0)

theorem six_directions :
    let a : V := (1,1,0); let b : V := (1,-1,0)
    let c : V := (1,0,1); let d : V := (1,0,-1)
    let e : V := (0,1,1); let f : V := (0,1,-1)
    ([a,b,c,d,e,f].map norm = [2,2,2,2,2,2]) ∧
      zeroFour a b (neg c) (neg d) ∧
      zeroFour a (neg b) (neg e) (neg f) ∧ zeroFour c (neg d) (neg e) f := by decide

abbrev wire (x y b c d e f : Bool) : Prop :=
  balance x b (!c) (!d) ∧ balance (!y) (!b) (!e) (!f) ∧ balance c (!d) (!e) f

theorem wire_iff (x y : Bool) : (∃ b c d e f, wire x y b c d e f) ↔ x=y := by
  cases x <;> cases y <;> decide

theorem obstruction (a b c d e f : Bool) :
    ¬ (balance a b (!c) (!d) ∧ balance a (!b) (!e) (!f) ∧ balance c (!d) (!e) f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem signed_row (a b c d : Bool) (h : balance a b c d) : (a ^^ b ^^ c ^^ d)=false := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Local gadgets can share any original names; only their filling is private. -/
theorem common_word {X I K : Type} (R : X → I → Prop) (S : X → I → K → Prop)
    (localRead : ∀ x i, R x i ↔ ∃ k, S x i k) (x : X) :
    (∀ i, R x i) ↔ ∃ f : I → K, ∀ i, S x i (f i) := by
  constructor
  · intro h
    exact ⟨fun i => Classical.choose ((localRead x i).mp (h i)),
      fun i => Classical.choose_spec ((localRead x i).mp (h i))⟩
  · rintro ⟨f,h⟩ i
    exact (localRead x i).mpr ⟨f i,h i⟩

theorem signed_copy (a y sign b c : Bool) (same : y=a) :
    Mixed (y ^^ sign) b c ↔ Mixed (a ^^ sign) b c := by rw [same]

theorem port_charts (x y : Bool) :
    ((x=y) ↔ ((x=false ∧ y=false) ∨ (x=true ∧ y=true))) ∧
    ((x≠y) ↔ ((x=false ∧ y=true) ∨ (x=true ∧ y=false))) := by
  cases x <;> cases y <;> decide

/-- Test independent free coordinates and uniquely lift the same object through the kernel. -/
theorem kernel_section {X Y : Type} (law boolean : X → Prop) (proj : X → Y) (lift : Y → X)
    (sound : ∀ y, law (lift y)) (exactSection : ∀ x, law x → lift (proj x)=x) :
    (∃ x, law x ∧ boolean x) ↔ ∃ y, boolean (lift y) :=
  ⟨fun ⟨x,h,k⟩ => ⟨proj x,by simpa only [exactSection x h] using k⟩,
   fun ⟨y,k⟩ => ⟨lift y,sound y,k⟩⟩

theorem binary_cost (a b : Bool) :
    -4*spin a*spin b = 4-8*(if a=b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem ternary_cost (a b c : Bool) :
    -2*(spin a*spin b+spin a*spin c+spin b*spin c) = 2-8*(if Mixed a b c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> decide

theorem gap_edge (w : Int) (a b c d : Bool) :
    (w*spin c*spin d)*(spin c*spin a-spin d*spin b)^2 =
      2*w*(spin c*spin d-spin a*spin b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [spin] <;> grind

theorem minimum_excludes {X : Type} (V : X → Int) (c : X)
    (gap : ∀ x, 0 ≤ 8*(V x - V c)) (miss : 0 < V c) : ¬ ∃ x, V x=0 := by
  rintro ⟨x,h⟩
  have := gap x
  omega

theorem pair_margin (a b : Bool) : (spin a - spin b)^2 ≤ 4 := by
  cases a <;> cases b <;> decide

theorem integral_margin (loss best scale error : Int) (pos : 0 < scale)
    (gap : 0 ≤ 8*scale*(loss-best) + error) (small : error < 8*scale) : best ≤ loss := by
  by_cases h : best ≤ loss
  · exact h
  · have bound : loss-best ≤ -1 := by omega
    have mul := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ 8*scale by omega)
    omega

end GAlgebra.SatReadback.SpinGram
