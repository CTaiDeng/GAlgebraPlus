import GAlgebra.SatCubicPhase

namespace GAlgebra.SatReadback.QuadraticFibre

open CubicPhase

def gate (a b c h : Bool) : Bool := (h == (a && b)) && !(h && c)

theorem gate_count (a b c : Bool) :
    [false,true].countP (gate a b c) = if a && b && c then 0 else 1 := by
  cases a <;> cases b <;> cases c <;> decide

theorem quotient_root {X U R C : Type} (f : X → C) (g : U → C) (z : C)
    (word : U → R → X) (covers : ∀ x, ∃ u t, word u t = x) (shift : R → C)
    (translation : ∀ u t, f (word u t) = z ↔ g u = shift t) :
    (∃ x, f x = z) ↔ ∃ u t, g u = shift t := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,t,rfl⟩ := covers x
    exact ⟨u,t,(translation u t).mp h⟩
  · rintro ⟨u,t,h⟩
    exact ⟨word u t,(translation u t).mpr h⟩

theorem fibre_count {U : Type} (us : List U) (size : U → Nat) (keep : U → Bool) (weight : Nat)
    (exactSize : ∀ u, size u = if keep u then weight else 0) :
    (us.map size).sum = weight * us.countP keep := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,exactSize]
    cases keep u <;> simp [Nat.mul_add,Nat.add_comm]

def kernel : List Bool → Int
  | [] => 1
  | b::bs => sumBit (fun t => sign (t && b)) * kernel bs

theorem kernel_read (bs : List Bool) :
    kernel bs = if bs.all (!·) then (2:Int)^bs.length else 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : true ∈ bs <;> cases b <;>
      simp [kernel,sumBit,sign,ih,Int.pow_succ,Int.mul_comm,h]

theorem pair_sum (a b c : Bool) :
    sumBit (fun u => sumBit fun v =>
      sign ((u && v) ^^ (u && a) ^^ (v && b) ^^ c)) = 2 * sign ((a && b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cyclic_evaluation {X T : Type} (e : X) (act : T → X → X)
    (orbit : ∀ x, ∃ t, act t e = x) (f g : X → X)
    (hf : ∀ t x, f (act t x) = act t (f x)) (hg : ∀ t x, g (act t x) = act t (g x)) :
    f e = g e → f = g := by
  intro same
  funext x
  obtain ⟨t,rfl⟩ := orbit x
  rw [hf,hg,same]

theorem normalized_root {K : Type} (scale : K → K) (onto : ∀ x, ∃ z, scale z = x)
    (original reduced : K → Prop) (identity : ∀ z, original (scale z) ↔ reduced z) :
    (∃ x, original x) ↔ ∃ z, reduced z := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨z,rfl⟩ := onto x
    exact ⟨z,(identity z).mp h⟩
  · rintro ⟨z,h⟩
    exact ⟨scale z,(identity z).mpr h⟩

def good (inside odd : Bool) := inside && !odd

theorem indicator_read {K : Type} (inside odd : K → Bool) :
    (∃ x, good (inside x) (odd x) = true) ↔ ∃ x, inside x = true ∧ odd x = false := by
  simp [good]

theorem indicator_zero {K : Type} (inside odd : K → Bool) :
    (∀ x, good (inside x) (odd x) = false) ↔ ∀ x, inside x = true → odd x = true := by
  constructor
  · intro h x hx
    have k := h x
    simp [good,hx] at k
    exact k
  · intro h x
    cases hx : inside x with
    | false => simp [good]
    | true => simp [good,h x hx]

theorem sharp_count (parameters : Nat) (odd : Bool) :
    (if odd then 0 else 2 : Nat) * parameters = if odd then 0 else 2 * parameters := by
  cases odd <;> simp

theorem sharp_spectrum (k terms unit : Nat) (positive : 0 < unit)
    (distance : k * unit ≤ terms * unit) : k ≤ terms := by
  exact Nat.le_of_mul_le_mul_right distance positive

end GAlgebra.SatReadback.QuadraticFibre
