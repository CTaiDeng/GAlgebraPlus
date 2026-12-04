import GAlgebra.SatMedianFrame

namespace GAlgebra.SatReadback.MedianResidual

open Syndrome

abbrev Mixed (a b c : Bool) := ¬(a=b ∧ b=c)

def pairScore (a b c : Bool) : Nat :=
  (a != b).toNat + (a != c).toNat + (b != c).toNat

theorem pair_score (a b c : Bool) : pairScore a b c = (if Mixed a b c then 2 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

def live (b : Digit) (x : Digit) := x != b

def linearBit (a x : Digit) := (a.1 && x.1) ^^ (a.2 && x.2)

theorem punctured_projection (bad a : Digit) (active : nonzero a=true) (b : Bool) :
    ∃ x : Digit, live bad x=true ∧ linearBit a x=b := by
  obtain ⟨u,v⟩ := a
  obtain ⟨p,q⟩ := bad
  have code : ∃ i j : Bool, live (p,q) (i,j)=true ∧ linearBit (u,v) (i,j)=b := by
    revert active
    cases u <;> cases v <;> cases p <;> cases q <;> cases b <;> decide
  obtain ⟨i,j,h⟩ := code
  exact ⟨(i,j),h⟩

/-- A deleted edge of a critical non-two-colourable triple system enforces equality
of the exposed terminals, with a chosen extension for both possible colours. -/
structure Equalizer (W : Type) where
  holds : Bool → Bool → W → Prop
  same : ∀ a b w, holds a b w → a=b
  fill : Bool → W
  extendsBit : ∀ a, holds a a (fill a)

/-- All occurrences of an original variable lift independently once that variable is fixed. -/
theorem occurrence_lift {I V W : Type} (p : Equalizer W) (source : I → Fin 3 → V)
    (sign : I → Fin 3 → Bool) (x : V → Bool) :
    (∀ i, let y := fun j => x (source i j) ^^ sign i j; Mixed (y 0) (y 1) (y 2)) ↔
    ∃ occ : I → Fin 3 → Bool, ∃ ext : I → Fin 3 → W,
      (∀ i j, p.holds (x (source i j)) (occ i j) (ext i j)) ∧
      (∀ i, let y := fun j => occ i j ^^ sign i j; Mixed (y 0) (y 1) (y 2)) := by
  constructor
  · intro h
    exact ⟨fun i j => x (source i j),fun i j => p.fill (x (source i j)),fun _ _ => p.extendsBit _,h⟩
  · rintro ⟨occ,ext,laws,h⟩ i
    exact (fun eq => by simpa only [eq] using h i)
      (show occ i=(fun j => x (source i j)) from funext fun j => (p.same _ _ _ (laws i j)).symm)

def fanoOpen (a b c d e f g : Bool) : Bool :=
  decide (Mixed a d e ∧ Mixed a f g ∧ Mixed b d f ∧ Mixed b e g ∧ Mixed c d g ∧ Mixed c e f)

theorem fano_projection (a b c : Bool) :
    (∃ d e f g : Bool, fanoOpen a b c d e f g=true) ↔ (a=b ∧ b=c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem fano_closed (a b c d e f g : Bool) :
    ¬(fanoOpen a b c d e f g=true ∧ Mixed a b c) := by
  rintro ⟨h,notAll⟩
  exact notAll ((fano_projection a b c).mp ⟨d,e,f,g,h⟩)

def fanoPort : Equalizer (Bool × Bool × Bool × Bool × Bool) where
  holds a b w := fanoOpen a b w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2=true
  same a b w h := ((fano_projection a b w.1).mp ⟨_,_,_,_,h⟩).1
  fill a := (a,!a,!a,!a,!a)
  extendsBit a := by cases a <;> decide

/-- Two outcomes on the same affine G-PDE, after reducing any raw instance into its residual. -/
theorem image_fields (d : Formula → Option Bool) (phi : Formula → Formula)
    (sound : ∀ f b, d f=some b → (b=true ↔ CutEnergy.HasModel f))
    (deferred : ∀ f, SixTypes.front (phi f) d=none)
    (readback : ∀ f, CutEnergy.HasModel (phi f) ↔ CutEnergy.HasModel f) (f : Formula) :
    (SixTypes.target (phi f) (d (phi f)) .threeB=true ↔ CutEnergy.HasModel f) ∧
    (SixTypes.target (phi f) (d (phi f)) .fourB=true ↔ ¬CutEnergy.HasModel f) := by
  obtain ⟨pos,neg⟩ := SixTypes.residual_fields (phi f) d (sound _) (deferred f)
  have bit := (SixTypes.survivor_read (phi f)).trans (readback f)
  rw [pos,neg]
  exact ⟨bit,by simp [← bit]⟩

abbrev Word3 := Bool × Bool × Bool

def allDifferentFromConstant (w : Word3) := decide (Mixed w.1 w.2.1 w.2.2)

def spin (a : Bool) : Int := if a then -1 else 1

def energy (w : Word3) : Int := (spin w.1 + spin w.2.1 + spin w.2.2)^2

theorem row_energy (w : Word3) : energy w = 1 + (if allDifferentFromConstant w then 0 else 8) := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> decide

theorem total_energy (words : List Word3) :
    (words.map energy).sum = (words.length : Int) +
      8 * ((words.filter (fun w => !allDifferentFromConstant w)).length : Int) := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    cases h : allDifferentFromConstant w <;> simp [row_energy w,h,ih] <;> omega

theorem strict_energy {X : Type} (rows : X → List Word3)
    (strict : ∀ x, ((rows x).length : Int) < ((rows x).map energy).sum) :
    ¬∃ x, (rows x).all allDifferentFromConstant=true := by
  rintro ⟨x,h⟩
  have empty : ((rows x).filter (fun w => !allDifferentFromConstant w))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    simp [List.all_eq_true.mp h w hw]
  have big := strict x
  rw [total_energy,empty] at big
  simp at big

theorem missing_row {X : Type} (rows : X → List Word3) (candidate : X → Word3)
    (strict : ∀ x, (((candidate x)::(rows x)).length : Int) <
      ((((candidate x)::(rows x)).map energy).sum)) (x : X)
    (h : (rows x).all allDifferentFromConstant=true) :
    (candidate x).1=(candidate x).2.1 ∧ (candidate x).2.1=(candidate x).2.2 := by
  apply Classical.byContradiction
  intro unequal
  apply strict_energy (fun z => candidate z::rows z) strict
  exact ⟨x,by simp [allDifferentFromConstant,Mixed,unequal,h]⟩

end GAlgebra.SatReadback.MedianResidual
