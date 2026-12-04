import GAlgebra.SatSixTypes

namespace GAlgebra.SatReadback.SixTypes

open Eikonal AffineJoin

/-- Universal projection is the order dual of existential projection. -/
def allField (n : Nat) (g : Bits n → Bool) := !field n (fun x => !g x)

theorem all_equation (n : Nat) (g : Bits (n+1) → Bool) :
    allField (n+1) g = (allField n (fun x => g (false,x)) && allField n (fun x => g (true,x))) := by
  simp [allField,field,Bool.not_or]

theorem all_read (n : Nat) (g : Bits n → Bool) :
    allField n g=true ↔ ∀ x, g x=true := by
  rw [allField,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ field n (fun x => !g x)=true) ↔ _
  rw [field_read]
  simp

theorem product_projection (n : Nat) (g : Bits n → Bool) (b : Bool) :
    field n (fun x => g x && b) = (field n g && b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [field_read,Bool.and_eq_true]
  constructor
  · rintro ⟨x,h,r⟩; exact ⟨⟨x,h⟩,r⟩
  · rintro ⟨⟨x,h⟩,r⟩; exact ⟨x,h,r⟩

theorem transport (n m : Nat) (lift : Bits n → Bits m) (onto : ∀ y, ∃ x, lift x=y)
    (g : Bits n → Bool) (h : Bits m → Bool) (read : ∀ x, g x=h (lift x)) :
    field n g=field m h ∧ allField n g=allField m h := by
  constructor <;> apply Bool.eq_iff_iff.mpr
  · rw [field_read,field_read]
    exact ⟨fun ⟨x,u⟩ => ⟨lift x,(read x).symm.trans u⟩,fun ⟨y,u⟩ => by
      obtain ⟨x,rfl⟩ := onto y; exact ⟨x,(read x).trans u⟩⟩
  · rw [all_read,all_read]
    exact ⟨fun a y => by obtain ⟨x,rfl⟩ := onto y; exact (read x).symm.trans (a x),
      fun a x => (read x).trans (a (lift x))⟩

/-- Each case has its own boundary, projection operators and method receipt.
The two copies of the original coordinates are independently quantified. -/
def target (f : Formula) (d : Option Bool) (k : Kind) : Bool :=
  let n := (variables f).length
  let a := initial f .candidate
  let e := initial f .excluded
  let s := initial f .survivor
  match k with
  | .one => allField n (fun x => !a x)
  | .two => field n (fun x => a x && allField n (fun y => !e y))
  | .threeA => (d==some true) && field n (fun x => e x && field n s)
  | .threeB => d.isNone && field n (fun x => e x && field n s)
  | .fourA => (d==some false) && field n (fun x => a x && allField n (fun y => !s y))
  | .fourB => d.isNone && field n (fun x => a x && allField n (fun y => !s y))

theorem target_iff (f : Formula) (d : Option Bool) (k : Kind) :
    target f d k=true ↔ Original f d k := by
  rw [original_iff]
  cases k <;>
    simp [target,Signature,root,allField,product_projection,and_comm,and_left_comm]

theorem type_one (f : Formula) (d : Option Bool) :
    target f d .one=true ↔ ¬HasCandidate f := target_iff f d .one

theorem type_two (f : Formula) (d : Option Bool) :
    target f d .two=true ↔ HasCandidate f ∧ ¬HasExcluded f := target_iff f d .two

theorem type_three_a (f : Formula) (d : Option Bool) :
    target f d .threeA=true ↔ HasExcluded f ∧ CutEnergy.HasModel f ∧ d=some true := target_iff f d .threeA

theorem type_three_b (f : Formula) (d : Option Bool) :
    target f d .threeB=true ↔ HasExcluded f ∧ CutEnergy.HasModel f ∧ d=none := target_iff f d .threeB

theorem type_four_a (f : Formula) (d : Option Bool) :
    target f d .fourA=true ↔ HasCandidate f ∧ ¬CutEnergy.HasModel f ∧ d=some false := target_iff f d .fourA

theorem type_four_b (f : Formula) (d : Option Bool) :
    target f d .fourB=true ↔ HasCandidate f ∧ ¬CutEnergy.HasModel f ∧ d=none := target_iff f d .fourB

def Kind.frontKnown : Kind → Bool
  | .threeB | .fourB => false
  | _ => true

theorem known_field (f : Formula) (d : Formula → Option Bool) (k : Kind)
    (known : k.frontKnown=true) (good : ∀ b, d f=some b → (b=true ↔ CutEnergy.HasModel f)) :
    front f d=some k ↔ target f (d f) k=true := by
  rw [target_iff,original_iff,← raw_iff f (d f) good]
  constructor
  · exact front_read f d k
  · intro h
    cases gate : front f d with
    | some t => rw [← front_read f d t gate,h]
    | none =>
      have left := remaining f d gate
      rw [h] at left
      cases bit : root f .survivor <;> simp [bit] at left <;> simp [left,Kind.frontKnown] at known

/-- On the residual gate either target bit alone distinguishes the two original cases. -/
theorem residual_fields (f : Formula) (d : Formula → Option Bool)
    (good : ∀ b, d f=some b → (b=true ↔ CutEnergy.HasModel f)) (h : front f d=none) :
    target f (d f) .threeB=root f .survivor ∧ target f (d f) .fourB= !root f .survivor := by
  have same (k : Kind) := (target_iff f (d f) k).trans
    ((original_iff f (d f) k).trans (raw_iff f (d f) good k).symm)
  constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [same,remaining f d h] <;>
    cases root f .survivor <;> decide

/-- A known unresolved formula of each sign turns any source into an actual unresolved input. -/
def route (d : Formula → Option Bool) (yes no f : Formula) : Formula :=
  match front f d with
  | none => f
  | some k => if k.accepts then yes else no

theorem route_read (d : Formula → Option Bool) (yes no f : Formula)
    (sound : ∀ f b, d f=some b → (b=true ↔ CutEnergy.HasModel f))
    (yr : front yes d=none) (nr : front no d=none)
    (hy : CutEnergy.HasModel yes) (hn : ¬CutEnergy.HasModel no) :
    front (route d yes no f) d=none ∧ (CutEnergy.HasModel (route d yes no f) ↔ CutEnergy.HasModel f) := by
  cases g : front f d with
  | none => simp [route,g]
  | some k =>
    have v := accepted_iff f (d f) (sound f)
    rw [front_read _ _ _ g] at v
    cases b : k.accepts
    · have counter : ¬CutEnergy.HasModel f := fun h => Bool.noConfusion (b.symm.trans (v.mpr h))
      simp [route,g,b,nr,hn,counter]
    · have sat := v.mp b
      simp [route,g,b,yr,hy,sat]

end GAlgebra.SatReadback.SixTypes
