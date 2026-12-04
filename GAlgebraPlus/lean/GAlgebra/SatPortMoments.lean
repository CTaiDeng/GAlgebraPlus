import GAlgebra.SatMedianResidual

namespace GAlgebra.SatReadback.PortMoments

open Eikonal

/-- A seven-vertex signed switch is evaluated on the same assignment as its exterior. -/
theorem port_writeback {X : Type} (outer : X → Prop) (a b c d e f g : X → Bool) (x : X) :
    (outer x ∧ MedianResidual.fanoOpen (a x) (b x) (c x) (d x) (e x) (f x) (g x)=true) ↔
    ((outer x ∧ MedianResidual.fanoOpen (a x) (b x) (c x) (d x) (e x) (f x) (g x)=true) ∧
      a x=b x ∧ b x=c x) := by
  exact ⟨fun h => ⟨h,(MedianResidual.fano_projection ..).mp ⟨_,_,_,_,h.2⟩⟩, And.left⟩

/-- A complement-closed two-terminal relation is specified by its two relative-bit fibres. -/
theorem pair_fibre (R : Bool → Bool → Prop) (flip : ∀ a b, R a b ↔ R (!a) (!b)) (a b : Bool) :
    R a b ↔ R false (a ^^ b) := by
  cases a <;> cases b <;> simp [flip true false,flip true true]

def weightedLoss {X : Type} (loss : X → Nat) : List (Nat × X) → Nat
  | [] => 0
  | (w,x)::xs => w * loss x + weightedLoss loss xs

theorem face_support {X : Type} (loss : X → Nat) (xs : List (Nat × X)) :
    weightedLoss loss xs=0 ↔ ∀ p∈xs, p.1=0 ∨ loss p.2=0 := by
  induction xs with
  | nil => simp [weightedLoss]
  | cons p xs ih =>
    obtain ⟨w,x⟩ := p
    simp [weightedLoss,Nat.add_eq_zero_iff,Nat.mul_eq_zero,ih]

theorem face_readback {X : Type} (loss : X → Nat) :
    (∃ xs : List (Nat × X), (∃ p∈xs, p.1≠0) ∧ weightedLoss loss xs=0) ↔ ∃ x, loss x=0 := by
  constructor
  · rintro ⟨xs,⟨p,hp,active⟩,zero⟩
    exact ⟨p.2,((face_support loss xs).mp zero p hp).resolve_left active⟩
  · rintro ⟨x,h⟩
    exact ⟨[(1,x)],⟨(1,x),by simp,Nat.one_ne_zero⟩,by simp [weightedLoss,h]⟩

def pairProduct (a b : Bool) : Int := MedianResidual.spin a * MedianResidual.spin b

theorem triangle_moment (a b c : Bool) :
    1 + pairProduct a b + pairProduct a c + pairProduct b c =
      (if MedianResidual.Mixed a b c then 0 else 4) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Integer-scaled radial counts for radius six. Squared weights have scale 4^12. -/
def wave (r : Nat) : Int := (-1:Int)^r * 4^(6-r)

def radiusNorm : Int := wave 0 ^ 2 + ((List.range 6).map (fun k =>
  18 * 16^k * (wave (k+1))^2)).sum

def edgeOverlap : Int := ((List.range 6).map (fun k =>
  16^k * (2 * wave k * wave (k+1) + (wave (k+1))^2))).sum

theorem radial_counts : 4*radiusNorm=31*(4:Int)^12 ∧ 8*edgeOverlap= -21*(4:Int)^12 ∧
    4*(18*(radiusNorm+3*edgeOverlap))= -9*(4:Int)^12 := by decide

theorem signed_three_law (a b c : Bool) :
    (if a=b then (1:Int) else -1) + (if a=c then 1 else -1) + (if b=c then 1 else -1) =
    (if MedianResidual.Mixed a b c then -1 else 3) := by
  cases a <;> cases b <;> cases c <;> decide

structure Step where
  refs : List Nat
  clause : Clause
  deriving Inhabited

def parents (f : Formula) (s : Step) := s.refs.filterMap (fun i => f[i]?)

def opposite (c : Clause) : Formula := c.map (fun l => [(l.1,!l.2)])

private theorem opposites (x : Assignment) (c : Clause) (fail : evalClause x c=false) :
    (opposite c).all (evalClause x)=true := by
  apply List.all_eq_true.mpr
  intro row member
  obtain ⟨⟨v,b⟩,hc,rfl⟩ := List.mem_map.mp member
  have rejected := List.any_eq_false.mp fail (v,b) hc
  cases h : x v <;> cases b <;> simp [evalClause,h] at *

def accepts (f : Formula) (s : Step) :=
  let q := parents f s ++ opposite s.clause
  s.refs.all (· < f.length) && (variables q).length≤7 && Boundary.local? 7 q==some false

theorem step_read (f : Formula) (s : Step) (x : Assignment) (pass : accepts f s=true)
    (model : ModelCode.Model f x) : evalClause x s.clause=true := by
  have verdict : Boundary.local? 7 (parents f s ++ opposite s.clause)=some false :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp pass).2
  cases h : evalClause x s.clause with
  | true => rfl
  | false =>
    have left : (parents f s).all (evalClause x)=true := by
      apply List.all_eq_true.mpr
      intro row hr
      obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hr
      exact List.all_eq_true.mp model _ (List.mem_of_getElem? hi)
    have no := (Boundary.local_sound _ _ verdict).mpr
      ⟨x,by
        change (parents f s ++ opposite s.clause).all (evalClause x)=true
        rw [List.all_append,left,opposites x s.clause h]
        rfl⟩
    contradiction

def replay (f : Formula) : List Step → Bool
  | [] => f.contains []
  | s::tail => accepts f s && replay (s.clause::f) tail

theorem replay_read (f : Formula) (steps : List Step) (good : replay f steps=true) :
    ¬CutEnergy.HasModel f := by
  induction steps generalizing f with
  | nil =>
    rintro ⟨x,h⟩
    have hit := List.all_eq_true.mp h [] (List.contains_iff_mem.mp good)
    contradiction
  | cons s ss ih =>
    rintro ⟨x,h⟩
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp good
    exact ih _ tail ⟨x,by simpa [ModelCode.Model,step_read f s x ok h] using h⟩

/-- A fresh raw word, or a sequence of locally entailed clauses ending in the empty clause. -/
def check? (f : Formula) (ones : Option (List Nat)) (steps : List Step) : Option Bool :=
  match ones with
  | some w => if f.all (evalClause w.contains) then some true else none
  | none => if replay f steps then some false else none

theorem check_read (f : Formula) (ones : Option (List Nat)) (steps : List Step) (b : Bool)
    (done : check? f ones steps=some b) : (b=true ↔ CutEnergy.HasModel f) := by
  cases ones with
  | none =>
    cases h : replay f steps <;> simp [check?,h] at done
    subst b
    exact ⟨by simp,fun hm => False.elim (replay_read _ _ h hm)⟩
  | some w =>
    cases h : f.all (evalClause w.contains) <;> simp [check?,h] at done
    subst b
    exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩

end GAlgebra.SatReadback.PortMoments
