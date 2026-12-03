import GAlgebra.SatBoundarySolve

namespace GAlgebra.SatReadback.Boundary

open Eikonal CutEnergy

/-- Three distinct private names connect each balanced block to the two
following blocks. Every new positive row has its first literal planted true. -/
def ring (vs : List Nat) : Formula :=
  if vs.length<3 then [] else
    vs.zipIdx.map fun (v,i) =>
      let next := vs[(i+1)%vs.length]?.getD 0
      let after := vs[(i+2)%vs.length]?.getD 0
      [(16*v+1,true),(16*next+4,true),(16*after+5,true)]

theorem ring_of_first (vs : List Nat) (x : Assignment) (first : ∀ v, x (16*v+1)=true) :
    ModelCode.Model (ring vs) x := by
  change (ring vs).all _=true
  unfold ring
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp hc
    apply List.any_eq_true.mpr
    exact ⟨(16*v+1,true),List.mem_cons_self,by simp [first]⟩

theorem ring_model (vs : List Nat) (x : Assignment) : ModelCode.Model (ring vs) (plant x) := by
  apply ring_of_first
  intro v
  have m : (16*v+1)%16=1 := by omega
  simp [plant,m] <;> decide

def coupled (f : Formula) := balancedImage f ++ ring (variables f)

theorem coupled_readback (f : Formula) : CutEnergy.HasModel (coupled f) ↔ CutEnergy.HasModel f := by
  constructor
  · rintro ⟨x,h⟩
    change (balancedImage f ++ ring (variables f)).all _=true at h
    rw [List.all_append,Bool.and_eq_true] at h
    exact (balanced_readback f).mp ⟨x,h.1⟩
  · intro original
    let flip := fun v => !plurality f v
    obtain ⟨x,hx⟩ := (switched_readback flip f).mpr original
    refine ⟨plant x,?_⟩
    change (paddedWith balancedGuard (switched flip f) ++ ring (variables f)).all _=true
    rw [List.all_append,Bool.and_eq_true]
    exact ⟨plant_model _ _ guard_bias.2.2.2 x hx,ring_model _ _⟩

def exposed (k : Nat) := k%16==8 || k%16==13

theorem two_free : balancedGuard.all (fun c => c.any (fun l =>
    decide (1<l.1 ∧ l.1<16 ∧ l.1 ≠ 9 ∧ l.1 ≠ 14) &&
      ((484:Nat).testBit l.1 == l.2)))=true := by decide

/-- Each source name contributes two physical bits. Every joint pattern on
these bits extends when the source has a model. -/
theorem cube_readback (f : Formula) (bits : Assignment) :
    (∃ y, ModelCode.Model (coupled f) y ∧ ∀ k, exposed k=true → y k=bits k) ↔
      CutEnergy.HasModel f := by
  constructor
  · rintro ⟨y,h,_⟩
    exact (coupled_readback f).mp ⟨y,h⟩
  · intro input
    let g := fun v => !plurality f v
    obtain ⟨x,hx⟩ := (switched_readback g f).mpr input
    let y := fun k => if exposed k then bits k else plant x k
    have source (v : Nat) : y (16*v)=x v := by simp [y,exposed,plant]
    refine ⟨y,?_,fun k h => by simp [y,h]⟩
    change ((rename (switched g f) (16*·) ++ _) ++ ring (variables f)).all (evalClause y)=true
    rw [List.all_append,Bool.and_eq_true,List.all_append,Bool.and_eq_true]
    refine ⟨⟨(rename_read ..).mpr (by simpa only [source] using hx),?_⟩,?_⟩
    · apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨v,_,row⟩ := List.mem_flatMap.mp hc
      apply List.all_eq_true.mp _ c row
      apply (rename_read ..).mpr
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨l,hl,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp two_free r hr)
      obtain ⟨range,correct⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨lo,hi,h9,h14⟩ := of_decide_eq_true range
      have klt : l.1-1<16 := by omega
      have modval : (16*v+(l.1-1))%16=l.1-1 := by simp [Nat.add_mod,Nat.mod_eq_of_lt klt]
      have nz : l.1-1 ≠ 0 := by omega
      have n8 : l.1-1 ≠ 8 := by omega
      have n13 : l.1-1 ≠ 13 := by omega
      have ind : l.1-1+1=l.1 := by omega
      apply List.any_eq_true.mpr
      refine ⟨l,hl,?_⟩
      change (y (16*v+(l.1-1))==l.2)=true
      simpa [y,exposed,plant,modval,nz,n8,n13,ind] using correct
    · apply ring_of_first
      intro v
      have m : (16*v+1)%16=1 := by omega
      simp [y,exposed,plant,m] <;> decide

def hardCore (f : Formula) := coupled (linearImage (CubicLift.image f 0))

theorem hard_core_readback (f : Formula) (legal : Direction.Width3 f) :
    CutEnergy.HasModel (hardCore f) ↔ CutEnergy.HasModel f := by
  rw [hardCore,coupled_readback,←balanced_readback]
  exact CutEnergy.hard_readback f legal

theorem hard_cube_readback (f : Formula) (legal : Direction.Width3 f) (bits : Assignment) :
    (∃ x, ModelCode.Model (hardCore f) x ∧ ∀ v, exposed v=true → x v=bits v) ↔
      CutEnergy.HasModel f :=
  (cube_readback _ _).trans ((coupled_readback _).symm.trans (hard_core_readback f legal))

end GAlgebra.SatReadback.Boundary
