import GAlgebra.SatParityGate

namespace GAlgebra.SatReadback.ParityFrame

open Guard

/-- Replacing the common endpoint s by a new trivalent vertex preserves
the old pair of edge differences after adding the third edge to both. -/
theorem cut_split (a b s x y z : Bool) :
    ((x ^^ z) = (a ^^ s) ∧ (y ^^ z) = (b ^^ s)) ↔
      ∃ t : Bool, x = (a ^^ t) ∧ y = (b ^^ t) ∧ z = (s ^^ t) := by
  cases a <;> cases b <;> cases s <;> cases x <;> cases y <;> cases z <;> decide

def triangleEnergy (u v : Bool) : Nat :=
  (!u).toNat + (!v).toNat + (!(u ^^ v)).toNat

theorem triangle_energy (u v : Bool) :
    triangleEnergy u v = 1 + 2 * (!(u || v)).toNat := by
  cases u <;> cases v <;> decide

def rowEnergy (a b c t : Bool) : Nat :=
  triangleEnergy (a ^^ b) (b ^^ t) + triangleEnergy (!t) c

theorem row_minimum (a b c : Bool) :
    let loss := 2 + 2*(!(a || b || c)).toNat
    rowEnergy a b c (!a && !b) = loss ∧ ∀ t, loss ≤ rowEnergy a b c t := by
  cases a <;> cases b <;> cases c <;> decide

def energy (x : Nat → Bool) : List SourceRow → List Bool → Nat
  | [], _ => 0
  | r::rs, ts =>
    rowEnergy (val x r.a) (val x r.b) (val x r.c) (ts.head?.getD false) + energy x rs ts.tail

def bestBits (x : Nat → Bool) (rs : List SourceRow) :=
  rs.map fun r => !val x r.a && !val x r.b

def missed (x : Nat → Bool) (rs : List SourceRow) :=
  rs.countP fun r => !(val x r.a || val x r.b || val x r.c)

private theorem missed_cons (x : Nat → Bool) (r : SourceRow) (rs : List SourceRow) :
    missed x (r::rs) = missed x rs + (!(val x r.a || val x r.b || val x r.c)).toNat := by
  unfold missed
  rw [List.countP_cons]
  cases (val x r.a || val x r.b || val x r.c) <;> rfl

theorem energy_minimum (x : Nat → Bool) (rs : List SourceRow) :
    energy x rs (bestBits x rs) = 2*rs.length + 2*missed x rs ∧
    ∀ ts, 2*rs.length + 2*missed x rs ≤ energy x rs ts := by
  induction rs with
  | nil => exact ⟨rfl,fun _ => Nat.le_refl _⟩
  | cons r rs ih =>
    have row := row_minimum (val x r.a) (val x r.b) (val x r.c)
    rw [missed_cons, List.length_cons]
    constructor
    · change rowEnergy _ _ _ (!val x r.a && !val x r.b) + energy x rs (bestBits x rs) = _
      rw [row.1, ih.1]
      omega
    · intro ts
      change _ ≤ rowEnergy _ _ _ (ts.head?.getD false) + energy x rs ts.tail
      have first := row.2 (ts.head?.getD false)
      have rest := ih.2 ts.tail
      omega

private theorem row_loss (x : Nat → Bool) (c : Clause) (legal : c.length ≤ 3) :
    missed x (Guard.sourceRows c) = (!(evalClause x c)).toNat := by
  have hd (l : Literal) (cs : Clause) : evalClause x (l::cs) = (val x l || evalClause x cs) := rfl
  have mt : evalClause x [] = false := rfl
  cases c with
  | nil => cases h : x 0 <;> simp [Guard.sourceRows,missed,mt,val,h]
  | cons a rest =>
    cases rest with
    | nil => cases h : val x a <;> simp [Guard.sourceRows,missed,hd,mt,h]
    | cons b rest =>
      cases rest with
      | nil => cases ha : val x a <;> cases hb : val x b <;> simp [Guard.sourceRows,missed,hd,mt,ha,hb]
      | cons c rest =>
        have empty : rest.length=0 := by simpa using legal
        have eq := List.length_eq_zero_iff.mp empty
        subst rest
        cases ha : val x a <;> cases hb : val x b <;> cases hc : val x c <;>
          simp [Guard.sourceRows,missed,hd,mt,ha,hb,hc]

theorem raw_violations (f : Formula) (legal : Direction.Width3 f) (x : Nat → Bool) :
    missed x (Syndrome.sourceRows f) = f.countP (fun c => !(evalClause x c)) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have short := legal c (by simp)
    have rest := ih (fun r hr => legal r (by simp [hr]))
    change missed x (Guard.sourceRows c ++ Syndrome.sourceRows f) = _
    rw [show missed x (Guard.sourceRows c ++ Syndrome.sourceRows f) =
      missed x (Guard.sourceRows c) + missed x (Syndrome.sourceRows f) by simp [missed],
      row_loss x c short,rest,List.countP_cons]
    cases evalClause x c <;> simp <;> omega

theorem raw_ground (f : Formula) (legal : Direction.Width3 f) :
    (∃ x ts, energy x (Syndrome.sourceRows f) ts = 2*(Syndrome.sourceRows f).length) ↔
      ∃ x, ModelCode.Model f x := by
  have zero (x : Nat → Bool) : missed x (Syndrome.sourceRows f)=0 ↔ ModelCode.Model f x := by
    rw [raw_violations f legal x,List.countP_eq_zero]
    simp [ModelCode.Model,List.all_eq_true]
  constructor
  · rintro ⟨x,ts,e⟩
    have low := (energy_minimum x (Syndrome.sourceRows f)).2 ts
    exact ⟨x,(zero x).mp (by omega)⟩
  · rintro ⟨x,m⟩
    refine ⟨x,bestBits x (Syndrome.sourceRows f),?_⟩
    rw [(energy_minimum x (Syndrome.sourceRows f)).1,(zero x).mpr m]; simp

end GAlgebra.SatReadback.ParityFrame
