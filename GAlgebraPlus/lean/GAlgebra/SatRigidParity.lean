import GAlgebra.SatParityShares

namespace GAlgebra.SatReadback.RigidParity

open Eikonal CutEnergy

def dataBit (v : Nat) := 4*v
def rBit (v : Nat) := 4*v+1
def sBit (v : Nat) := 4*v+2
def tBit (v : Nat) := 4*v+3

/-- The four assignments of odd parity are the forbidden local words. -/
def packet (a b c : Nat) : Formula :=
  [[(a,false),(b,true),(c,true)],[(a,true),(b,false),(c,true)],
   [(a,true),(b,true),(c,false)],[(a,false),(b,false),(c,false)]]

theorem packet_model (a b c : Nat) (x : Assignment) :
    ModelCode.Model (packet a b c) x ↔ (x a ^^ x b ^^ x c)=false := by
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    simp [ModelCode.Model,packet,evalClause,ha,hb,hc]

theorem touched_packet (a b c : Nat) (x : FixingSupport.Partial)
    (ok : (packet a b c).all (FixingSupport.holds x)=true)
    (used : (x a).isSome || (x b).isSome || (x c).isSome) :
    (x a).isSome=true ∧ (x b).isSome=true ∧ (x c).isSome=true := by
  have states (v : Option Bool) : v=none ∨ v=some false ∨ v=some true := by
    cases v with | none => simp | some s => cases s <;> simp
  rcases states (x a) with ha|ha|ha <;> rcases states (x b) with hb|hb|hb <;>
    rcases states (x c) with hc|hc|hc <;> simp_all [packet,FixingSupport.holds]

theorem rigid_cell (y r s t : Bool)
    (one : ∀ i j k : Bool, ((i ^^ r) || (j ^^ y) || (k ^^ t)) = (i || j || k))
    (even : (y ^^ r ^^ s)=false) : y=false ∧ r=false ∧ s=false ∧ t=false := by
  have zero := one false false false
  cases y <;> cases r <;> cases s <;> cases t <;> simp_all

def block (v w : Nat) :=
  packet (dataBit v) (rBit v) (sBit v) ++ packet (sBit v) (rBit w) (tBit v) ++
    [[(rBit v,true),(dataBit v,true),(tBit v,true)]]

def image (f : Formula) : Formula :=
  let ns := (variables f).mergeSort
  rename f dataBit ++ (ns.zip (ns.drop 1 ++ ns.take 1)).flatMap (fun (v,w) => block v w)

def extend (x : Assignment) (k : Nat) : Bool :=
  if k%4=1 then true else if k%4=2 then !x (k/4) else x (k/4)

private theorem bits (x : Assignment) (v : Nat) : extend x (dataBit v)=x v ∧
    extend x (rBit v)=true ∧ extend x (sBit v)=(!x v) ∧ extend x (tBit v)=x v := by
  simp [extend,dataBit,rBit,sBit,tBit,show 4*v/4=v by omega,show (4*v+2)/4=v by omega,
    show (4*v+3)/4=v by omega]

theorem block_extends (v w : Nat) (x : Assignment) : ModelCode.Model (block v w) (extend x) := by
  obtain ⟨d,r,s,t⟩ := bits x v
  have next := (bits x w).2.1
  change ((_ ++ _) ++ _ : Formula).all _=true
  rw [List.all_append,List.all_append,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨(packet_model ..).mpr (by rw [d,r,s]; cases x v <;> rfl),
    (packet_model ..).mpr (by rw [s,next,t]; cases x v <;> rfl)⟩,
    by simp [evalClause,r]⟩

theorem image_readback (f : Formula) : HasModel (image f) ↔ HasModel f := by
  constructor
  · rintro ⟨x,h⟩
    simp only [image,ModelCode.Model,List.all_append,Bool.and_eq_true] at h
    exact ⟨_,(rename_read ..).mp h.1⟩
  · rintro ⟨x,hx⟩
    refine ⟨extend x,?_⟩
    simp only [image,ModelCode.Model,List.all_append,Bool.and_eq_true]
    refine ⟨(rename_read ..).mpr ?_,List.all_eq_true.mpr ?_⟩
    · simpa only [(fun v => (bits x v).1)] using hx
    · intro c hc
      obtain ⟨⟨v,w⟩,_,h⟩ := List.mem_flatMap.mp hc
      exact List.all_eq_true.mp (block_extends v w x) c h

end GAlgebra.SatReadback.RigidParity
