import GAlgebra.SatBonferroni
import GAlgebra.SatCubicLift

namespace GAlgebra.SatReadback.MomentCycle

open Eikonal
abbrev Model := ModelCode.Model

def vertex (i : Nat) := 13*i
def aux (i : Nat) (q : Bool) (j : Nat) := 13*i + (if q then 7 else 1) + j

def block (i : Nat) (q : Bool) : Formula :=
  CubicLift.frame.map fun c => c.map fun (v,b) => (aux i q v,b)

def link (i j : Nat) (e q : Bool) : Clause := [(vertex i,!q),(vertex j,q ^^ e),(aux i q 0,true)]

def edge (i j : Nat) (e : Bool) : Formula :=
  [link i j e false,link i j e true] ++ block i false ++ block i true

private theorem block_read (i : Nat) (q : Bool) (y : Assignment) :
    Model (block i q) y ↔ Model CubicLift.frame (fun v => y (aux i q v)) := by
  simp [Model,ModelCode.Model,block,evalClause,Function.comp_def]

theorem edge_readback (i j : Nat) (e : Bool) (y : Assignment) :
    Model (edge i j e) y ↔
      Model (block i false) y ∧ Model (block i true) y ∧ y (vertex j) = (y (vertex i) ^^ e) := by
  have raw : Model (edge i j e) y ↔
      ((evalClause y (link i j e false) = true ∧ evalClause y (link i j e true) = true) ∧
      Model (block i false) y) ∧ Model (block i true) y := by
    simp [edge,Model,ModelCode.Model,and_assoc]
  rw [raw]
  by_cases f0 : Model (block i false) y
  · by_cases f1 : Model (block i true) y
    · have z0 := ((CubicLift.frame_models _).mp ((block_read ..).mp f0)).1
      have z1 := ((CubicLift.frame_models _).mp ((block_read ..).mp f1)).1
      change y (aux i false 0)=false at z0
      change y (aux i true 0)=false at z1
      cases h : y (vertex i) <;> cases k : y (vertex j) <;> cases e <;>
        simp [evalClause,link,h,k,z0,z1]
    · simp [f1]
  · simp [f0]

def next (n i : Nat) := if i+1=n then 0 else i+1

def wheel (cs : List Bool) : Formula :=
  cs.zipIdx.flatMap fun (e,i) => edge i (next cs.length i) e

def prefixBit (cs : List Bool) (j : Nat) := (cs.take j).foldl Bool.xor false

private theorem prefix_succ (cs : List Bool) (j : Nat) (hj : j<cs.length) :
    prefixBit cs (j+1) = (prefixBit cs j ^^ cs[j]) := by
  unfold prefixBit
  rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
  rfl

theorem closed_iff (cs : List Bool) :
    (∃ b : Assignment, ∀ i (hi : i<cs.length), b (next cs.length i) = (b i ^^ cs[i])) ↔
    prefixBit cs cs.length = false := by
  constructor
  · rintro ⟨b,h⟩
    have seq (j : Nat) (hj : j≤cs.length) :
        b (if j=cs.length then 0 else j) = (b 0 ^^ prefixBit cs j) := by
      induction j with
      | zero => simp [prefixBit]
      | succ j ih =>
        have lt : j<cs.length := by omega
        have prev : b j = (b 0 ^^ prefixBit cs j) := by
          simpa [show j≠cs.length by omega] using ih (Nat.le_of_lt lt)
        rw [prefix_succ cs j lt,← Bool.xor_assoc,← prev]
        exact h j lt
    have ends := seq cs.length (Nat.le_refl _)
    cases v : b 0 <;> cases w : prefixBit cs cs.length <;> simp_all
  · intro closed
    refine ⟨prefixBit cs,fun i hi => ?_⟩
    rw [← prefix_succ cs i hi]
    unfold next
    split
    · rename_i last
      rw [last,closed]
      rfl
    · rfl

private def extend (b : Assignment) (v : Nat) : Bool :=
  if v%13=0 then b (v/13) else (v%13==5 || v%13==11)

private theorem extension (b : Assignment) (i : Nat) (q : Bool) : Model (block i q) (extend b) := by
  apply (block_read ..).mpr
  apply (CubicLift.frame_models _).mpr
  cases q <;> simp [extend,aux,Nat.add_assoc,Nat.add_mod]

theorem wheel_readback (cs : List Bool) :
    (∃ y, Model (wheel cs) y) ↔ prefixBit cs cs.length = false := by
  rw [← closed_iff]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨fun i => y (vertex i),fun i hi => ?_⟩
    have row : (cs[i],i) ∈ cs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_eq_getElem hi])
    have ok : Model (edge i (next cs.length i) cs[i]) y := List.all_eq_true.mpr (fun c h =>
      List.all_eq_true.mp hy c (List.mem_flatMap.mpr ⟨_,row,h⟩))
    exact ((edge_readback ..).mp ok).2.2
  · rintro ⟨b,h⟩
    refine ⟨extend b,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨⟨e,i⟩,hi,member⟩ := List.mem_flatMap.mp hc
    have idx := List.mem_zipIdx' hi
    have charge : e=cs[i] := idx.2
    have ok : Model (edge i (next cs.length i) e) (extend b) := by
      apply (edge_readback ..).mpr
      refine ⟨extension ..,extension ..,?_⟩
      simpa [extend,vertex,charge] using h i idx.1
    exact List.all_eq_true.mp ok c member

/-- Read the charge at the first clause of each twenty-clause block, then
reconstruct and compare the entire raw formula before accepting that reading. -/
def recognize (f : Formula) : Option Bool :=
  let n := f.length/20
  let cs := (List.range n).map (fun i => ((f[20*i]?.getD [])[1]?).any Prod.snd)
  if 3≤n && f == wheel cs then some (!prefixBit cs n) else none

theorem recognize_sound (f : Formula) (b : Bool) (got : recognize f = some b) :
    b=true ↔ ∃ y, Model f y := by
  let n := f.length/20
  let cs := (List.range n).map (fun i => ((f[20*i]?.getD [])[1]?).any Prod.snd)
  change (if 3≤n && f == wheel cs then some (!prefixBit cs n) else none) = some b at got
  split at got
  · rename_i hit
    obtain ⟨_,shape⟩ := Bool.and_eq_true_iff.mp hit
    have eq := beq_iff_eq.mp shape
    have verdict : b = !prefixBit cs n := (Option.some.inj got).symm
    have size : cs.length = n := by simp [cs]
    calc
      b=true ↔ prefixBit cs cs.length = false := by rw [verdict,size]; simp
      _ ↔ ∃ y, Model (wheel cs) y := (wheel_readback cs).symm
      _ ↔ ∃ y, Model f y := congrArg (fun g => ∃ y, Model g y) eq.symm |> Iff.of_eq
  · contradiction

/-- The two components are the contributions of even and odd error words. -/
def transfer (a b : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (e,o) := transfer a b n
    (a*e+b*o,b*e+a*o)

theorem transfer_difference (a b : Int) (n : Nat) :
    (transfer a b n).1 - (transfer a b n).2 = (a-b)^n := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
    rw [Int.pow_succ,← ih]
    simp only [transfer,Int.sub_mul,Int.mul_sub]
    simp only [Int.mul_comm a,Int.mul_comm b]
    omega

theorem frame_difference (t k0 k1 : Int) (n : Nat) :
    let k := k0+k1
    let z := transfer (k*k) (k*(t*k0+k1)) n
    z.1-z.2 = ((1-t)*(k*k0))^n := by
  dsimp only
  rw [transfer_difference]
  congr 1
  rw [← Int.mul_sub]
  simp only [Int.sub_mul,Int.one_mul,Int.mul_add,Int.mul_sub]
  simp only [Int.mul_comm t,Int.mul_assoc]
  grind

end GAlgebra.SatReadback.MomentCycle
