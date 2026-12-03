import GAlgebra.SatCutSolver
import GAlgebra.SatWindowObstruction

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal
abbrev HasModel (f : Formula) := ∃ x, ModelCode.Model f x

def rename (f : Formula) (move : Nat → Nat) : Formula :=
  f.map fun c => c.map (fun l => (move l.1,l.2))

theorem rename_read (f : Formula) (move : Nat → Nat) (x : Assignment) :
    ModelCode.Model (rename f move) x ↔ ModelCode.Model f (fun v => x (move v)) := by
  simp [ModelCode.Model,rename,evalClause,List.all_map,List.any_map,Function.comp_def]

private def swapPort (v : Nat) := if v=23 then 0 else if v=0 then 23 else v

private theorem swap_back (v : Nat) : swapPort (swapPort v)=v := by
  by_cases a : v=23
  · subst v; decide
  · by_cases b : v=0
    · subst v; decide
    · simp [swapPort,a,b]

set_option maxRecDepth 65536 in
def linearPin : WindowObstruction.Pin where
  width := 32
  formula := rename (WindowObstruction.steiner.take 138) swapPort
  bounded := by
    have h : (rename (WindowObstruction.steiner.take 138) swapPort).all
          (fun c => c.all (fun l => decide (l.1<32)))=true := by decide
    intro c hc l hl
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) l hl)
  witness v := (390085576:Nat).testBit (swapPort v)
  accepted := (rename_read ..).mpr (by simpa only [swap_back] using WindowObstruction.prefix_model)
  locked := by
    intro y hy
    exact WindowObstruction.prefix_locks (fun v => y (swapPort v)) ((rename_read ..).mp hy)

def linearImage (f : Formula) : Formula :=
  (Syndrome.sourceRows f).zipIdx.flatMap fun (r,i) => WindowObstruction.piece linearPin r i

private theorem sourceRows_read (f : Formula) (legal : Direction.Width3 f) (x : Assignment) :
    ((Syndrome.sourceRows f).map Guard.clause).all (evalClause x) = f.all (evalClause x) := by
  have t := Guard.rows_readback f legal x
  have sent : evalClause x (Guard.clause ⟨(0,true),(0,false),(0,true)⟩) = true := by
    cases h : x 0 <;> simp [Guard.clause,evalClause,h]
  simpa only [Syndrome.sourceRows,Guard.rowsOf,List.map_cons,List.all_cons,sent,Bool.true_and] using t

theorem linear_readback (f : Formula) (legal : Direction.Width3 f) :
    HasModel (linearImage f) ↔ HasModel f := by
  let rs := Syndrome.sourceRows f
  constructor
  · rintro ⟨y,hy⟩
    let x := fun v => y (WindowObstruction.origin v)
    refine ⟨x,?_⟩
    change f.all (evalClause x)=true
    rw [← sourceRows_read f legal]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have seen : r ∈ rs.zipIdx.map Prod.fst := by simpa [rs] using hr
    obtain ⟨⟨s,i⟩,hi,e⟩ := List.mem_map.mp seen
    change s=r at e
    subst s
    exact WindowObstruction.piece_projects linearPin r i y (List.all_eq_true.mpr fun c hc =>
      List.all_eq_true.mp hy c (List.mem_flatMap.mpr ⟨(r,i),hi,hc⟩))
  · rintro ⟨x,hx⟩
    refine ⟨WindowObstruction.extend linearPin rs x,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨⟨r,i⟩,hi,inside⟩ := List.mem_flatMap.mp hc
    obtain ⟨lt,e⟩ := List.mem_zipIdx' hi
    have idx : rs[i]?=some r := by rw [List.getElem?_eq_getElem lt,← e]
    have hit := List.all_eq_true.mp ((sourceRows_read f legal x).trans hx)
      (Guard.clause r) (List.mem_map.mpr ⟨r,List.mem_of_getElem? idx,rfl⟩)
    exact List.all_eq_true.mp (WindowObstruction.piece_extends linearPin rs x r i idx hit) c inside

def triples15 : List (List Nat) := (List.range 16).flatMap fun a =>
  (List.range 16).filterMap fun b =>
    let c := a ^^^ b
    if 0<a && a<b && b<c then some [a,b,c] else none

private def plusSpread := [[1,2,3],[4,8,12],[5,10,15],[6,11,13],[7,9,14]]
private def minusSpread := [[1,4,5],[2,8,10],[3,13,14],[6,9,15],[7,11,12]]

def guard15 : Formula := triples15.map fun row => row.map fun v =>
  (v,if plusSpread.contains row then true else if minusSpread.contains row then false
     else (484:Nat).testBit v)

theorem guard_private : guard15.all (fun c => c.any (fun l =>
    decide (1<l.1 ∧ l.1<16) && ((484:Nat).testBit l.1 == l.2))) = true := by decide

set_option maxRecDepth 65536 in
theorem guard_geometry :
    guard15.length=35 ∧ (guard15.flatMap (fun c => termPairs (c.map Prod.fst))).Nodup ∧
    guard15.all (fun c => c.length==3 && (c.map Prod.fst).eraseDups.length==3)=true ∧
    (List.range 15).all (fun j =>
      let v := j+1
      (guard15.countP (fun c => c.any (fun l => l.1==v)))==7 &&
      [false,true].all (fun b => guard15.any (fun c => c.contains (v,b) && c.all (fun l => l.2==b)))) = true := by
  decide

private def attach (v j : Nat) := 16*v+(j-1)

def paddedWith (guard f : Formula) : Formula :=
  rename f (16*·) ++ (variables f).flatMap (fun v => rename guard (attach v))

def plant (x : Assignment) (k : Nat) :=
  if k%16=0 then x (k/16) else (484:Nat).testBit (k%16+1)

theorem plant_model (guard f : Formula) (safe : guard.all (fun c => c.any (fun l =>
    decide (1<l.1 ∧ l.1<16) && ((484:Nat).testBit l.1 == l.2))) = true)
    (x : Assignment) (hx : ModelCode.Model f x) : ModelCode.Model (paddedWith guard f) (plant x) := by
  let y := plant x
  have source (v : Nat) : y (16*v)=x v := by simp [y,plant]
  change ((rename f (16*·))++_).all (evalClause y)=true
  rw [List.all_append,Bool.and_eq_true]
  constructor
  · exact (rename_read ..).mpr (by simpa only [source] using hx)
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨v,_,part⟩ := List.mem_flatMap.mp hc
    have good : ModelCode.Model (rename guard (attach v)) y := by
      apply (rename_read ..).mpr
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨l,hl,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp safe r hr)
      obtain ⟨range,val⟩ := Bool.and_eq_true_iff.mp pass
      have ⟨lo,hi⟩ := of_decide_eq_true range
      have modlt : l.1-1 <16 := by omega
      have modval : attach v l.1 %16=l.1-1 := by simp [attach,Nat.add_mod,Nat.mod_eq_of_lt modlt]
      have nz : l.1-1 ≠ 0 := by omega
      have index : l.1-1+1=l.1 := by omega
      have eq : y (attach v l.1)=(484:Nat).testBit l.1 := by simp [y,plant,modval,nz,index]
      exact List.any_eq_true.mpr ⟨l,hl,by simpa only [eq] using val⟩
    exact List.all_eq_true.mp good c part

theorem padding_readback (guard f : Formula) (safe : guard.all (fun c => c.any (fun l =>
    decide (1<l.1 ∧ l.1<16) && ((484:Nat).testBit l.1 == l.2))) = true) :
    HasModel (paddedWith guard f) ↔ HasModel f := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨fun v => y (16*v),(rename_read ..).mp ?_⟩
    exact List.all_eq_true.mpr fun c hc => List.all_eq_true.mp hy c (List.mem_append_left _ hc)
  · rintro ⟨x,hx⟩
    exact ⟨plant x,plant_model guard f safe x hx⟩

def padded (f : Formula) := paddedWith guard15 f

theorem padded_readback (f : Formula) : HasModel (padded f) ↔ HasModel f :=
  padding_readback guard15 f guard_private

def balancedGuard : Formula :=
  let masks : List Nat := [7,0,2,6,3,3,1,6,3,0,5,4,7,7,0,7,4,3,0,7,3,6,6,7,3,7,0,5,0,4,7,5,7,5,0]
  (triples15.zip masks).map fun (vs,mask) => vs.zipIdx.map fun (v,i) => (v,mask.testBit i)

set_option maxRecDepth 65536 in
theorem guard_bias :
    (List.range 14).all (fun j => plurality guard15 (j+2) == (484:Nat).testBit (j+2))=true ∧
    (balancedGuard.map (List.map Prod.fst)) = guard15.map (List.map Prod.fst) ∧
    (List.range 15).all (fun j =>
      let v := j+1
      balancedGuard.flatten.count (v,true)==4 && balancedGuard.flatten.count (v,false)==3 &&
      [false,true].all (fun b => balancedGuard.any (fun c => c.contains (v,b) && c.all (fun l => l.2==b))))=true ∧
    balancedGuard.all (fun c => c.any (fun l => decide (1<l.1 ∧ l.1<16) && ((484:Nat).testBit l.1 == l.2)))=true := by
  decide

def switched (g : Assignment) (f : Formula) := f.map (switchClause g)

theorem switched_readback (g : Assignment) (f : Formula) : HasModel (switched g f) ↔ HasModel f := by
  have read (x : Assignment) : (switched g f).all (evalClause x) = f.all (evalClause (switch g x)) := by
    simp [switched,List.all_map,Function.comp_def,switch_read]
  have back (x : Assignment) : switch g (switch g x)=x := by
    funext v
    simp only [switch]
    cases x v <;> cases g v <;> rfl
  constructor
  · rintro ⟨x,h⟩; exact ⟨switch g x,(read x).symm.trans h⟩
  · rintro ⟨x,h⟩; exact ⟨switch g x,by change (switched g f).all _=true; rw [read,back]; exact h⟩

def balancedImage (f : Formula) := paddedWith balancedGuard (switched (fun v => !plurality f v) f)

theorem balanced_readback (f : Formula) : HasModel (balancedImage f) ↔ HasModel f :=
  (padding_readback _ _ guard_bias.2.2.2).trans (switched_readback _ _)

private theorem ternary_lift (f : Formula) : Direction.Width3 (CubicLift.image f 0) := by
  intro c hc
  rcases List.mem_append.mp hc with frame | pieces
  · have h : CubicLift.frame.all (fun c => decide (c.length≤3))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h c frame)
  · obtain ⟨⟨r,i⟩,_,member⟩ := List.mem_flatMap.mp pieces
    simp only [CubicLift.chain,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact Nat.le_refl 3

def hardImage (f : Formula) := balancedImage (linearImage (CubicLift.image f 0))

theorem hard_readback (f : Formula) (legal : Direction.Width3 f) : HasModel (hardImage f) ↔ HasModel f :=
  (balanced_readback _).trans ((linear_readback _ (ternary_lift f)).trans (CubicLift.original_readback f 0 legal))

end GAlgebra.SatReadback.CutEnergy
