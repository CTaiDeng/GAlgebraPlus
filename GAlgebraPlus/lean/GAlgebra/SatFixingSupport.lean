import GAlgebra.SatScopedFixing

namespace GAlgebra.SatReadback.FixingSupport

open Eikonal CutEnergy

abbrev Partial := Nat → Option Bool

def holds (s : Partial) (c : Clause) : Bool :=
  !(c.any (fun l => (s l.1).isSome)) || c.any (fun l => s l.1 == some l.2)

def partialOf (g : Fixing) : Partial :=
  fun v => if g.names.contains v then some (g.ones.contains v) else none

theorem partial_readback (g : Fixing) (f : Formula) :
    f.all (holds (partialOf g)) = accepted g f := by
  have seen (v : Nat) : ((partialOf g) v).isSome=g.names.contains v := by
    unfold partialOf
    cases g.names.contains v <;> rfl
  have bit (v : Nat) (b : Bool) :
      (partialOf g v == some b)=(g.names.contains v && (g.ones.contains v==b)) := by
    unfold partialOf
    cases g.names.contains v <;> rfl
  unfold accepted
  congr 1
  funext c
  simp only [holds,seen,bit,touches,confirms]

def flag (v : Nat) := 3*v
def dataBit (v : Nat) := 3*v+1
def otherBit (v : Nat) := 3*v+2

def cell (v : Nat) : Formula :=
  [[(flag v,true),(dataBit v,true)],[(flag v,true),(otherBit v,true)],
   [(dataBit v,false),(otherBit v,false)],[(flag v,false),(dataBit v,true),(otherBit v,true)]]

def wire (v w : Nat) : Formula :=
  [[(flag v,false),(flag w,true)],[(flag w,false),(flag v,true)],
   [(dataBit v,true),(flag w,true)],[(flag v,true),(dataBit w,true)]]

def path (v : Nat) : List Nat → Formula
  | [] => []
  | w::ws => wire v w ++ path w ws

def tailNames (f : Formula) := (variables f).filter (· != 0)
def nodes (f : Formula) := 0 :: tailNames f

def sourceClause : Clause → Clause
  | [] => [(flag 0,false)]
  | l::ls => (l::ls).map fun t => (dataBit t.1,t.2)

def image (f : Formula) : Formula :=
  (nodes f).flatMap cell ++ path 0 (tailNames f) ++ f.map sourceClause

def coordinates (f : Formula) := (nodes f).flatMap (fun v => [flag v,dataBit v,otherBit v])

def Awake (s : Partial) (v : Nat) : Prop :=
  s (flag v)=some true ∧
    ((s (dataBit v)=some true ∧ s (otherBit v)=some false) ∨
     (s (dataBit v)=some false ∧ s (otherBit v)=some true))

private theorem choices (x : Option Bool) : x=none ∨ x=some false ∨ x=some true := by
  cases x with
  | none => simp
  | some b => cases b <;> simp

private theorem cell_read (s : Partial) (v : Nat) (ok : (cell v).all (holds s)=true) :
    (s (flag v)=none ∧ s (dataBit v)=none ∧ s (otherBit v)=none) ∨ Awake s v := by
  rcases choices (s (flag v)) with a|a|a <;>
    rcases choices (s (dataBit v)) with p|p|p <;>
    rcases choices (s (otherBit v)) with n|n|n <;>
    simp [Awake,cell,holds,a,p,n] at ok ⊢

private theorem along (s : Partial) (v : Nat) (vs : List Nat)
    (regular : ∀ w∈v::vs, s (flag w)=none ∨ s (flag w)=some true)
    (ok : (path v vs).all (holds s)=true) : ∀ w∈v::vs, s (flag w)=s (flag v) := by
  induction vs generalizing v with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨edge,rest⟩ := Bool.and_eq_true_iff.mp (List.all_append .. ▸ ok :
      (wire v w).all (holds s) && (path w ws).all (holds s) = true)
    have same : s (flag w)=s (flag v) := by
      rcases regular v (by simp) with a|a <;> rcases regular w (by simp) with b|b <;>
        simp_all [wire,holds]
    intro u hu
    rcases List.mem_cons.mp hu with rfl|later
    · rfl
    · exact (ih w (fun z hz => regular z (List.mem_cons_of_mem _ hz)) rest u later).trans same

/-- Any assigned physical coordinate forces all cells, irrespective of the
polarity choices and of the clauses in the original formula. -/
theorem all_awake (f : Formula) (s : Partial) (ok : (image f).all (holds s)=true)
    (used : ∃ k∈coordinates f, (s k).isSome=true) : ∀ v∈nodes f, Awake s v := by
  simp only [image,List.all_append,Bool.and_eq_true] at ok
  have classify (v : Nat) (hv : v∈nodes f) := cell_read s v
    (List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp ok.1.1 c (List.mem_flatMap.mpr ⟨v,hv,hc⟩)))
  have same := along s 0 (tailNames f) (fun v hv => (classify v hv).elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)) ok.1.2
  obtain ⟨k,hk,lit⟩ := used
  obtain ⟨w,hw,one⟩ := List.mem_flatMap.mp hk
  have on : Awake s w := by
    rcases classify w hw with off|yes
    · simp at one
      rcases one with rfl|rfl|rfl <;> simp_all
    · exact yes
  have start := (same w hw).symm.trans on.1
  intro v hv
  rcases classify v hv with off|yes
  · have forced := (same v hv).trans start
    simp_all
  · exact yes

private theorem member (f : Formula) {c : Clause} {l : Literal} (hc : c∈f) (hl : l∈c) :
    l.1∈nodes f := by
  have inside : l.1 ∈ variables f := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)
  by_cases zero : l.1=0
  · exact List.mem_cons.mpr (Or.inl zero)
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨inside,by simp [zero]⟩)

private theorem source_read (x : Assignment) (on : x (flag 0)=true) (c : Clause) :
    evalClause x (sourceClause c)=evalClause (fun v => x (dataBit v)) c := by
  cases c <;> simp [sourceClause,evalClause,on,Function.comp_def]

def lift (x : Assignment) (k : Nat) : Bool :=
  if k%3==0 then true else if k%3==1 then x (k/3) else !x (k/3)

private theorem lift_cell (x : Assignment) (v : Nat) :
    lift x (flag v)=true ∧ lift x (dataBit v)=x v ∧ lift x (otherBit v)=!x v := by
  have mod1 : (3*v+1)%3=1 := by omega
  have div1 : (3*v+1)/3=v := by omega
  have mod2 : (3*v+2)%3=2 := by omega
  have div2 : (3*v+2)/3=v := by omega
  simp [lift,flag,dataBit,otherBit,mod1,mod2,div1,div2]

theorem image_extends (f : Formula) (x : Assignment) (yes : ModelCode.Model f x) :
    ModelCode.Model (image f) (lift x) := by
  have cells (v : Nat) : (cell v).all (evalClause (lift x))=true := by
    obtain ⟨a,b,c⟩ := lift_cell x v
    cases val : x v <;> simp [cell,evalClause,a,b,c,val]
  have wires (vs : List Nat) (v : Nat) : (path v vs).all (evalClause (lift x))=true := by
    induction vs generalizing v with
    | nil => rfl
    | cons w ws ih => simp [path,wire,evalClause,(lift_cell x v).1,(lift_cell x w).1,ih]
  change (image f).all _=true
  simp only [image,List.all_append,Bool.and_eq_true,List.all_flatMap,List.all_eq_true,List.mem_map]
  refine ⟨⟨fun v _ => List.all_eq_true.mp (cells v),List.all_eq_true.mp (wires _ _)⟩,?_⟩
  intro c hc
  obtain ⟨original,ho,rfl⟩ := hc
  rw [source_read _ (lift_cell x 0).1]
  simpa only [(fun v => (lift_cell x v).2.1)] using List.all_eq_true.mp yes original ho

private theorem partial_source (f : Formula) (s : Partial) (ok : (image f).all (holds s)=true)
    (awake : ∀ v∈nodes f, Awake s v) :
    ModelCode.Model f (fun v => (s (dataBit v)).getD false) := by
  have rows : (f.map sourceClause).all (holds s)=true :=
    (Bool.and_eq_true_iff.mp (List.all_append .. ▸ ok)).2
  apply List.all_eq_true.mpr
  intro c hc
  have row := List.all_eq_true.mp rows _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  cases c with
  | nil =>
    have on := (awake 0 (by simp [nodes])).1
    simp [sourceClause,holds,on] at row
  | cons l ls =>
    have bits (t : Literal) (ht : t∈l::ls) : (s (dataBit t.1)).isSome=true := by
      rcases (awake t.1 (member f hc ht)).2 with a|a <;> simp [a.1]
    have seen : ((sourceClause (l::ls)).any (fun t => (s t.1).isSome))=true :=
      List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨l,List.mem_cons_self,rfl⟩,bits l List.mem_cons_self⟩
    have witness : (sourceClause (l::ls)).any (fun t => s t.1 == some t.2)=true := by
      simpa only [holds,seen,Bool.not_true,Bool.false_or] using row
    obtain ⟨_,mem,hit⟩ := List.any_eq_true.mp witness
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    have exactBit : s (dataBit t.1)=some t.2 := beq_iff_eq.mp hit
    apply List.any_eq_true.mpr
    exact ⟨t,ht,by simp [exactBit]⟩

/-- Finding even one effective self-satisfying partial assignment on this
image supplies a model of the original input. Both truth values are covered. -/
theorem nonempty_readback (f : Formula) :
    (∃ s : Partial, (image f).all (holds s)=true ∧ ∃ k∈coordinates f, (s k).isSome=true) ↔
      HasModel f := by
  constructor
  · rintro ⟨s,ok,used⟩
    exact ⟨_,partial_source f s ok (all_awake f s ok used)⟩
  · rintro ⟨x,hx⟩
    refine ⟨fun v => some (lift x v),?_,flag 0,?_,rfl⟩
    · have model := image_extends f x hx
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (List.any_eq_true.mpr ⟨l,hl,by simpa using hit⟩)
    · exact List.mem_flatMap.mpr ⟨0,List.mem_cons_self,List.mem_cons_self⟩

private def fullFix (f : Formula) (x : Assignment) : Fixing :=
  ⟨variables f,(variables f).filter x⟩

private theorem present {f : Formula} {c : Clause} {l : Literal} (hc : c∈f) (hl : l∈c) :
    l.1∈variables f :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)

private theorem full_accepted (f : Formula) (x : Assignment) (m : ModelCode.Model f x) :
    accepted (fullFix f x) f=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp m c hc)
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨l,hl,?_⟩
  have hv := present hc hl
  cases b : l.2 <;> simp_all [fullFix]

theorem finite_fixing_readback (f : Formula) :
    (∃ g : Fixing, accepted g (image f)=true ∧ ∃ k∈coordinates f, k∈g.names) ↔ HasModel f := by
  constructor
  · rintro ⟨g,h,k,mem,used⟩
    exact (nonempty_readback f).mp
      ⟨partialOf g,(partial_readback g _).trans h,k,mem,by simp [partialOf,used]⟩
  · rintro ⟨x,model⟩
    refine ⟨fullFix (image f) (lift x),full_accepted _ _ (image_extends f x model),flag 0,
      List.mem_flatMap.mpr ⟨0,List.mem_cons_self,List.mem_cons_self⟩,?_⟩
    have first : [(flag 0,true),(dataBit 0,true)] ∈ image f :=
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨0,List.mem_cons_self,List.mem_cons_self⟩))
    exact present first (l := (flag 0,true)) List.mem_cons_self

end GAlgebra.SatReadback.FixingSupport
