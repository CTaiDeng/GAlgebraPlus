import GAlgebra.SatParitySolve

namespace GAlgebra.SatReadback.ParityFrame

def subclause (c d : Clause) : Bool := c.all d.contains

private theorem weaken (x : Nat → Bool) {c d : Clause} (sub : subclause c d = true)
    (yes : evalClause x c = true) : evalClause x d = true := by
  obtain ⟨l,mem,hit⟩ := List.any_eq_true.mp yes
  exact List.any_eq_true.mpr ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l mem),hit⟩

/-- The witness inputs may permute a clause or repeat a literal. -/
def listed (f : Formula) (c : Clause) : Bool :=
  f.any fun d => subclause d c && subclause c d

private theorem listed_read (x : Nat → Bool) (f : Formula) (c : Clause)
    (model : f.all (evalClause x) = true) (yes : listed f c = true) : evalClause x c = true := by
  obtain ⟨d,member,sub⟩ := List.any_eq_true.mp yes
  exact weaken x (Bool.and_eq_true_iff.mp sub).1 (List.all_eq_true.mp model d member)

def cores (f : Formula) : Formula :=
  ((f.flatMap fun row => row.filterMap fun l =>
    let c := row.erase l
    if l.2 && listed f ((l.1,!l.2)::c) then some c else none)).eraseDups

private theorem core_read (f : Formula) (x : Nat → Bool) (model : f.all (evalClause x)=true)
    (c : Clause) (inside : c ∈ cores f) : evalClause x c = true := by
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp inside)
  obtain ⟨l,hl,h⟩ := List.mem_filterMap.mp m
  dsimp only at h
  split at h
  next opposite =>
    cases h
    have paired := listed_read x f _ model (Bool.and_eq_true_iff.mp opposite).2
    have first := List.all_eq_true.mp model r hr
    have permutation := List.perm_cons_erase hl
    have same : evalClause x (l :: r.erase l) = evalClause x r :=
      (permutation.any_eq (f := fun t : Literal => x t.1 == t.2)).symm
    have a := same.trans first
    simp only [evalClause,List.any_cons] at paired a ⊢
    cases s : l.2 <;> cases b : x l.1 <;> simp_all
  next => contradiction

/-- All proposed replacements are derived from the same input. A removed
clause is covered by a retained subclause, even when several proposals overlap. -/
def writeBack (f : Formula) : Formula :=
  let cs := cores f
  cs ++ f.filter fun row => !(cs.any fun c => subclause c row)

theorem writeback_readback (f : Formula) (x : Nat → Bool) :
    (writeBack f).all (evalClause x) = f.all (evalClause x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [writeBack,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨small,rest⟩
    apply List.all_eq_true.mpr
    intro r hr
    cases hit : (cores f).any (fun c => subclause c r) with
    | false => exact List.all_eq_true.mp rest r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
    | true =>
      obtain ⟨c,hc,sub⟩ := List.any_eq_true.mp hit
      exact weaken x sub (List.all_eq_true.mp small c hc)
  · intro h
    exact ⟨List.all_eq_true.mpr (core_read f x h),
      List.all_eq_true.mpr fun r hr => List.all_eq_true.mp h r (List.mem_filter.mp hr).1⟩

/-- Exactly one edge name is selected at each row. -/
def exactRows (rows : List (List Nat)) : Formula :=
  rows.flatMap fun r =>
    Capacity.positiveRow r :: (r.flatMap fun i => r.filterMap fun j =>
      if i < j then some [(i,false),(j,false)] else none)

def OneAt (x : Nat → Bool) (r : List Nat) : Prop :=
  (∃ i ∈ r, x i=true) ∧ ∀ i ∈ r, ∀ j ∈ r, x i=true → x j=true → i=j

theorem edge_model (rows : List (List Nat)) (x : Nat → Bool) :
    (exactRows rows).all (evalClause x) = true ↔ ∀ r ∈ rows, OneAt x r := by
  simp only [exactRows,List.all_eq_true,List.forall_mem_flatMap,List.forall_mem_cons,
    List.forall_mem_filterMap]
  constructor
  · intro h r hr
    obtain ⟨pos,neg⟩ := h r hr
    refine ⟨?_,?_⟩
    · obtain ⟨l,member,hit⟩ := List.any_eq_true.mp pos
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
      exact ⟨i,hi,by simpa using hit⟩
    · intro i hi j hj ai aj
      have ordered (u : Nat) (hu : u∈r) (v : Nat) (hv : v∈r) (less : u<v)
          (au : x u=true) (av : x v=true) : False := by
        have bad := neg u hu v hv [(u,false),(v,false)] (by simp [less])
        simp [evalClause,au,av] at bad
      by_cases ij : i<j
      · exact False.elim (ordered i hi j hj ij ai aj)
      by_cases ji : j<i
      · exact False.elim (ordered j hj i hi ji aj ai)
      omega
  · intro h r hr
    obtain ⟨⟨i,hi,yes⟩,unique⟩ := h r hr
    constructor
    · exact List.any_eq_true.mpr ⟨(i,true),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [yes]⟩
    · intro a ha b hb c eq
      split at eq
      next lt =>
        cases eq
        cases va : x a <;> cases vb : x b <;> simp_all [evalClause]
        exact (Nat.ne_of_lt lt) (unique a ha b hb va vb)
      next => contradiction

def sameFormula (f g : Formula) : Bool := f.all (listed g) && g.all (listed f)

theorem same_models (f g : Formula) (same : sameFormula f g = true) (x : Nat → Bool) :
    f.all (evalClause x) = g.all (evalClause x) := by
  obtain ⟨fg,gf⟩ := Bool.and_eq_true_iff.mp same
  exact Bool.eq_iff_iff.mpr ⟨fun h => List.all_eq_true.mpr fun c hc =>
    listed_read x f c h (List.all_eq_true.mp gf c hc),fun h => List.all_eq_true.mpr fun c hc =>
    listed_read x g c h (List.all_eq_true.mp fg c hc)⟩

/-- Edge names may be sparse. Each is incident to two distinct row positions. -/
def matchingRows? (f : Formula) : Option (List (List Nat)) :=
  let rows := (f.filter (fun c => c.all Prod.snd)).map fun c => c.map Prod.fst
  let names := rows.flatten.eraseDups
  if rows.all (fun row => decide row.Nodup) &&
      names.all (fun v => (rows.filter (·.contains v)).length == 2) &&
      sameFormula f (exactRows rows) then some rows else none

theorem parent_edge_readback (f : Formula) (rows : List (List Nat))
    (accepted : matchingRows? (writeBack f) = some rows) (x : Nat → Bool) :
    f.all (evalClause x) = true ↔ ∀ r ∈ rows, OneAt x r := by
  unfold matchingRows? at accepted
  dsimp only at accepted
  split at accepted
  next gate =>
    cases accepted
    have same := (Bool.and_eq_true_iff.mp gate).2
    rw [← writeback_readback f x,same_models _ _ same x,edge_model]
  next => contradiction

def solve (f : Formula) : Bool :=
  let parent := writeBack f
  match matchingRows? parent with
  | some rows => hasPerfect (graph rows)
  | none =>
    let (q,rs) := rawChecks parent
    readSyndrome q rs

end GAlgebra.SatReadback.ParityFrame
