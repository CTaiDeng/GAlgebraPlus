import GAlgebra.SatCutNetwork
import GAlgebra.SatPatch

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal

def median (a b c : Bool) := (a && b) || (a && c) || (b && c)

def combine (x y z : Assignment) : Assignment := fun v => median (x v) (y v) (z v)

theorem median_switch (a b c s : Bool) :
    median (a ^^ s) (b ^^ s) (c ^^ s) = (median a b c ^^ s) := by
  cases a <;> cases b <;> cases c <;> cases s <;> decide

def Stable (rel : Assignment → Prop) := ∀ x y z, rel x → rel y → rel z → rel (combine x y z)

private theorem median_mono (a b c d e f : Bool) (ha : a=true → d=true)
    (hb : b=true → e=true) (hc : c=true → f=true) (h : median a b c=true) :
    median d e f=true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all [median]

theorem projected_stable (edge : Nat → Nat → Prop) (visible : Nat → Prop) :
    Stable (fun y => ∃ x, Closed edge x ∧ ∀ i, visible i → x i=y i) := by
  rintro a b c ⟨x,hx,gx⟩ ⟨y,hy,gy⟩ ⟨z,hz,gz⟩
  refine ⟨combine x y z,?_,?_⟩
  · intro i j arrow h
    exact median_mono _ _ _ _ _ _ (hx i j arrow) (hy i j arrow) (hz i j arrow) h
  · intro i vi; simp only [combine,gx i vi,gy i vi,gz i vi]

def Matches (vs : List Nat) (x y : Assignment) := ∀ v∈vs, x v=y v

theorem pair_amalgamation (R : Assignment → Prop) (stable : Stable R) (seed : ∃ x, R x)
    (y : Assignment) (vs : List Nat)
    (pairs : ∀ i∈vs, ∀ j∈vs, ∃ x, R x ∧ x i=y i ∧ x j=y j) :
    ∃ x, R x ∧ Matches vs x y := by
  have lift (n : Nat) : ∀ l : List Nat, l.length≤n →
      (∀ i∈l, ∀ j∈l, ∃ x, R x ∧ x i=y i ∧ x j=y j) → ∃ x, R x ∧ Matches l x y := by
    induction n with
    | zero =>
      intro l bound _
      have nil := List.length_eq_zero_iff.mp (by omega : l.length=0)
      subst l
      exact seed.imp fun x hx => ⟨hx,by simp [Matches]⟩
    | succ n ih =>
      intro l bound pair
      cases l with
      | nil => exact seed.imp fun x hx => ⟨hx,by simp [Matches]⟩
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨x,hx,ha,_⟩ := pair a (by simp) a (by simp)
          exact ⟨x,hx,by simpa [Matches] using ha⟩
        | cons b ls =>
          have subsetA : ∀ i∈a::ls, i∈a::b::ls := by
            intro i hi
            rcases List.mem_cons.mp hi with rfl | mem
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
          have subsetB : ∀ i∈b::ls, i∈a::b::ls := fun _ hi => List.mem_cons_of_mem _ hi
          have len : ls.length+1≤n := by simpa using bound
          obtain ⟨u,hu,au⟩ := ih (a::ls) len (fun i hi j hj => pair i (subsetA i hi) j (subsetA j hj))
          obtain ⟨v,hv,av⟩ := ih (b::ls) len (fun i hi j hj => pair i (subsetB i hi) j (subsetB j hj))
          obtain ⟨w,hw,wa,wb⟩ := pair a (by simp) b (by simp)
          refine ⟨combine u v w,stable _ _ _ hu hv hw,?_⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl|rest
          · have e := au i (by simp)
            simp only [combine,e,wa]
            cases y i <;> cases v i <;> decide
          · rcases List.mem_cons.mp rest with rfl|tail
            · have e := av i (by simp)
              simp only [combine,e,wb]
              cases y i <;> cases u i <;> decide
            · have e := au i (List.mem_cons_of_mem _ tail)
              have d := av i (List.mem_cons_of_mem _ tail)
              simp only [combine,e,d]
              cases y i <;> cases w i <;> decide
  exact lift vs.length vs (Nat.le_refl _) pairs

/-- Three different singleton choices in one positive row force its all-false
majority even if arbitrary coordinates elsewhere, or hidden witnesses, vary. -/
theorem singleton_obstruction (R : Assignment → Prop) (stable : Stable R) (a b c : Nat)
    (keeps : ∀ x, R x → (x a || x b || x c)=true) (u v w : Assignment)
    (hu : R u) (hv : R v) (hw : R w)
    (ua : u a=true) (ub : u b=false) (uc : u c=false)
    (va : v a=false) (vb : v b=true) (vc : v c=false)
    (wa : w a=false) (wb : w b=false) (wc : w c=true) : False := by
  have h := keeps _ (stable _ _ _ hu hv hw)
  simp [combine,median,ua,ub,uc,va,vb,vc,wa,wb,wc] at h

structure Fixing where
  names : List Nat
  ones : List Nat
  deriving Repr

def touches (g : Fixing) (c : Clause) := c.any (fun l => g.names.contains l.1)

def confirms (g : Fixing) (c : Clause) :=
  c.any (fun l => g.names.contains l.1 && (g.ones.contains l.1 == l.2))

def accepted (g : Fixing) (f : Formula) := f.all (fun c => !touches g c || confirms g c)

def outside (g : Fixing) (f : Formula) := f.filter (fun c => !touches g c)

def restore (g : Fixing) (x : Assignment) : Assignment :=
  fun v => if g.names.contains v then g.ones.contains v else x v

theorem fixing_readback (g : Fixing) (f : Formula) (h : accepted g f=true) (x : Assignment) :
    f.all (evalClause (restore g x)) = (outside g f).all (evalClause x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,outside,List.mem_filter,Bool.not_eq_true']
  have unchanged (c : Clause) (no : touches g c=false) :
      evalClause (restore g x) c=evalClause x c := by
    apply Bool.eq_iff_iff.mpr
    have absent := List.any_eq_false.mp no
    have value (l : Literal) (hl : l∈c) : restore g x l.1 = x l.1 := by
      unfold restore
      cases key : g.names.contains l.1 with
      | false => rfl
      | true => exact False.elim (absent l hl key)
    simp only [evalClause,List.any_eq_true]
    constructor <;> rintro ⟨l,hl,hit⟩ <;> exact ⟨l,hl,by simpa only [value l hl] using hit⟩
  constructor
  · intro all c hc
    exact (unchanged c hc.2) ▸ all c hc.1
  · intro rest c hc
    cases yes : touches g c with
    | false => rw [unchanged c yes]; exact rest c ⟨hc,yes⟩
    | true =>
      have hit := List.all_eq_true.mp h c hc
      have sat : confirms g c=true := by simpa [yes] using hit
      obtain ⟨l,hl,how⟩ := List.any_eq_true.mp sat
      obtain ⟨inside,correct⟩ := Bool.and_eq_true_iff.mp how
      have value : restore g x l.1 = g.ones.contains l.1 := by
        unfold restore
        rw [inside]
        rfl
      exact List.any_eq_true.mpr ⟨l,hl,by simpa only [value] using correct⟩

theorem fixing_exists (g : Fixing) (f : Formula) (h : accepted g f=true) :
    (∃ x, ModelCode.Model f x) ↔ ∃ y, ModelCode.Model (outside g f) y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,List.all_eq_true.mpr (fun c hc =>
      List.all_eq_true.mp hx c (List.mem_filter.mp hc).1)⟩
  · rintro ⟨y,hy⟩
    exact ⟨restore g y,(fixing_readback g f h y).trans hy⟩

def peel (f : Formula) (g : Fixing) := if accepted g f then outside g f else f

theorem peel_readback (f : Formula) (g : Fixing) :
    (∃ x, ModelCode.Model f x) ↔ ∃ y, ModelCode.Model (peel f g) y := by
  unfold peel
  split
  next pass => exact fixing_exists g f pass
  next => exact Iff.rfl

def pluralityNames (f : Formula) : List Nat :=
  let ls := f.flatten
  (variables f).filter (fun v => ls.count (v,false) ≤ ls.count (v,true))

def plurality (f : Formula) : Assignment := (pluralityNames f).contains

/-- Keep the largest set of names on which the proposed values already satisfy
all the clauses they touch. Each unsuccessful round drops at least one name. -/
def fromAssignment (f : Formula) (trial : Assignment) : Fixing := Id.run do
  let mut names := variables f
  let mut ones := names.filter trial
  for _ in [:names.length+1] do
    let g := Fixing.mk names ones
    let bad := f.filter fun c => touches g c && !confirms g c
    if bad.isEmpty then return g
    let discard := variables bad
    names := names.filter (fun v => !discard.contains v)
    ones := ones.filter (fun v => !discard.contains v)
  return ⟨[],[]⟩

def denseIncidence (f : Formula) :=
  let vs := variables f
  let width := f.foldl (fun k c => max k ((c.map Prod.fst).eraseDups.length)) 0
  vs.all fun v => width < f.countP (fun c => c.any (fun l => l.1==v))

/-- Clauses not reachable from an exposed row are matched to outside variables.
Validate the resulting partial assignment before removing any clause. -/
def matchingFix (f : Formula) : Fixing := Id.run do
  if denseIncidence f then return ⟨[],[]⟩
  let rows := f.map (fun c => (c.map Prod.fst).eraseDups)
  let mut matching : Capacity.Matching := []
  for i in [:rows.length] do
    if let .augment path := Capacity.augmentFrom rows matching i then
      matching := path ++ matching.filter (fun e => !path.any (fun a => a.1 == e.1))
  let matched := matching.map Prod.fst
  let mut exposed := (List.range rows.length).filter (fun i => !matched.contains i)
  for _ in [:rows.length] do
    let neighbors := (exposed.flatMap (fun i => rows[i]?.getD [])).eraseDups
    let more := (matching.filter fun e => neighbors.contains e.2).map Prod.fst
    let earlier := exposed.length
    exposed := (exposed++more).eraseDups
    if earlier==exposed.length then break
  let inside := (exposed.flatMap fun i => rows[i]?.getD []).eraseDups
  let chosen := (variables f).filter fun v => !inside.contains v
  let ones := matching.filterMap fun (i,v) =>
    if !chosen.contains v then none else do
      let l ← (f[i]?.getD []).find? (fun l => l.1==v)
      if l.2 then some v else none
  let fixing := Fixing.mk chosen ones
  return if accepted fixing f then fixing else ⟨[],[]⟩

end GAlgebra.SatReadback.CutEnergy
