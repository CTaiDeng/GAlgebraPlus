import GAlgebra.SatFixingSupport

namespace GAlgebra.SatReadback.ImplicationQuotient

open Eikonal CutEnergy

def lit (x : Assignment) (a : Literal) := x a.1 == a.2
abbrev Matrix := List (Literal × Nat)

def rowAt : Matrix → Literal → Nat
  | [],_ => 0
  | (a,row)::rest,k => if a==k then row else rowAt rest k

def seed (u : List Literal) (edges : List (Literal × Literal)) : Matrix :=
  u.map fun a => (a,Syndrome.pack (fun b => a==b || edges.contains (a,b)) u)

def through (u : List Literal) (p : Literal) (rows : Matrix) : Matrix :=
  let onward := rowAt rows p
  let i := u.idxOf p
  rows.map fun (a,mask) => (a,if mask.testBit i then mask ||| onward else mask)

def close (u : List Literal) : List Literal → Matrix → Matrix
  | [],rows => rows
  | p::rest,rows => close u rest (through u p rows)

def seen (u : List Literal) (rows : Matrix) (a b : Literal) :=
  u.contains b && (rowAt rows a).testBit (u.idxOf b)

private def Safe (u : List Literal) (x : Assignment) (rows : Matrix) :=
  ∀ r∈rows, ∀ b∈u, r.2.testBit (u.idxOf b)=true → lit x r.1=true → lit x b=true

private theorem edge_sound (c : Clause) (x : Assignment) (ok : evalClause x c=true)
    (a b : Literal) (ab : (a,b)∈clauseLinks c) : lit x a=true → lit x b=true := by
  match c with
  | [] => simp [clauseLinks] at ab
  | [l] =>
    obtain ⟨ha,hb⟩ := (by simpa [clauseLinks] using ab : a=(l.1,!l.2) ∧ b=l)
    rw [ha,hb]
    exact fun _ => by simpa [evalClause,lit] using ok
  | [l,r] =>
    simp [clauseLinks] at ab
    rcases ab with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
      cases h : x l.1 <;> cases j : x r.1 <;> cases b₁ : l.2 <;> cases b₂ : r.2 <;>
      simp_all [lit,evalClause]
  | _::_::_::_ => simp [clauseLinks] at ab

private theorem initial_safe (u : List Literal) (f : Formula) (x : Assignment) (model : ModelCode.Model f x) :
    Safe u x (seed u (f.flatMap clauseLinks)) := by
  intro r hr b hb bit start
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  change (Syndrome.pack _ u).testBit (u.idxOf b)=true at bit
  have pos : u[u.idxOf b]?=some b := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb),List.getElem_idxOf]
  rw [ParityFrame.pack_at,pos] at bit
  simp only [Option.map_some,Option.getD_some,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at bit
  rcases bit with rfl|edge
  · exact start
  · obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp edge
    exact edge_sound c x (List.all_eq_true.mp model c hc) a b he start

private theorem read_safe (u : List Literal) (x : Assignment) (rows : Matrix) (safe : Safe u x rows)
    (a b : Literal) (hb : b∈u) (bit : (rowAt rows a).testBit (u.idxOf b)=true)
    (start : lit x a=true) : lit x b=true := by
  induction rows with
  | nil => simp [rowAt] at bit
  | cons head tail ih =>
    obtain ⟨key,mask⟩ := head
    by_cases matchKey : key=a
    · subst key
      exact safe _ List.mem_cons_self b hb (by simpa [rowAt] using bit) start
    · exact ih (fun r hr => safe r (List.mem_cons_of_mem _ hr)) (by simpa [rowAt,matchKey] using bit)

private theorem step_safe (u : List Literal) (x : Assignment) (rows : Matrix) (safe : Safe u x rows)
    (p : Literal) (hp : p∈u) : Safe u x (through u p rows) := by
  intro r hr b hb bit start
  obtain ⟨⟨a,m⟩,hm,rfl⟩ := List.mem_map.mp hr
  change (if m.testBit (u.idxOf p) then m ||| rowAt rows p else m).testBit _=true at bit
  cases path : m.testBit (u.idxOf p) with
  | false => exact safe (a,m) hm b hb (by simpa [path] using bit) start
  | true =>
    have cases' : m.testBit (u.idxOf b)=true ∨ (rowAt rows p).testBit (u.idxOf b)=true := by
      simpa [path,Nat.testBit_or] using bit
    rcases cases' with direct|later
    · exact safe (a,m) hm b hb direct start
    · exact read_safe u x rows safe p b hb later (safe (a,m) hm p hp path start)

theorem closure_sound (u : List Literal) (f : Formula) (x : Assignment) (model : ModelCode.Model f x)
    (a b : Literal) (edge : seen u (close u u (seed u (f.flatMap clauseLinks))) a b=true) :
    lit x a=true → lit x b=true := by
  have loop (todo : List Literal) (rows : Matrix) (safe : Safe u x rows) (members : ∀ p∈todo,p∈u) :
      Safe u x (close u todo rows) := by
    induction todo generalizing rows with
    | nil => exact safe
    | cons p ps ih =>
      exact ih _ (step_safe u x _ safe p (members _ List.mem_cons_self))
        (fun k hk => members k (List.mem_cons_of_mem _ hk))
  obtain ⟨hb,bit⟩ := Bool.and_eq_true_iff.mp edge
  exact read_safe u x _ (loop u _ (initial_safe u f x model) (fun _ h => h))
    a b (List.contains_iff_mem.mp hb) bit

inductive Replacement where
  | fixed (bit : Bool)
  | name (target : Literal)
  deriving Repr, BEq

def read (x : Assignment) : Replacement → Bool
  | .fixed b => b
  | .name l => lit x l

def choose (u : List Literal) (reaches : Literal → Literal → Bool) (v : Nat) : Replacement :=
  let a := (v,true)
  let z := (v,false)
  if reaches z a then .fixed true
  else if reaches a z then .fixed false
  else .name ((u.find? (fun l => reaches a l && reaches l a)).getD a)

private theorem choose_safe (u : List Literal) (reaches : Literal → Literal → Bool) (x : Assignment)
    (safe : ∀ a b, reaches a b=true → lit x a=true → lit x b=true) (v : Nat) :
    read x (choose u reaches v)=x v := by
  unfold choose
  dsimp only
  split
  next h =>
    have yes := safe _ _ h
    cases b : x v <;> simp_all [read,lit]
  next _ =>
    split
    next h =>
      have no := safe _ _ h
      cases b : x v <;> simp_all [read,lit]
    next _ =>
      cases found : u.find? (fun l => reaches (v,true) l && reaches l (v,true)) with
      | none => simp [read,lit]
      | some l =>
        have both := List.find?_some (p := fun t : Literal => reaches (v,true) t && reaches t (v,true)) found
        obtain ⟨fwd,bwd⟩ := Bool.and_eq_true_iff.mp both
        have yes := safe _ _ fwd
        have no := safe _ _ bwd
        cases b : x v <;> cases z : lit x l <;> simp_all [read,lit]

abbrev Chart := List (Nat × Replacement)

def replacement : Chart → Nat → Replacement
  | [],v => .name (v,true)
  | (w,s)::rest,v => if w==v then s else replacement rest v

def project (r : Replacement) (b : Bool) : Replacement :=
  match r with
  | .fixed t => .fixed (t==b)
  | .name (w,s) => .name (w,s==b)

def projectClause (cs : Chart) : Clause → Option Clause
  | [] => some []
  | l::ls =>
    match project (replacement cs l.1) l.2 with
    | .fixed true => none
    | .fixed false => projectClause cs ls
    | .name t => (projectClause cs ls).map (t::·)

private theorem clause_read (cs : Chart) (x : Assignment) (c : Clause) :
    ((projectClause cs c).map (evalClause x)).getD true =
      evalClause (fun v => read x (replacement cs v)) c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    cases h : replacement cs l.1 with
    | fixed b =>
      cases b <;> cases s : l.2 <;> simp_all [projectClause,project,evalClause,read]
    | name w =>
      cases cs' : projectClause cs ls <;> cases a : x w.1 <;> cases b : w.2 <;> cases s : l.2 <;>
        simp_all [projectClause,project,evalClause,read,lit]

def clean (f : Formula) := (normalize f).eraseDups

theorem clean_read (f : Formula) (x : Assignment) : ModelCode.Model (clean f) x ↔ ModelCode.Model f x := by
  change (clean f).all _=true ↔ f.all _=true
  rw [← normalize_models f x]
  simp [clean,List.all_eq_true]

def substitute (cs : Chart) (f : Formula) := clean (f.filterMap (projectClause cs))

theorem substitution_readback (cs : Chart) (f : Formula) (x : Assignment) :
    ModelCode.Model (substitute cs f) x ↔ ModelCode.Model f (fun v => read x (replacement cs v)) := by
  rw [substitute,clean_read]
  simp only [ModelCode.Model,List.all_eq_true,List.mem_filterMap]
  constructor
  · intro h c hc
    rw [← clause_read]
    cases key : projectClause cs c with
    | none => rfl
    | some r => exact h r ⟨c,hc,key⟩
  · rintro h r ⟨c,hc,key⟩
    have yes := h c hc
    rwa [← clause_read,key] at yes

def domain (f : Formula) := (variables (f.filter (fun c => c.length≤2))).mergeSort

def literals (names : List Nat) := names.flatMap (fun v => [(v,false),(v,true)])

def chart (f : Formula) : Chart :=
  let ns := domain f
  let u := literals ns
  let paths := close u u (seed u (f.flatMap clauseLinks))
  ns.map (fun v => (v,choose u (seen u paths) v))

theorem chart_fixes_models (f : Formula) (x : Assignment) (model : ModelCode.Model f x) (v : Nat) :
    read x (replacement (chart f) v)=x v := by
  let u := literals (domain f)
  let can := seen u (close u u (seed u (f.flatMap clauseLinks)))
  have valid := choose_safe u can x (closure_sound u f x model)
  have loop (ns : List Nat) : read x (replacement (ns.map (fun w => (w,choose u can w))) v)=x v := by
    induction ns with
    | nil => simp [replacement,read,lit]
    | cons w ws ih =>
      by_cases h : w=v
      · subst w; simpa [replacement] using valid v
      · simpa [replacement,h] using ih
  exact loop (domain f)

def stage (f : Formula) : Formula :=
  if !(f.any fun c => 0<c.length && c.length≤2) then f else substitute (chart f) f

theorem stage_readback (f : Formula) : HasModel (stage f) ↔ HasModel f := by
  unfold stage
  split
  · rfl
  · constructor
    · rintro ⟨x,h⟩
      exact ⟨_,(substitution_readback _ _ _).mp h⟩
    · rintro ⟨x,h⟩
      refine ⟨x,(substitution_readback _ _ _).mpr ?_⟩
      simpa only [chart_fixes_models f x h] using h

def iterate : Nat → Formula → Formula
  | 0,f => f
  | k+1,f =>
    let next := stage f
    if (variables next).length < (variables f).length then iterate k next else next

def reduce (f : Formula) := iterate ((variables f).length+1) (clean f)

theorem reduce_readback (f : Formula) : HasModel (reduce f) ↔ HasModel f := by
  have loop (fuel : Nat) (g : Formula) : HasModel (iterate fuel g) ↔ HasModel g := by
    induction fuel generalizing g with
    | zero => rfl
    | succ n ih =>
      unfold iterate
      dsimp only
      split <;> simp only [ih,stage_readback]
  exact (loop _ _).trans (exists_congr (clean_read f))

/-- The original bit budget also pays for solving a smaller residual. -/
def residual (f : Formula) := ScopedFixing.reduced (reduce f)

theorem residual_readback (f : Formula) : HasModel (residual f) ↔ HasModel f :=
  (ScopedFixing.reduced_readback _).trans (reduce_readback f)

def decide? (f : Formula) := ScopedFixing.finish? (Boundary.budget f) (residual f)

theorem decide_sound (f : Formula) {b : Bool} (done : decide? f=some b) :
    b=true ↔ HasModel f := (ScopedFixing.finish_sound _ _ done).trans (residual_readback f)

def solve (f : Formula) : Bool :=
  let r := residual f
  match ScopedFixing.finish? (Boundary.budget f) r with
  | some b => b
  | none => WindowCount.solve 0 r

theorem solve_readback (f : Formula) : solve f=true ↔ HasModel f := by
  unfold solve
  dsimp only
  cases h : ScopedFixing.finish? (Boundary.budget f) (residual f) with
  | some v => exact (ScopedFixing.finish_sound _ _ h).trans (residual_readback f)
  | none => exact (WindowCount.solve_readback _ _).trans (residual_readback f)

end GAlgebra.SatReadback.ImplicationQuotient
