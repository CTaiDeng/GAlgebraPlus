import GAlgebra.SatImplicationQuotient

namespace GAlgebra.SatReadback.PrivateResolution

open Eikonal CutEnergy

def mentions (v : Nat) (c : Clause) := c.any (fun l => l.1==v)
def trim (v : Nat) (c : Clause) := c.filter (fun l => l.1!=v)
def pin (x : Assignment) (v : Nat) (bit : Bool) : Assignment :=
  fun w => if w=v then bit else x w

private theorem pin_clause (x : Assignment) (v : Nat) (bit : Bool) (c : Clause) :
    evalClause (pin x v bit) c = (c.contains (v,bit) || evalClause x (trim v c)) := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨w,s⟩ := l
    by_cases eq : w=v
    · subst w
      cases bit <;> cases s <;> simp_all [evalClause,trim,pin]
    · have reverse := Ne.symm eq
      simp_all [evalClause,trim,pin,Bool.or_left_comm]

private theorem outside_read (x : Assignment) (v : Nat) (bit : Bool) (c : Clause)
    (off : mentions v c=false) : evalClause (pin x v bit) c=evalClause x c := by
  apply Bool.eq_iff_iff.mpr
  have same (l : Literal) (hl : l∈c) : pin x v bit l.1=x l.1 := by
    have away := List.any_eq_false.mp off l hl
    simp [pin,show l.1≠v by simpa using away]
  simp only [evalClause,List.any_eq_true]
  exact ⟨fun ⟨l,h,b⟩ => ⟨l,h,by rwa [same l h] at b⟩,
    fun ⟨l,h,b⟩ => ⟨l,h,by rwa [same l h]⟩⟩

def inside (v : Nat) (f : Formula) := f.filter (mentions v)
def outside (v : Nat) (f : Formula) := f.filter (fun c => !mentions v c)

private theorem split_read (v : Nat) (f : Formula) (x : Assignment) (bit : Bool) :
    ModelCode.Model f (pin x v bit) ↔
      ModelCode.Model (inside v f) (pin x v bit) ∧ ModelCode.Model (outside v f) x := by
  simp only [ModelCode.Model,inside,outside,List.all_eq_true,List.mem_filter,Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨fun c hc => h c hc.1,fun c hc => (outside_read x v bit c hc.2) ▸ h c hc.1⟩
  · rintro ⟨hi,ho⟩ c hc
    cases e : mentions v c with
    | true => exact hi c ⟨hc,e⟩
    | false => rw [outside_read x v bit c e]; exact ho c ⟨hc,e⟩

def oriented (v : Nat) (a b : Clause) :=
  a.contains (v,true) && !a.contains (v,false) && b.contains (v,false) && !b.contains (v,true)

private theorem two_rows (v : Nat) (a b : Clause) (x : Assignment) (ok : oriented v a b=true) :
    evalClause x (trim v a++trim v b)=true ↔ ∃ bit, ModelCode.Model [a,b] (pin x v bit) := by
  simp only [oriented,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨ap,an⟩,bn⟩,bp⟩ := ok
  change List.any (trim v a ++ trim v b) _ = true ↔ _
  rw [List.any_append]
  change (evalClause x (trim v a) || evalClause x (trim v b))=true ↔ _
  simp only [ModelCode.Model,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    Bool.exists_bool,pin_clause,ap,an,bn,bp,Bool.false_or,Bool.true_or]
  simp [Bool.or_eq_true]

/-- Eliminate a name only when its two incident rows have opposite polarities. -/
def step? (v : Nat) (f : Formula) : Option Formula := do
  let [a,b] := inside v f | none
  if oriented v a b || oriented v b a then
    return normalize [trim v a ++ trim v b] ++ outside v f
  else none

theorem projection (v : Nat) (f g : Formula) (x : Assignment) (done : step? v f=some g) :
    ModelCode.Model g x ↔ ∃ bit, ModelCode.Model f (pin x v bit) := by
  unfold step? at done
  split at done
  next a b rows =>
    split at done
    next h =>
      obtain rfl := Option.some.inj done
      have pair : evalClause x (trim v a++trim v b)=true ↔
          ∃ bit, ModelCode.Model [a,b] (pin x v bit) := by
        rcases Bool.or_eq_true_iff.mp h with ab|ba
        · exact two_rows v a b x ab
        · simpa [evalClause,List.any_append,Bool.or_comm,ModelCode.Model,Bool.and_comm] using two_rows v b a x ba
      change List.all (normalize [trim v a ++ trim v b] ++ outside v f) (evalClause x)=true ↔ _
      rw [List.all_append,normalize_models]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,pair]
      constructor
      · rintro ⟨⟨t,ht⟩,ho⟩
        exact ⟨t,(split_read ..).mpr ⟨rows ▸ ht,ho⟩⟩
      · rintro ⟨t,ht⟩
        obtain ⟨hi,ho⟩ := (split_read ..).mp ht
        exact ⟨⟨t,rows ▸ hi⟩,ho⟩
    next => contradiction
  next => contradiction

private theorem step_read (v : Nat) (f : Formula) : HasModel ((step? v f).getD f) ↔ HasModel f := by
  cases h : step? v f with
  | none => rfl
  | some g =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨t,ht⟩ := (projection v f g x h).mp hx
      exact ⟨_,ht⟩
    · rintro ⟨x,hx⟩
      have fixed : pin x v (x v)=x := by funext w; by_cases e : w=v <;> simp [pin,e]
      exact ⟨x,(projection v f g x h).mpr ⟨x v,by rwa [fixed]⟩⟩

def sweep : List Nat → Formula → Formula
  | [],f => f
  | v::rest,f => sweep rest ((step? v f).getD f)

def contract (f : Formula) := sweep (variables f) (normalize f)

theorem contract_readback (f : Formula) : HasModel (contract f) ↔ HasModel f := by
  have run (ns : List Nat) (g : Formula) : HasModel (sweep ns g) ↔ HasModel g := by
    induction ns generalizing g with
    | nil => rfl
    | cons v vs ih => exact (ih _).trans (step_read v g)
  exact (run _ _).trans (exists_congr fun x => by simp [ModelCode.Model,normalize_models])

end GAlgebra.SatReadback.PrivateResolution
