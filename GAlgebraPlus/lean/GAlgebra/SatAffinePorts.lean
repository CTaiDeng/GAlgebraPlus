import GAlgebra.SatPortMoments

namespace GAlgebra.SatReadback.AffinePorts

open Eikonal WindowHull

/-- Each private filling depends on the same boundary assignment. -/
theorem fibre_join {I B : Type} {X : I → Type} (R : (i : I) → B → X i → Prop) (b : B) :
    (∃ fill : (i : I) → X i, ∀ i, R i b (fill i)) ↔ ∀ i, ∃ x, R i b x := by
  constructor
  · rintro ⟨fill,h⟩ i
    exact ⟨fill i,h i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

theorem quotient_read {X Q : Type} (accept : X → Prop) (project : X → Q) (lift : Q → X)
    (exactFibre : ∀ x, accept x ↔ accept (lift (project x))) :
    (∃ x, accept x) ↔ ∃ q, accept (lift q) :=
  ⟨fun ⟨x,h⟩ => ⟨_,(exactFibre x).mp h⟩,fun ⟨q,h⟩ => ⟨lift q,h⟩⟩

theorem four_port (charge a b c d : Bool) :
    (∀ u v w : Bool, (u ^^ v ^^ w) ≠ charge →
      ∃ s : Bool, MedianResidual.Mixed a (b ^^ u) s ∧ MedianResidual.Mixed (!s) (c ^^ v) (d ^^ w)) ↔
      (a ^^ b ^^ c ^^ d)=charge := by
  cases charge <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sign_orthogonality (a b c d : Int) :
    (a+b+c+d)^2+(a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2=4*(a^2+b^2+c^2+d^2) := by grind

theorem row_squares (p q s : Int) :
    (2*s+p-q)^2+(p+q)^2=2*((p+s)^2+(q-s)^2) := by grind

theorem negative_extension (p q : Int) :
    3*((4*p+3*(q-p))^2+(4*q-3*(q-p))^2)-2*(3*(q-p))^2 =
      48*(p^2+q^2)-36*(p-q)^2 := by grind

/-- Replay local clause implications and retain every already established row. -/
def learn (f : Formula) : List PortMoments.Step → Option Formula
  | [] => some f
  | s::tail => if PortMoments.accepts f s then learn (s.clause::f) tail else none

theorem learn_read (f g : Formula) (steps : List PortMoments.Step) (done : learn f steps=some g)
    (x : Assignment) (h : ModelCode.Model f x) : ModelCode.Model g x := by
  induction steps generalizing f with
  | nil => cases done; exact h
  | cons s tail ih =>
    cases ok : PortMoments.accepts f s with
    | false => simp [learn,ok] at done
    | true =>
      apply ih _ (by simpa [learn,ok] using done)
      change evalClause x s.clause && f.all (evalClause x) = true
      simp [PortMoments.step_read f s x ok h,show f.all (evalClause x)=true from h]

abbrev Law := AffineFibre.Equation

def charge : Clause → Bool
  | [] => false
  | l::w => l.2 ^^ charge w

def rule (f : Formula) (r : Law) :=
  r.1.length ≤ max 8 (Nat.log2 (2+(f.map List.length).sum)) &&
  (Boundary.words r.1).all fun w => charge w == r.2 || f.contains (Boundary.forbid w)

private theorem actual_mem (x : Assignment) (ts : List Nat) :
    Boundary.word x ts ∈ Boundary.words ts := by
  induction ts with
  | nil => simp [Boundary.word,Boundary.words]
  | cons a ts ih => cases h : x a <;> simp_all [Boundary.word,Boundary.words]

private theorem actual_charge (x : Assignment) (ts : List Nat) :
    charge (Boundary.word x ts)=xorOn x ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simpa [Boundary.word,charge,xorOn] using congrArg (x a ^^ ·) ih

private theorem false_flip (x : Assignment) (ts : List Nat) :
    evalClause x (Boundary.forbid (Boundary.word x ts))=false := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    change ((x a == !x a) || evalClause x (Boundary.forbid (Boundary.word x ts)))=false
    rw [ih]
    cases x a <;> rfl

theorem rule_read (f : Formula) (r : Law) (pass : rule f r=true)
    (x : Assignment) (model : ModelCode.Model f x) : xorOn x r.1=r.2 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 _ (actual_mem x r.1)
  rcases Bool.or_eq_true_iff.mp h with eq | bad
  · simpa [actual_charge] using beq_iff_eq.mp eq
  · have yes := List.all_eq_true.mp model _ (List.contains_iff_mem.mp bad)
    rw [false_flip] at yes
    contradiction

private theorem append_xor (x : Assignment) (a b : List Nat) :
    xorOn x (a++b)=(xorOn x a ^^ xorOn x b) := by
  induction a with
  | nil => simp [xorOn]
  | cons v a ih => simp [xorOn,ih]

def rhs : List Law → Bool
  | [] => false
  | r::rest => r.2 ^^ rhs rest

theorem sum_read (x : Assignment) (rs : List Law) (models : ∀ r∈rs, xorOn x r.1=r.2) :
    xorOn x (rs.flatMap Prod.fst)=rhs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,append_xor,rhs]
    rw [models r List.mem_cons_self,ih (fun t ht => models t (List.mem_cons_of_mem _ ht))]

def contradiction? (f : Formula) (rs : List Law) :=
  rs.all (rule f) && (BooleanPullback.normal (rs.flatMap Prod.fst)).isEmpty && rhs rs

theorem contradiction_read (f : Formula) (rs : List Law) (done : contradiction? f rs=true) :
    ¬CutEnergy.HasModel f := by
  rintro ⟨x,h⟩
  obtain ⟨hlast,hcharge⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨hrules,hempty⟩ := Bool.and_eq_true_iff.mp hlast
  have empty := List.isEmpty_iff.mp hempty
  have sum := sum_read x rs (fun r hr => rule_read f r (List.all_eq_true.mp hrules r hr) x h)
  rw [← BooleanPullback.normal_functional,empty] at sum
  simp [xorOn,hcharge] at sum

def check? (f : Formula) (ones : Option (List Nat)) (steps : List PortMoments.Step) (rs : List Law) :
    Option Bool := do
  if let some w := ones then
    if f.all (evalClause w.contains) then return true else none
  else
    let g ← learn f steps
    if contradiction? g rs then return false else none

theorem check_read (f : Formula) (ones : Option (List Nat)) (steps : List PortMoments.Step)
    (rs : List Law) (b : Bool) (ok : check? f ones steps rs=some b) :
    b=true ↔ CutEnergy.HasModel f := by
  cases ones with
  | some w =>
    cases pass : f.all (evalClause w.contains) <;> simp [check?,pass] at ok
    exact ⟨fun _ => ⟨_,pass⟩,fun _ => ok⟩
  | none =>
    cases h : learn f steps with
    | none => simp [check?,h] at ok
    | some g =>
      cases p : contradiction? g rs <;> simp [check?,h,p] at ok
      subst b
      exact ⟨by simp,fun ⟨x,hx⟩ => False.elim (contradiction_read _ _ p ⟨x,learn_read _ _ _ h _ hx⟩)⟩

end GAlgebra.SatReadback.AffinePorts
