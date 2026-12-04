import GAlgebra.SatChoiceProjection
import GAlgebra.SatReadback

namespace GAlgebra.SatReadback.PaletteFibre

open Eikonal

theorem transport {C : Type} (left right perm : C → C)
    (inject : ∀ u v, right u = right v → u = v)
    (flat : ∀ x, right (perm x) = left x) (x y : C) :
    y ≠ perm x ↔ right y ≠ left x := by
  rw [← flat x]
  exact ⟨fun h e => h (inject _ _ e), fun h e => h (congrArg right e)⟩

def far (phase raised : Bool) : Option Bool := if raised then none else some phase

theorem recover (x : Option Bool) (shadow : Bool) : far (x.getD shadow) x.isNone = x := by
  cases x <;> rfl

theorem near_edge (p raised y : Bool) :
    far p raised ≠ some y ↔ raised = true ∨ p ≠ y := by
  cases raised <;> simp [far]

theorem far_edge (p q raised lifted : Bool) (diff : p ≠ q) :
    far p raised ≠ far q lifted ↔ raised = false ∨ lifted = false := by
  cases raised <;> cases lifted <;> simp [far,diff]

/-- A shadow only has to supply the two cross inequalities on each far edge.
It may be shared, and the near graph can have further edges. -/
theorem shadow_field {U X : Type} (edge : U → U → Prop)
    (valid : (U → Option Bool) → X → Prop) (shadow : X → U → Bool)
    (covered : ∀ x y, valid x y → ∀ u v, edge u v →
      x u ≠ x v ∧ some (shadow y u) ≠ x v ∧ x u ≠ some (shadow y v)) :
    (∃ x y, valid x y) ↔
      ∃ (p flag : U → Bool) (y : X), (∀ u v, edge u v → p u ≠ p v) ∧
        (∀ u, flag u = true → p u = shadow y u) ∧ valid (fun u => far (p u) (flag u)) y := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨fun u => (x u).getD (shadow y u), fun u => (x u).isNone,y,?_,?_,?_⟩
    · intro u v link
      obtain ⟨a,b,c⟩ := covered x y h u v link
      exact Method.recolor_edge _ _ _ _ a b c
    · intro u hu
      cases hbit : x u <;> simp_all
    · simpa only [recover] using h
  · rintro ⟨p,flag,y,_,_,h⟩
    exact ⟨_,y,h⟩

inductive Path {U : Type} (edge : U → U → Prop) (a : U) : U → Prop where
  | here : Path edge a a
  | step {u v} : Path edge a u → edge u v → Path edge a v

theorem phase_constant {U : Type} (edge : U → U → Prop) (p q : U → Bool)
    (first : ∀ u v, edge u v → p u ≠ p v) (second : ∀ u v, edge u v → q u ≠ q v)
    {a b : U} (path : Path edge a b) : (p a ^^ q a) = (p b ^^ q b) := by
  induction path with
  | here => rfl
  | @step u v _ arc ih =>
    apply ih.trans
    have changeBoth (i j k l : Bool) (a : i ≠ j) (b : k ≠ l) : (i ^^ k)=(j ^^ l) := by
      cases i <;> cases j <;> cases k <;> cases l <;> simp_all
    exact changeBoth _ _ _ _ (first u v arc) (second u v arc)

theorem paired_clauses {C D : Type} (s : List C) (t : List D) (p : C → Prop) (q : D → Prop) :
    ((∀ c ∈ s, p c) ∨ (∀ d ∈ t, q d)) ↔ ∀ c ∈ s, ∀ d ∈ t, p c ∨ q d := by
  classical
  constructor
  · rintro (h|h) c hc d hd
    · exact Or.inl (h _ hc)
    · exact Or.inr (h _ hd)
  · intro cross
    by_cases all : ∀ c ∈ s, p c
    · exact Or.inl all
    · right
      intro d hd
      exact Classical.byContradiction fun missed => all fun c hc => (cross c hc d hd).resolve_right missed

/-- Eliminate one private Boolean bit. Empty positive or negative families are allowed. -/
theorem resolve_bit {C D : Type} (s : List C) (t : List D) (p : C → Prop) (q : D → Prop) :
    (∃ b : Bool, (∀ c ∈ s, b=true ∨ p c) ∧ (∀ d ∈ t, b=false ∨ q d)) ↔
      ∀ c ∈ s, ∀ d ∈ t, p c ∨ q d := by
  rw [← paired_clauses]
  constructor
  · rintro ⟨b,h,k⟩
    cases b with
    | false => exact Or.inl (by simpa using h)
    | true => exact Or.inr (by simpa using k)
  · rintro (h | k)
    · exact ⟨false, fun c hc => Or.inr (h c hc), fun _ _ => Or.inl rfl⟩
    · exact ⟨true, fun _ _ => Or.inl rfl, fun d hd => Or.inr (k d hd)⟩

theorem hull_read {X C D : Type} (s : List C) (t : List D) (p : X → C → Prop)
    (q : X → D → Prop) (hull : X → Prop)
    (common : ∀ x, ((∀ c ∈ s, p x c) ∨ (∀ d ∈ t, q x d)) → hull x) :
    (∀ x, hull x ↔ (∀ c ∈ s, p x c) ∨ (∀ d ∈ t, q x d)) ↔
      ∀ x, hull x → ∀ c ∈ s, ∀ d ∈ t, p x c ∨ q x d := by
  constructor
  · intro h x hx
    exact (paired_clauses ..).mp ((h x).mp hx)
  · intro h x
    exact ⟨fun hx => (paired_clauses ..).mpr (h x hx), common x⟩

theorem boundary_join {I X Y : Type} (left : I → X → Prop) (right : I → Y → Prop)
    (i : I) : (∃ x y, left i x ∧ right i y) ↔ (∃ x, left i x) ∧ ∃ y, right i y := by
  constructor
  · rintro ⟨x,y,h,k⟩; exact ⟨⟨x,h⟩,⟨y,k⟩⟩
  · rintro ⟨⟨x,h⟩,⟨y,k⟩⟩; exact ⟨x,y,h,k⟩

def avoids (v : Option Bool) (a b : Bool) := v ≠ some a ∧ v ≠ some b

private theorem forced (v : Option Bool) (a b : Bool) (different : a ≠ b)
    (h : avoids v a b) : v = none := by
  cases v with
  | none => rfl
  | some c => cases c <;> cases a <;> cases b <;> simp_all [avoids]

/-- The exact boundary of one far matching edge with two observed spins at each end. -/
theorem matching_edge (a b c d : Bool) :
    (∃ x y : Option Bool, x ≠ y ∧ avoids x a b ∧ avoids y c d) ↔ a=b ∨ c=d := by
  constructor
  · rintro ⟨x,y,ne,h,k⟩
    by_cases same : a=b
    · exact Or.inl same
    · exact Or.inr (Classical.byContradiction fun no => ne ((forced _ _ _ same h).trans (forced _ _ _ no k).symm))
  · rintro (e|e)
    · subst b
      exact ⟨some (!a),none,by simp,by cases a <;> simp [avoids],by simp [avoids]⟩
    · subst d
      exact ⟨none,some (!c),by simp,by simp [avoids],by cases c <;> simp [avoids]⟩

theorem matching_nae (a b c : Bool) :
    (∃ x y : Option Bool, x ≠ y ∧ avoids x a (!b) ∧ avoids y b (!c)) ↔ ¬(a=b ∧ b=c) := by
  rw [matching_edge]
  cases a <;> cases b <;> cases c <;> decide

theorem source_nae (a b c : Bool) :
    (a || b || c)=true ↔ ∃ h : Bool, ¬(a=b ∧ b=h) ∧ ¬((!h)=c ∧ c=false) := by
  cases a <;> cases b <;> cases c <;> decide

abbrev Ends := Option Bool × Option Bool

def realizes (a b c : Bool) (v : Ends) :=
  v.1 ≠ v.2 ∧ avoids v.1 a (!b) ∧ avoids v.2 b (!c)

private theorem edge_iff (a b c : Bool) : (∃ v, realizes a b c v) ↔ ¬(a=b ∧ b=c) := by
  rw [← matching_nae]
  exact ⟨fun ⟨v,h⟩ => ⟨v.1,v.2,h⟩, fun ⟨u,v,h⟩ => ⟨(u,v),h⟩⟩

def literal (w : Assignment) (l : Literal) := w l.1 == l.2

private theorem literal_flip (w : Assignment) (l : Literal) (f : Bool) :
    literal (fun v => w v ^^ f) l = (literal w l ^^ f) := by
  change ((w l.1 ^^ f) == l.2) = ((w l.1 == l.2) ^^ f)
  cases w l.1 <;> cases l.2 <;> cases f <;> decide

/-- Every row has its own auxiliary spin and two private far edges. Both directions
use one common assignment on all original names and a single reference colour. -/
theorem matching_source {I : Type} (l m r : I → Literal) :
    (∃ w : Assignment, ∀ i, (literal w (l i) || literal w (m i) || literal w (r i))=true) ↔
      ∃ (w : Assignment) (ref : Bool) (h : I → Bool) (left right : I → Ends), ∀ i,
        realizes (literal w (l i)) (literal w (m i)) (h i) (left i) ∧
        realizes (!(h i)) (literal w (r i)) ref (right i) := by
  classical
  constructor
  · rintro ⟨w,good⟩
    have row (i) : ∃ h : Bool, ∃ u v : Ends,
        realizes (literal w (l i)) (literal w (m i)) h u ∧ realizes (!h) (literal w (r i)) false v := by
      obtain ⟨h,a,b⟩ := (source_nae ..).mp (good i)
      obtain ⟨u,hu⟩ := (edge_iff ..).mpr a
      obtain ⟨v,hv⟩ := (edge_iff ..).mpr b
      exact ⟨h,u,v,hu,hv⟩
    let h := fun i => Classical.choose (row i)
    have left (i) := Classical.choose_spec (row i)
    have right (i) := Classical.choose_spec (left i)
    exact ⟨w,false,h,(fun i => Classical.choose (left i)),(fun i => Classical.choose (right i)),
      fun i => Classical.choose_spec (right i)⟩
  · rintro ⟨w,ref,h,left,right,edges⟩
    refine ⟨fun v => w v ^^ ref, fun i => ?_⟩
    simp only [literal_flip]
    have first := (edge_iff ..).mp ⟨left i,(edges i).1⟩
    have second := (edge_iff ..).mp ⟨right i,(edges i).2⟩
    have read (a b c t f : Bool) (one : ¬(a=b ∧ b=t)) (two : ¬((!t)=c ∧ c=f)) :
        ((a ^^ f) || (b ^^ f) || (c ^^ f))=true := by
      cases a <;> cases b <;> cases c <;> cases t <;> cases f <;> simp_all
    exact read _ _ _ _ _ first second

theorem two_ports (x y : Bool) :
    (∃ u : Bool, ¬(x=y ∧ y=u) ∧ ¬(x=y ∧ y=(!u))) ↔ x ≠ y := by
  cases x <;> cases y <;> decide

end GAlgebra.SatReadback.PaletteFibre
