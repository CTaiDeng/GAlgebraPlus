import GAlgebra.SatEikonal
namespace GAlgebra.SatReadback.Signature

open Eikonal

def Fits (x : Assignment) (p : List Literal) : Prop := ∀ l ∈ p, x l.1 = l.2
def Extends (f : Formula) (p : List Literal) : Prop :=
  ∃ x : Assignment, f.all (evalClause x) = true ∧ Fits x p
def InScope (vs : List Nat) (p : List Literal) : Prop := ∀ l ∈ p, l.1 ∈ vs

theorem fits_cons {x : Assignment} {l : Literal} {p : List Literal} :
    Fits x (l::p) ↔ x l.1 = l.2 ∧ Fits x p := by
  constructor
  · intro h
    exact ⟨h l (by simp), fun a ha => h a (by simp [ha])⟩
  · rintro ⟨h,hs⟩ a ha
    rcases List.mem_cons.mp ha with rfl | keep
    · exact h
    · exact hs a keep

theorem fits_dedup (x : Assignment) (p : List Literal) : Fits x p.eraseDups ↔ Fits x p := by
  simp [Fits]

/-- A failed 3-clause exposes a restriction on at most three coordinates. -/
theorem signature_three (f : Formula) (vs : List Nat) (x : Assignment)
    (arity : ∀ c ∈ f, c.length ≤ 3) (scope : ∀ c ∈ f, InScope vs c) :
    f.all (evalClause x) = true ↔
    ∀ p : List Literal, p.length ≤ 3 → InScope vs p → Fits x p → Extends f p := by
  constructor
  · intro h p _ _ hp
    exact ⟨x,h,hp⟩
  · intro sig
    apply List.all_eq_true.mpr
    intro c hc
    let pins := c.map fun l => (l.1,x l.1)
    have small : pins.length ≤ 3 := by simpa [pins] using arity c hc
    have within : InScope vs pins := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact scope c hc b hb
    have current : Fits x pins := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rfl
    obtain ⟨y,hy,matchPins⟩ := sig pins small within current
    obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp hy c hc)
    have eq : y l.1 = x l.1 := matchPins (l.1,x l.1) (List.mem_map.mpr ⟨l,hl,rfl⟩)
    exact List.any_eq_true.mpr ⟨l,hl,by simpa only [eq] using good⟩

theorem clause_update (f : Formula) (c : Clause) (p : List Literal) :
    Extends (c::f) p ↔ ∃ l ∈ c, Extends f (l::p) := by
  constructor
  · rintro ⟨x,h,hp⟩
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,hl,live⟩ := List.any_eq_true.mp head
    exact ⟨l,hl,x,tail,fits_cons.mpr ⟨beq_iff_eq.mp live,hp⟩⟩
  · rintro ⟨l,hl,x,tail,hp⟩
    obtain ⟨live,rest⟩ := fits_cons.mp hp
    have head : evalClause x c = true := List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr live⟩
    exact ⟨x,Bool.and_eq_true_iff.mpr ⟨head,tail⟩,rest⟩

def pinFormula (f : Formula) (p : List Literal) : Formula := f ++ p.map (fun l => [l])
theorem pinned_threshold (f : Formula) (p : List Literal) (x : Assignment) :
    Extends f p ↔
    solve (obstacle (pinFormula f p)) (variables (pinFormula f p)) x ≤
      (variables (pinFormula f p)).length := by
  rw [terminal_readback]
  unfold Extends
  constructor
  · rintro ⟨y,hy,hp⟩
    refine ⟨y,?_⟩
    rw [pinFormula, List.all_append, Bool.and_eq_true]
    exact ⟨hy, List.all_eq_true.mpr (fun c hc => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      simp [evalClause, hp a ha])⟩
  · rintro ⟨y,h⟩
    simp only [pinFormula,List.all_append,Bool.and_eq_true] at h
    refine ⟨y,h.1,?_⟩
    intro l hl
    have fact := List.all_eq_true.mp h.2 [l] (List.mem_map.mpr ⟨l,hl,rfl⟩)
    simpa [evalClause] using fact

end GAlgebra.SatReadback.Signature
