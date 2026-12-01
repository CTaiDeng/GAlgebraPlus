import GAlgebra.ResearchFamilies

set_option autoImplicit false
namespace GAlgebra.Research.Logic

/-- A model at each of the two endpoints separates the two derivability
    questions. Validity is only required of derivations of the base theory. -/
theorem independent_of_models {F M : Type _} (proves : F → Prop) (models : M → Prop)
    (holds : M → F → Prop) (neg : F → F) (p : F)
    (sound : ∀ m, models m → ∀ f, proves f → holds m f)
    (complement : ∀ m, holds m (neg p) ↔ ¬ holds m p)
    (positive : ∃ m, models m ∧ holds m p) (negative : ∃ m, models m ∧ ¬ holds m p) :
    ¬ proves p ∧ ¬ proves (neg p) := by
  obtain ⟨m,hm,pos⟩ := positive
  obtain ⟨n,hn,anti⟩ := negative
  exact ⟨fun h => anti (sound n hn _ h), fun h => (complement m).mp (sound m hm _ h) pos⟩

/-- Implicational proof rules, the usual derivability conditions and a
    diagonal sentence. No reflection principle is assumed. -/
structure Provability (F : Type _) where
  arrow : F → F → F
  box : F → F
  derives : F → Prop
  mp : ∀ {a b}, derives (arrow a b) → derives a → derives b
  compose : ∀ {a b c}, derives (arrow a b) → derives (arrow b c) → derives (arrow a c)
  share : ∀ {a b c}, derives (arrow a (arrow b c)) → derives (arrow a b) → derives (arrow a c)
  necessitate : ∀ {a}, derives a → derives (box a)
  distribute : ∀ a b, derives (arrow (box (arrow a b)) (arrow (box a) (box b)))
  introspect : ∀ a, derives (arrow (box a) (box (box a)))
  fixed : ∀ a, ∃ g, derives (arrow g (arrow (box g) a)) ∧ derives (arrow (arrow (box g) a) g)

theorem loeb {F : Type _} (d : Provability F) (a : F)
    (reflection : d.derives (d.arrow (d.box a) a)) : d.derives a := by
  obtain ⟨g,forward,back⟩ := d.fixed a
  have h := d.mp (d.distribute g (d.arrow (d.box g) a)) (d.necessitate forward)
  have lift := d.compose h (d.distribute (d.box g) a)
  have first := d.share lift (d.introspect g)
  have last := d.compose first reflection
  exact d.mp last (d.necessitate (d.mp back last))

theorem consistency_boundary {F : Type _} (d : Provability F) (bottom : F)
    (consistent : ¬ d.derives bottom) : ¬ d.derives (d.arrow (d.box bottom) bottom) :=
  fun h => consistent (loeb d bottom h)

/-- A shallow standard-model interpretation of arithmetic. The predicates
    may contain parameters, quantifiers and arbitrary instances of induction. -/
inductive Arithmetic : {E : Type} → (E → Prop) → Prop where
  | truth {E} : Arithmetic (fun _ : E => True)
  | mp {E} {p q : E → Prop} : Arithmetic (fun e => p e → q e) → Arithmetic p → Arithmetic q
  | generalize {E} {p : E → Nat → Prop} :
      Arithmetic (fun z : E × Nat => p z.1 z.2) → Arithmetic (fun e => ∀ n, p e n)
  | specialize {E} {p : E → Nat → Prop} (t : E → Nat) :
      Arithmetic (fun e => ∀ n, p e n) → Arithmetic (fun e => p e (t e))
  | successor {E} (t u : E → Nat) :
      Arithmetic (fun e => Nat.succ (t e) ≠ 0 ∧ (Nat.succ (t e) = Nat.succ (u e) → t e = u e))
  | recursion {E} (t u : E → Nat) :
      Arithmetic (fun e => t e + 0 = t e ∧ t e + (u e+1) = (t e + u e)+1 ∧
        t e * 0 = 0 ∧ t e * (u e+1) = t e * u e + t e)
  | induction {E} (p : E → Nat → Prop) :
      Arithmetic (fun e => p e 0 → (∀ n, p e n → p e (n+1)) → ∀ n, p e n)

theorem arithmetic_sound {E : Type} {p : E → Prop} (d : Arithmetic p) : ∀ e, p e := by
  induction d with
  | truth => exact fun _ => True.intro
  | mp _ _ hp h => exact fun e => hp e (h e)
  | generalize _ ih => exact fun e n => ih (e,n)
  | specialize t _ ih => exact fun e => ih e (t e)
  | successor t u => exact fun _ => ⟨Nat.succ_ne_zero _,Nat.succ.inj⟩
  | recursion t u => exact fun _ => ⟨rfl,rfl,Nat.mul_zero _,Nat.mul_succ ..⟩
  | induction p => exact fun e base step n => Nat.rec base step n

theorem arithmetic_consistent : ¬ Arithmetic (fun _ : Unit => (0 : Nat) = 1) :=
  fun d => Nat.zero_ne_one (arithmetic_sound d ())

/-- Truth of the standard diagonal sentence and both syntactic exclusions
    for a theory sound in the indicated interpretation. -/
theorem diagonal_truth {F : Type _} (prov trueAt : F → Prop) (neg box : F → F) (g : F)
    (sound : ∀ f, prov f → trueAt f) (no : trueAt (neg g) ↔ ¬ trueAt g)
    (codesProof : trueAt (box g) ↔ prov g) (fixed : trueAt g ↔ ¬ trueAt (box g)) :
    trueAt g ∧ ¬ prov g ∧ ¬ prov (neg g) := by
  have unprovable : ¬ prov g := fun h => fixed.mp (sound g h) (codesProof.mpr h)
  have truth := fixed.mpr (fun h => unprovable (codesProof.mp h))
  exact ⟨truth, unprovable, fun h => no.mp (sound _ h) truth⟩

/-- Finite numeral checks in the Rosser argument. The two local compilation
    rules say exactly which bounded checks a weak arithmetic must express. -/
theorem rosser_exclusion (positive negative : Nat → Prop)
    (consistent : (∃ i, positive i) → ¬ ∃ j, negative j)
    (refute : ∀ i, positive i → (∀ j, j ≤ i → ¬ negative j) → ∃ j, negative j)
    (affirm : ∀ j, negative j → (∀ i, i < j → ¬ positive i) → ∃ i, positive i) :
    (¬ ∃ i, positive i) ∧ (¬ ∃ j, negative j) := by
  have pos : ¬ ∃ i, positive i := by
    rintro ⟨i,hi⟩
    have no := consistent ⟨i,hi⟩
    exact no (refute i hi (fun j _ hj => no ⟨j,hj⟩))
  exact ⟨pos,fun ⟨j,hj⟩ => pos (affirm j hj (fun i _ hi => pos ⟨i,hi⟩))⟩

/-- The branch compiler takes an executable Boolean procedure. -/
structure Programming (P : Type _) where
  halts : P → P → Prop
  executable : (P → Bool) → Prop
  branch : ∀ b, executable b → ∃ d, ∀ x, halts d x ↔ b x = false

theorem diagonal_undecidable {P : Type _} (u : Programming P) :
    ¬ ∃ b, u.executable b ∧ ∀ x, b x = true ↔ u.halts x x := by
  rintro ⟨b,hb,correct⟩
  obtain ⟨d,behavior⟩ := u.branch b hb
  have bad := (correct d).trans (behavior d)
  cases h : b d <;> simp [h] at bad

theorem diophantine_reduction {P I : Type _} (u : Programming P) (equation : P → I)
    (integerRoot : I → Prop) (alg : (I → Bool) → Prop)
    (compile : ∀ b, alg b → u.executable (fun p => b (equation p)))
    (represents : ∀ p, integerRoot (equation p) ↔ u.halts p p) :
    ¬ ∃ b, alg b ∧ ∀ i, b i = true ↔ integerRoot i := by
  rintro ⟨b,hb,ok⟩
  exact diagonal_undecidable u ⟨_,compile b hb,fun p => (ok _).trans (represents p)⟩

def orbit {S : Type _} (step : S → S) (x : S) : Nat → S
  | 0 => x
  | n+1 => step (orbit step x n)

theorem nonhalting_iff_invariant {S : Type _} (step : S → S) (stop : S → Prop) (x : S) :
    (∀ n, ¬ stop (orbit step x n)) ↔
    ∃ safe : S → Prop, safe x ∧ (∀ s, safe s → safe (step s)) ∧ ∀ s, safe s → ¬ stop s := by
  constructor
  · intro avoids
    refine ⟨fun s => ∃ n, orbit step x n = s, ⟨0,rfl⟩, ?_, ?_⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨n+1,rfl⟩
    · rintro _ ⟨n,rfl⟩
      exact avoids n
  · rintro ⟨safe,start,closed,avoids⟩ n
    apply avoids
    induction n with
    | zero => exact start
    | succ n ih => exact closed _ ih

/-- All binary programs shorter than n have at most 2^n-1 distinct outputs,
    including the possibility that some programs do not terminate. -/
theorem incompressible_word (n : Nat) (output : Nat → Option Nat) :
    ∃ x, x < 2^n ∧ ∀ p, p < 2^n-1 → output p ≠ some x := by
  let short := List.range (2^n-1)
  let images := short.filterMap output
  have positive : 0 < 2^n := Nat.pow_pos (by decide)
  apply Classical.byContradiction
  intro no
  have covers : List.range (2^n) ⊆ images := by
    intro x hx
    apply Classical.byContradiction
    intro absent
    apply no
    refine ⟨x,List.mem_range.mp hx,?_⟩
    intro p hp eq
    exact absent (List.mem_filterMap.mpr ⟨p,List.mem_range.mpr hp,eq⟩)
  have h := (List.nodup_range (n := 2^n)).length_le_of_subset covers
  have cap := List.length_filterMap_le output short
  simp only [List.length_range] at h
  change images.length ≤ (List.range (2^n-1)).length at cap
  simp only [List.length_range] at cap
  omega

/-- The contradiction in the proof-search argument applies to the actual
    compiled search program, not to a noncomputable choice of a witness. -/
theorem description_exclusion {X P : Type _} (cost : P → Nat) (exec : P → X → Prop)
    (K : X → Nat) (shortest : ∀ p x, exec p x → K x ≤ cost p)
    (search : P) (level : Nat) (size : cost search ≤ level) :
    ¬ ∃ x, exec search x ∧ level < K x := by
  rintro ⟨x,hx,hk⟩
  exact (Nat.not_lt_of_ge (Nat.le_trans (shortest _ _ hx) size)) hk

/-- A compiler with a sublinear self-delimiting parameter and an effective
    proof enumerator cannot return a certified description above its threshold. -/
theorem proof_search_ceiling {X P : Type _} (cost : P → Nat) (run : P → X → Prop)
    (K : X → Nat) (shortest : ∀ p x, run p x → K x ≤ cost p)
    (certifies : X → Nat → Prop) (sound : ∀ x k, certifies x k → k < K x)
    (search : Nat → P)
    (enumerates : ∀ k, (∃ x n, k ≤ n ∧ certifies x n) →
      ∃ y n, run (search k) y ∧ k ≤ n ∧ certifies y n)
    (overhead : ∃ k, cost (search k) ≤ k) :
    ∃ k, ∀ x n, k ≤ n → ¬ certifies x n := by
  obtain ⟨k,hk⟩ := overhead
  refine ⟨k,?_⟩
  intro x n le h
  obtain ⟨y,m,executed,lower,proof⟩ := enumerates k ⟨x,n,le,h⟩
  exact description_exclusion cost run K shortest _ _ hk
    ⟨y,executed,Nat.lt_of_le_of_lt lower (sound y m proof)⟩

end GAlgebra.Research.Logic
