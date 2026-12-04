import GAlgebra.SatAffinePorts

namespace GAlgebra.SatReadback.SeparatorBlocks

/-- Compatible bag assignments on shared original names have one global extension. -/
theorem glue_read {I V : Type} (occ : I → V → Prop) (R : I → (V → Bool) → Prop)
    (locality : ∀ i x y, (∀ v, occ i v → x v = y v) → R i x → R i y) :
    (∃ x, ∀ i, R i x) ↔
    ∃ w : I → V → Bool, (∀ i, R i (w i)) ∧
      ∀ i j v, occ i v → occ j v → w i v = w j v := by
  classical
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun _ => x,h,fun _ _ _ _ _ => rfl⟩
  · rintro ⟨w,ok,shared⟩
    let x (v : V) : Bool := if h : ∃ i, occ i v then w (Classical.choose h) v else false
    refine ⟨x,fun i => locality i (w i) x (fun v hv => ?_) (ok i)⟩
    have h : ∃ j, occ j v := ⟨i,hv⟩
    simpa [x,h] using shared i (Classical.choose h) v hv (Classical.choose_spec h)

/-- Every possible cut has a surviving anchor connected to both surviving terminals. -/
theorem anchor_read {V : Type} (keep : V → Prop) (reach : V → V → Prop)
    (symm : ∀ x y, reach x y → reach y x)
    (trans : ∀ x y z, reach x y → reach y z → reach x z)
    (anchor : ∃ a, keep a ∧ ∀ v, keep v → reach a v) :
    ∀ x y, keep x → keep y → reach x y := by
  obtain ⟨a,_,h⟩ := anchor
  exact fun x y hx hy => trans x a y (symm a x (h x hx)) (h y hy)

/-- Removing already satisfied private rows preserves the projection at each boundary word. -/
theorem fixing_read (g : CutEnergy.Fixing) (f : Formula) (ports : List Nat)
    (b : Eikonal.Assignment) (ok : CutEnergy.accepted g f = true)
    (disjoint : ∀ v ∈ ports, g.names.contains v = false) :
    (∃ x, ModelCode.Model f x ∧ ∀ v ∈ ports, x v = b v) ↔
    ∃ y, ModelCode.Model (CutEnergy.outside g f) y ∧ ∀ v ∈ ports, y v = b v := by
  constructor
  · rintro ⟨x,h,p⟩
    exact ⟨x,List.all_eq_true.mpr (fun c hc =>
      List.all_eq_true.mp h c (List.mem_filter.mp hc).1),p⟩
  · rintro ⟨y,h,p⟩
    refine ⟨CutEnergy.restore g y,(CutEnergy.fixing_readback g f ok y).trans h,?_⟩
    intro v hv
    unfold CutEnergy.restore
    rw [disjoint v hv]
    exact p v hv

theorem attachment_read (x p : Bool) : MedianResidual.Mixed x p (!p) := by
  cases x <;> cases p <;> decide

/-- A minimum set of vertex laws entailing a clause forces sensitivity on its cut edges. -/
theorem crossing_read {X : Type} (rest law clause : X → Prop) (flip : X → X)
    (before : ∃ x, rest x ∧ ¬clause x)
    (after : ∀ x, rest x → law x → clause x)
    (repair : ∀ x, rest x → ¬law x → rest (flip x) ∧ law (flip x)) :
    ∃ x, ¬clause x ∧ clause (flip x) := by
  obtain ⟨x,hr,hc⟩ := before
  have hl : ¬law x := fun yes => hc (after x hr yes)
  obtain ⟨hr',hl'⟩ := repair x hr hl
  exact ⟨x,hc,after (flip x) hr' hl'⟩

/-- A clause false under the whole proposal excludes each of its names from any
    self-satisfying restriction of that same proposal. -/
theorem uncovered_read (c : Clause) (guess select : Nat → Bool)
    (bad : ∀ l ∈ c, guess l.1 ≠ l.2)
    (covers : (∃ l ∈ c, select l.1 = true) →
      ∃ t ∈ c, select t.1 = true ∧ guess t.1 = t.2) :
    ∀ l ∈ c, select l.1 = false := by
  intro l hl
  cases h : select l.1 with
  | false => rfl
  | true =>
    obtain ⟨t,ht,_,yes⟩ := covers ⟨l,hl,h⟩
    exact False.elim (bad t ht yes)

/-- Each reduction removes exactly the rows satisfied by its recorded partial word. -/
inductive Reductions : Formula → Formula → Type where
  | done (f : Formula) : Reductions f f
  | step {f g : Formula} (p : CutEnergy.Fixing) (ok : CutEnergy.accepted p f = true)
      (tail : Reductions (CutEnergy.outside p f) g) : Reductions f g

def liftWord {f g : Formula} : Reductions f g → Eikonal.Assignment → Eikonal.Assignment
  | .done _, x => x
  | .step p _ rest, x => CutEnergy.restore p (liftWord rest x)

theorem sequence_lift {f g : Formula} (path : Reductions f g) (x : Eikonal.Assignment) :
    f.all (evalClause (liftWord path x)) = g.all (evalClause x) := by
  induction path with
  | done => rfl
  | step p ok tail ih =>
    exact (CutEnergy.fixing_readback p _ ok _).trans ih

theorem sequence_read {f g : Formula} (path : Reductions f g) :
    CutEnergy.HasModel f ↔ CutEnergy.HasModel g := by
  induction path with
  | done => rfl
  | step p ok tail ih => exact (CutEnergy.fixing_exists p _ ok).trans ih

end GAlgebra.SatReadback.SeparatorBlocks
