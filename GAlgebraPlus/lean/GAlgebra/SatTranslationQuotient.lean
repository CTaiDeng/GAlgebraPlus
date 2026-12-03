import GAlgebra.SatPrivateResolution

namespace GAlgebra.SatReadback.TranslationQuotient

open Eikonal CutEnergy

/-- Signatures use the order of the raw names in a clause. -/
def canonical (f : Formula) : Formula :=
  ((normalize f).map (fun c => c.mergeSort (fun a b => a.1≤b.1))).eraseDups

theorem canonical_read (f : Formula) (x : Assignment) :
    ModelCode.Model (canonical f) x ↔ ModelCode.Model f x := by
  change (canonical f).all _=true ↔ f.all _=true
  rw [← normalize_models f x]
  simp [canonical,List.all_eq_true,evalClause,List.any_eq_true]

def isPeriod (patterns : List Nat) (d : Nat) := patterns.all fun a => patterns.contains (a ^^^ d)

/-- A period must send the chosen first pattern to another listed pattern. -/
def periods : List Nat → List Nat
  | [] => []
  | a::as => (((a::as).map (a ^^^ ·)).filter (isPeriod (a::as))).eraseDups

theorem periods_exact (a : Nat) (as : List Nat) (d : Nat) :
    d ∈ periods (a::as) ↔ isPeriod (a::as) d=true := by
  change d ∈ (((a::as).map (a ^^^ ·)).filter _).eraseDups ↔ _
  rw [List.mem_eraseDups,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have target := List.contains_iff_mem.mp (List.all_eq_true.mp h a List.mem_cons_self)
  exact List.mem_map.mpr ⟨a ^^^ d,target,by simp [← Nat.xor_assoc]⟩

def echelon (width : Nat) (masks : List Nat) : List (Nat × Nat) :=
  (AffineJoin.eliminate width (masks.map (fun m => (m,false)))).1.map (fun p => (p.1,p.2.1))

/-- One solution of the homogeneous system for each free coordinate vector. -/
def kernel (width : Nat) (equations : List Nat) : List Nat :=
  let pivots := echelon width equations
  let free := (List.range width).filter fun j => !pivots.any (fun p => p.1==j)
  free.map fun j => pivots.reverse.foldl (fun word (i,r) =>
    if AffineJoin.dot i (Polynomial.bitsOf i word.testBit) r then word ||| (2^i) else word) (2^j)

def embed (names scope : List Nat) (localMask : Nat) :=
  scope.zipIdx.foldl (fun word (v,j) =>
    if localMask.testBit j then word ||| (2^names.idxOf v) else word) 0

/-- Intersect the inverse images of the translation groups of the support tables. -/
def generators (names : List Nat) (f : Formula) : List (Nat × Nat) :=
  let tables := f.map fun c => (c.map Prod.fst,Syndrome.pack Prod.snd c)
  let scopes := (tables.map Prod.fst).eraseDups
  let checks := scopes.flatMap fun scope =>
    let signs := (tables.filter (fun t => t.1==scope)).map Prod.snd
    (kernel scope.length (periods signs)).map (embed names scope)
  echelon names.length (kernel names.length checks)

def toggle (names : List Nat) (d v : Nat) := d.testBit (names.idxOf v)
def shift (s x : Assignment) : Assignment := fun v => x v ^^ s v
def shiftRow (s : Assignment) (c : Clause) := c.map (fun l => (l.1,l.2 ^^ s l.1))

private theorem shift_clause (s x : Assignment) (c : Clause) :
    evalClause (shift s x) c=evalClause x (shiftRow s c) := by
  apply Bool.eq_iff_iff.mpr
  have bit (l : Literal) : (shift s x l.1==l.2)=(x l.1==(l.2 ^^ s l.1)) := by
    cases a : x l.1 <;> cases l.2 <;> cases t : s l.1 <;> simp [shift,a,t]
  simp only [evalClause,shiftRow,List.any_map,Function.comp_def,bit]

def verifies (s : Assignment) (f : Formula) := f.all (fun c => f.contains (shiftRow s c))

theorem shift_model (f : Formula) (s x : Assignment) (accepted : verifies s f=true)
    (model : ModelCode.Model f x) : ModelCode.Model f (shift s x) := by
  apply List.all_eq_true.mpr
  intro c hc
  rw [shift_clause]
  exact List.all_eq_true.mp model _ (List.contains_iff_mem.mp (List.all_eq_true.mp accepted c hc))

def zeroAt (v : Nat) : ImplicationQuotient.Chart := [(v,.fixed false)]

private theorem pin_zero (x : Assignment) (v : Nat) (h : x v=false) (w : Nat) :
    ImplicationQuotient.read x (ImplicationQuotient.replacement (zeroAt v) w)=x w := by
  by_cases eq : v=w
  · subst w
    simp [zeroAt,ImplicationQuotient.replacement,ImplicationQuotient.read,h]
  · simp [zeroAt,ImplicationQuotient.replacement,ImplicationQuotient.read,ImplicationQuotient.lit,eq]

theorem section_readback (f : Formula) (s : Assignment) (v : Nat) (pivot : s v=true)
    (accepted : verifies s f=true) : HasModel (ImplicationQuotient.substitute (zeroAt v) f) ↔ HasModel f := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(ImplicationQuotient.substitution_readback ..).mp h⟩
  · rintro ⟨x,h⟩
    have lift (y : Assignment) (m : ModelCode.Model f y) (off : y v=false) :
        HasModel (ImplicationQuotient.substitute (zeroAt v) f) := by
      exact ⟨y,(ImplicationQuotient.substitution_readback ..).mpr (by simpa only [pin_zero y v off] using m)⟩
    cases hbit : x v with
    | false => exact lift x h hbit
    | true => exact lift (shift s x) (shift_model f s x accepted h) (by simp [shift,pivot,hbit])

def applyOne (names : List Nat) (p : Nat × Nat) (f : Formula) :=
  match names[p.1]? with
  | none => f
  | some v =>
    let s := toggle names p.2
    if s v && verifies s f then ImplicationQuotient.substitute (zeroAt v) f else f

private theorem one_read (names : List Nat) (p : Nat × Nat) (f : Formula) :
    HasModel (applyOne names p f) ↔ HasModel f := by
  unfold applyOne
  split
  · rfl
  · dsimp only
    split
    next h =>
      obtain ⟨pivot,valid⟩ := Bool.and_eq_true_iff.mp h
      exact section_readback _ _ _ pivot valid
    next => rfl

def quotient (f : Formula) : Formula :=
  let raw := canonical f
  let names := (variables raw).mergeSort
  (generators names raw).foldl (fun g p => applyOne names p g) raw

theorem quotient_readback (f : Formula) : HasModel (quotient f) ↔ HasModel f := by
  have loop (names : List Nat) (ps : List (Nat × Nat)) (g : Formula) :
      HasModel (ps.foldl (fun a p => applyOne names p a) g) ↔ HasModel g := by
    induction ps generalizing g with
    | nil => rfl
    | cons p ps ih => exact (ih _).trans (one_read ..)
  exact (loop _ _ _).trans (exists_congr (canonical_read f))

def residual (f : Formula) :=
  ScopedFixing.reduced (quotient (PrivateResolution.contract (ImplicationQuotient.reduce f)))

theorem residual_readback (f : Formula) : HasModel (residual f) ↔ HasModel f :=
  (ScopedFixing.reduced_readback _).trans ((quotient_readback _).trans
    ((PrivateResolution.contract_readback _).trans (ImplicationQuotient.reduce_readback f)))

def decide? (f : Formula) := ScopedFixing.finish? (Boundary.budget f) (residual f)

theorem decide_sound (f : Formula) {b : Bool} (h : decide? f=some b) :
    b=true ↔ HasModel f := (ScopedFixing.finish_sound _ _ h).trans (residual_readback f)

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

end GAlgebra.SatReadback.TranslationQuotient
