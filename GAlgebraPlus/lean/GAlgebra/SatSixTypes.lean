import GAlgebra.SatWitnessSpan

namespace GAlgebra.SatReadback.SixTypes

open Eikonal AffineJoin Polynomial

/-- Three boundary observations live on the same raw assignment and affine slice. -/
inductive Channel where
  | candidate | excluded | survivor
  deriving DecidableEq, Repr

def initial (f : Formula) (j : Channel) (x : Bits (variables f).length) : Bool :=
  let a := AffineCount.linearOK _ x (Polynomial.prepare f).linear
  let b := f.all (evalClause (named (variables f) x))
  match j with
  | .candidate => a
  | .excluded => a && !b
  | .survivor => a && b

/-- Existential projection of a boundary readout along a Boolean coordinate. -/
def field : (n : Nat) → (Bits n → Bool) → Bool
  | 0, g => g ()
  | n+1, g => field n (fun x => g (false,x)) || field n (fun x => g (true,x))

theorem field_unique (u : (n : Nat) → (Bits n → Bool) → Bool)
    (vertex : ∀ g, u 0 g=g ())
    (step : ∀ n g, u (n+1) g=(u n (fun x => g (false,x)) || u n (fun x => g (true,x)))) :
    ∀ n g, u n g=field n g := by
  intro n
  induction n with
  | zero => exact vertex
  | succ n ih => intro g; rw [step,field,ih,ih]

theorem field_read (n : Nat) (g : Bits n → Bool) : field n g=true ↔ ∃ x, g x=true := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨(),h⟩,fun ⟨x,h⟩ => by cases x; exact h⟩
  | succ n ih =>
    rw [field,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨x,h⟩ | ⟨x,h⟩)
      · exact ⟨(false,x),h⟩
      · exact ⟨(true,x),h⟩
    · rintro ⟨⟨b,x⟩,h⟩
      cases b
      · exact Or.inl ⟨x,h⟩
      · exact Or.inr ⟨x,h⟩

/-- Each query can prescribe any affine equations, including parity pins. -/
def onSlice (f : Formula) (p : List Row) (j : Channel) : Bool :=
  field (variables f).length (fun x => AffineCount.linearOK _ x p && initial f j x)

theorem slice_read (f : Formula) (p : List Row) (j : Channel) :
    onSlice f p j=true ↔ ∃ x, Models (variables f).length x p ∧ initial f j x=true := by
  simp only [onSlice,field_read,Bool.and_eq_true,AffineCount.linear_read]

/-- Cutting in an arbitrary dual direction gives the same field on each affine chart. -/
theorem slice_equation (f : Formula) (p : List Row) (j : Channel) (v : Nat) :
    onSlice f p j = (onSlice f ((v,false)::p) j || onSlice f ((v,true)::p) j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,slice_read,slice_read,slice_read]
  have extend (x : Bits (variables f).length) (h : Models _ x p) :
      Models _ x ((v,dot _ x v)::p) := fun r hr => by
    rcases List.mem_cons.mp hr with e|e; exact e ▸ rfl; exact h r e
  constructor
  · rintro ⟨x,h,q⟩
    have ex := extend x h
    cases b : dot _ x v
    · exact Or.inl ⟨x,b ▸ ex,q⟩
    · exact Or.inr ⟨x,b ▸ ex,q⟩
  · rintro (⟨x,h,q⟩ | ⟨x,h,q⟩) <;> exact ⟨x,fun r hr => h r (by simp [hr]),q⟩

def root (f : Formula) (j : Channel) := field _ (initial f j)

theorem root_partition (f : Formula) :
    root f .candidate = (root f .excluded || root f .survivor) := by
  apply Bool.eq_iff_iff.mpr
  simp only [root,field_read,Bool.or_eq_true,initial,Bool.and_eq_true]
  constructor
  · rintro ⟨x,h⟩
    cases q : f.all (evalClause (named (variables f) x))
    · exact Or.inl ⟨x,h,by simp [q]⟩
    · exact Or.inr ⟨x,h,q⟩
  · rintro (⟨x,h,_⟩ | ⟨x,h,_⟩) <;> exact ⟨x,h⟩

theorem survivor_read (f : Formula) : root f .survivor=true ↔ CutEnergy.HasModel f := by
  rw [root,field_read]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(Bool.and_eq_true_iff.mp h).2⟩
  · rintro ⟨y,hy⟩
    let ns := variables f
    let x := encode ns y
    have m := ModelCode.model_transfer f y _ hy (fun v hv => (original_bit ns y v hv).symm)
    have a := ((prepare_readback f x).mp m).2
    exact ⟨x,Bool.and_eq_true_iff.mpr ⟨(AffineCount.linear_read ..).mpr a,m⟩⟩

def candidate (f : Formula) := feasible (variables f).length (Polynomial.prepare f).linear

def excluded (f : Formula) := !(AffineCount.compile f).clauses.isEmpty

theorem candidate_read (f : Formula) : candidate f=root f .candidate := by
  apply Bool.eq_iff_iff.mpr
  simp only [candidate,root,initial,field_read,feasible_iff,AffineCount.linear_read]

theorem excluded_read (f : Formula) : excluded f=root f .excluded := by
  apply Bool.eq_iff_iff.mpr
  let ns := variables f
  let g := Polynomial.prepare f
  change (!(AffineCount.trim ns g.linear g.chosen).isEmpty)=true ↔ _
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff,root,field_read,initial,Bool.and_eq_true,
    Bool.not_eq_true',AffineCount.linear_read]
  constructor
  · intro nonempty
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨member,h⟩ := List.mem_filter.mp hc
    obtain ⟨x,m⟩ := (feasible_iff ..).mp h
    have base : Models ns.length x g.linear := fun r hr => m r (List.mem_append_right _ hr)
    have fail : Models ns.length x (AffineCount.failure ns c) := fun r hr => m r (List.mem_append_left _ hr)
    have bad := (AffineCount.linear_read ..).mpr fail
    rw [AffineCount.failure_read] at bad
    refine ⟨x,base,?_⟩
    cases yes : f.all (evalClause (named ns x)) with
    | false => rfl
    | true =>
      have keep := List.all_eq_true.mp ((prepare_readback f x).mp yes).1 c member
      exact keep.symm.trans (by simpa only [Bool.not_eq_true'] using bad)
  · rintro ⟨x,base,bad⟩
    have fails : g.chosen.all (evalClause (named ns x))=false := by
      cases v : g.chosen.all (evalClause (named ns x)) with
      | false => rfl
      | true => exact Bool.noConfusion (bad.symm.trans ((prepare_readback f x).mpr ⟨v,base⟩))
    obtain ⟨c,hc,no⟩ := List.all_eq_false.mp fails
    have fail : Models ns.length x (AffineCount.failure ns c) := (AffineCount.linear_read ..).mp (by
      rw [AffineCount.failure_read, Bool.eq_false_iff.mpr no]; rfl)
    have mem : c ∈ AffineCount.trim ns g.linear g.chosen :=
      List.mem_filter.mpr ⟨hc,(feasible_iff ..).mpr ⟨x,fun r hr => by
        rcases List.mem_append.mp hr with e|e; exact fail r e; exact base r e⟩⟩
    intro empty
    simp [empty] at mem

inductive Kind where
  | one | two | threeA | threeB | fourA | fourB
  deriving DecidableEq, Repr

def Kind.accepts : Kind → Bool
  | .two | .threeA | .threeB => true
  | _ => false

def classify (a e : Bool) (d : Option Bool) (s : Bool) : Kind :=
  if !a then .one else if !e then .two else
    match d with
    | some true => .threeA
    | some false => .fourA
    | none => if s then .threeB else .fourB

def Signature (a e s : Bool) (d : Option Bool) : Kind → Prop
  | .one => a=false
  | .two => a=true ∧ e=false
  | .threeA => e=true ∧ s=true ∧ d=some true
  | .threeB => e=true ∧ s=true ∧ d=none
  | .fourA => a=true ∧ s=false ∧ d=some false
  | .fourB => a=true ∧ s=false ∧ d=none

theorem six_iff (a e s : Bool) (d : Option Bool)
    (cover : a=(e || s)) (sound : ∀ b, d=some b → b=s) (k : Kind) :
    classify a e d s=k ↔ Signature a e s d k := by
  cases a <;> cases e <;> cases s <;> cases d with
  | none => cases k <;> simp_all [classify,Signature]
  | some b => cases b <;> cases k <;> simp_all [classify,Signature]

def rawKind (f : Formula) (d : Option Bool) :=
  classify (candidate f) (excluded f) d (root f .survivor)

theorem raw_iff (f : Formula) (d : Option Bool)
    (good : ∀ b, d=some b → (b=true ↔ CutEnergy.HasModel f)) (k : Kind) :
    rawKind f d=k ↔ Signature (root f .candidate) (root f .excluded) (root f .survivor) d k := by
  rw [rawKind,candidate_read,excluded_read]
  exact six_iff _ _ _ d (root_partition f) (fun b h =>
    Bool.eq_iff_iff.mpr ((good b h).trans (survivor_read f).symm)) k

def HasCandidate (f : Formula) : Prop :=
  ∃ x, Models (variables f).length x (Polynomial.prepare f).linear

def HasExcluded (f : Formula) : Prop :=
  ∃ x, Models (variables f).length x (Polynomial.prepare f).linear ∧
    f.all (evalClause (named (variables f) x))=false

/-- Original definitions by raw assignments. No field or classification algorithm occurs here. -/
def Original (f : Formula) (d : Option Bool) : Kind → Prop
  | .one => ¬HasCandidate f
  | .two => HasCandidate f ∧ ¬HasExcluded f
  | .threeA => HasExcluded f ∧ CutEnergy.HasModel f ∧ d=some true
  | .threeB => HasExcluded f ∧ CutEnergy.HasModel f ∧ d=none
  | .fourA => HasCandidate f ∧ ¬CutEnergy.HasModel f ∧ d=some false
  | .fourB => HasCandidate f ∧ ¬CutEnergy.HasModel f ∧ d=none

theorem original_iff (f : Formula) (d : Option Bool) (k : Kind) :
    Original f d k ↔ Signature (root f .candidate) (root f .excluded) (root f .survivor) d k := by
  have a : root f .candidate=true ↔ HasCandidate f := by
    simp only [root,field_read,initial,AffineCount.linear_read,HasCandidate]
  have e : root f .excluded=true ↔ HasExcluded f := by
    simp only [root,field_read,initial,Bool.and_eq_true,Bool.not_eq_true',AffineCount.linear_read,HasExcluded]
  have s := survivor_read f
  cases k <;> simp only [Original,Signature,← a,← e,← s,Bool.not_eq_true]

theorem unique_kind (f : Formula) (d : Option Bool)
    (good : ∀ b, d=some b → (b=true ↔ CutEnergy.HasModel f)) :
    ∃ k, Original f d k ∧ ∀ t, Original f d t → t=k := by
  have eq (k : Kind) := (raw_iff f d good k).trans (original_iff f d k).symm
  exact ⟨_,(eq _).mp rfl,fun t ht => ((eq t).mpr ht).symm⟩

/-- The four proved branches execute without requesting the survivor field. -/
def front (f : Formula) (d : Formula → Option Bool) : Option Kind :=
  if !candidate f then some .one else if !excluded f then some .two else
    (d f).map (fun b => if b then .threeA else .fourA)

theorem front_read (f : Formula) (d : Formula → Option Bool) (k : Kind) (h : front f d=some k) :
    rawKind f (d f)=k := by
  cases a : candidate f <;> cases e : excluded f <;> cases hd : d f with
  | none => simp_all [front,rawKind,classify]
  | some b => cases b <;> simp_all [front,rawKind,classify]

theorem remaining (f : Formula) (d : Formula → Option Bool) (h : front f d=none) :
    rawKind f (d f) = (if root f .survivor then .threeB else .fourB) := by
  cases a : candidate f <;> cases e : excluded f <;> cases hd : d f with
  | none => simp_all [front,rawKind,classify]
  | some b => cases b <;> simp_all [front]

/-- The residual machine sees the original formula alone. -/
def join (d : Formula → Option Bool) (residual : Formula → Bool) (f : Formula) :=
  match front f d with
  | some k => k.accepts
  | none => residual f

theorem accepted_iff (f : Formula) (d : Option Bool)
    (sound : ∀ b, d=some b → (b=true ↔ CutEnergy.HasModel f)) :
    (rawKind f d).accepts=true ↔ CutEnergy.HasModel f := by
  have hs := (raw_iff f d sound _).mp rfl
  have cov := root_partition f
  rw [← survivor_read]
  cases tag : rawKind f d <;> rw [tag] at hs <;>
    simp_all [Kind.accepts,Signature,Bool.or_eq_true] <;> grind

theorem separator_iff (d : Formula → Option Bool) (residual : Formula → Bool)
    (sound : ∀ f b, d f=some b → (b=true ↔ CutEnergy.HasModel f)) :
    (∀ f, (join d residual f=true ↔ CutEnergy.HasModel f)) ↔
    (∀ f, front f d=none → residual f=root f .survivor) := by
  constructor
  · intro all f h
    exact Bool.eq_iff_iff.mpr ((by simpa [join,h] using all f : residual f=true ↔ CutEnergy.HasModel f).trans
      (survivor_read f).symm)
  · intro good f
    cases h : front f d with
    | none => simpa [join,h,good f h] using survivor_read f
    | some k =>
      have v := accepted_iff f (d f) (sound f)
      rw [front_read _ _ _ h] at v
      simpa [join,h] using v

end GAlgebra.SatReadback.SixTypes
