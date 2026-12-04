import GAlgebra.SatTargetFields

namespace GAlgebra.SatReadback.FibreDirections

open Eikonal AffineJoin Polynomial

abbrev Faces := List (List Row)
def Avoid (n : Nat) (x : Bits n) (faces : Faces) := ∀ face∈faces, ¬Models n x face
def Live (n : Nat) (base : List Row) (faces : Faces) := ∃ x, Models n x base ∧ Avoid n x faces

def flip (r : Row) : Row := (r.1,!r.2)

private theorem flip_read (n : Nat) (x : Bits n) (r : Row) :
    Holds n x (flip r) ↔ ¬Holds n x r := by
  change (dot n x r.1 = !r.2) ↔ ¬dot n x r.1 = r.2
  cases r.2 <;> cases dot n x r.1 <;> decide

/-- On the current fibre, return linear equations for the complement of one forbidden face. -/
def complement? (n : Nat) (base face : List Row) : Option (List Row) :=
  if !feasible n (face++base) then some []
  else if AffineFibre.implies n base face then some [(0,true)]
  else (face.find? (fun r => AffineFibre.implies n (r::base) face)).map (fun r => [flip r])

theorem complement_read (n : Nat) (base face out : List Row) (x : Bits n)
    (hx : Models n x base) (done : complement? n base face=some out) :
    Models n x out ↔ ¬Models n x face := by
  unfold complement? at done
  split at done
  next h =>
    obtain rfl := Option.some.inj done
    have no : ¬Models n x face := by
      intro mf
      have yes := (feasible_iff n (face++base)).mpr ⟨x,fun r hr => by
        rcases List.mem_append.mp hr with a|a; exact mf r a; exact hx r a⟩
      simp [yes] at h
    exact ⟨fun _ => no,fun _ _ hem => by simp at hem⟩
  next =>
    split at done
    next h =>
      obtain rfl := Option.some.inj done
      have yes := (AffineFibre.implies_readback ..).mp h x hx
      constructor
      · intro m
        have z := m (0,true) (by simp)
        simp [Holds,dot_zero] at z
      · intro h
        exact (h yes).elim
    next =>
      cases selected : face.find? (fun r => AffineFibre.implies n (r::base) face) with
      | none => simp [selected] at done
      | some r =>
        obtain rfl : [flip r]=out := by simpa [selected] using done
        have inside := List.mem_of_find?_eq_some selected
        have im : AffineFibre.implies n (r::base) face=true := List.find?_some (p := fun t => AffineFibre.implies n (t::base) face) selected
        have forces := (AffineFibre.implies_readback ..).mp im
        have same : Models n x face ↔ Holds n x r := ⟨fun mf => mf r inside,fun hr =>
          forces x (fun t ht => by rcases List.mem_cons.mp ht with e|e; exact e ▸ hr; exact hx t e)⟩
        rw [same,← flip_read]
        simp [Models]

def equations? (n : Nat) (base : List Row) : Faces → Option (List Row)
  | [] => some []
  | face::rest => do
    let here ← complement? n base face
    let tail ← equations? n base rest
    return here++tail

theorem equations_read (n : Nat) (base : List Row) (faces : Faces) (x : Bits n)
    (hx : Models n x base) (out : List Row) (done : equations? n base faces=some out) :
    Models n x out ↔ Avoid n x faces := by
  induction faces generalizing out with
  | nil =>
    obtain rfl : []=out := Option.some.inj done
    simp [Models,Avoid]
  | cons c cs ih =>
    cases a : complement? n base c with
    | none => simp [equations?,a] at done
    | some here =>
      cases b : equations? n base cs with
      | none => simp [equations?,a,b] at done
      | some tail =>
        obtain rfl : here++tail=out := by simpa [equations?,a,b] using done
        have split : Models n x (here++tail) ↔ Models n x here ∧ Models n x tail := by
          constructor
          · intro h
            exact ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩
          · rintro ⟨l,r⟩ a ha
            rcases List.mem_append.mp ha with h|h; exact l a h; exact r a h
        rw [split,complement_read _ _ _ _ _ hx a,ih _ b]
        simp [Avoid]

def leaf? (n : Nat) (base : List Row) (faces : Faces) : Option Bool :=
  if !feasible n base then some false else
    (equations? n base faces).map (fun rs => feasible n (rs++base))

theorem leaf_read (n : Nat) (base : List Row) (faces : Faces) {b : Bool}
    (done : leaf? n base faces=some b) : b=true ↔ Live n base faces := by
  unfold leaf? at done
  split at done
  next h =>
    obtain rfl := Option.some.inj done
    constructor
    · intro h; contradiction
    · rintro ⟨x,hx,_⟩
      have yes := (feasible_iff ..).mpr ⟨x,hx⟩
      simp [yes] at h
  next =>
    cases eqs : equations? n base faces with
    | none => simp [eqs] at done
    | some rs =>
      obtain rfl : feasible n (rs++base)=b := by simpa [eqs] using done
      rw [feasible_iff]
      constructor
      · rintro ⟨x,h⟩
        have hx : Models n x base := fun r hr => h r (List.mem_append_right _ hr)
        exact ⟨x,hx,(equations_read _ _ _ _ hx _ eqs).mp (fun r hr => h r (List.mem_append_left _ hr))⟩
      · rintro ⟨x,hx,ok⟩
        have hr := (equations_read _ _ _ _ hx _ eqs).mpr ok
        exact ⟨x,fun r h => by rcases List.mem_append.mp h with a|a; exact hr r a; exact hx r a⟩

theorem split_read (n : Nat) (base : List Row) (faces : Faces) (v : Nat) :
    Live n base faces ↔ Live n ((v,false)::base) faces ∨ Live n ((v,true)::base) faces := by
  constructor
  · rintro ⟨x,hx,ok⟩
    have h : Models n x ((v,dot n x v)::base) := fun r hr => by
      rcases List.mem_cons.mp hr with e|e; exact e ▸ rfl; exact hx r e
    cases b : dot n x v
    · exact Or.inl ⟨x,b ▸ h,ok⟩
    · exact Or.inr ⟨x,b ▸ h,ok⟩
  · rintro (⟨x,hx,ok⟩ | ⟨x,hx,ok⟩) <;> exact ⟨x,fun r hr => hx r (by simp [hr]),ok⟩

/-- Every leaf on an accepted chart is linear. The option also checks uncertified charts. -/
def evaluate? (n : Nat) (faces : Faces) : List Nat → List Row → Option Bool
  | [], base => leaf? n base faces
  | v::vs, base => do
    let low ← evaluate? n faces vs ((v,false)::base)
    if low then return true
    evaluate? n faces vs ((v,true)::base)

theorem evaluate_read (n : Nat) (faces : Faces) (dirs : List Nat) (base : List Row)
    {b : Bool} (done : evaluate? n faces dirs base=some b) : b=true ↔ Live n base faces := by
  induction dirs generalizing base b with
  | nil => exact leaf_read _ _ _ done
  | cons v vs ih =>
    rw [split_read _ _ _ v]
    cases lo : evaluate? n faces vs ((v,false)::base) with
    | none => simp [evaluate?,lo] at done
    | some l =>
      have eq := ih _ lo
      cases l with
      | true =>
        obtain rfl : true=b := by simpa [evaluate?,lo] using done
        exact ⟨fun _ => Or.inl (eq.mp rfl),fun _ => rfl⟩
      | false =>
        have hi : evaluate? n faces vs ((v,true)::base)=some b := by simpa [evaluate?,lo] using done
        have no : ¬ Live n ((v,false)::base) faces := fun h => Bool.noConfusion (eq.mpr h)
        simpa [no] using ih _ hi

/-- A two-dimensional plane in a row modulo the directions already observed. -/
def obstruction? (n : Nat) (base : List Row) (faces : Faces) (dirs : List Nat) : Option (Nat × Nat) :=
  let p := (eliminate n (base ++ dirs.map (fun v => (v,false)))).1
  faces.findSome? fun face =>
    match (((face.map (fun r => (reduce p r).1)).filter (· != 0)).eraseDups) with
    | a::b::_ => some (a,b)
    | _ => none

def chart? (n : Nat) (base : List Row) (faces : Faces) : Nat → List Nat → Option (List Nat)
  | 0, dirs => if (obstruction? n base faces dirs).isNone then some dirs else none
  | fuel+1, dirs =>
    match obstruction? n base faces dirs with
    | none => some dirs
    | some (a,b) =>
      (chart? n base faces fuel (a::dirs)).orElse fun _ =>
        (chart? n base faces fuel (b::dirs)).orElse fun _ => chart? n base faces fuel ((a ^^^ b)::dirs)

def sourceFaces (f : Formula) := (AffineCount.compile f).clauses.map (AffineCount.failure (variables f))

theorem source_read (f : Formula) :
    Live (variables f).length (Polynomial.prepare f).linear (sourceFaces f) ↔ CutEnergy.HasModel f := by
  let ns := variables f
  let g := Polynomial.prepare f
  have row (x : Bits ns.length) (c : Clause) :
      (¬Models ns.length x (AffineCount.failure ns c)) ↔ evalClause (named ns x) c=true := by
    rw [← AffineCount.linear_read,AffineCount.failure_read]
    cases evalClause (named ns x) c <;> decide
  have avoid (x : Bits ns.length) (hx : Models _ x g.linear) :
      Avoid ns.length x (sourceFaces f) ↔ ModelCode.Model f (named ns x) := by
    change (∀ s∈(AffineCount.trim ns g.linear g.chosen).map (AffineCount.failure ns), ¬Models ns.length x s) ↔ _
    simp only [List.forall_mem_map,row,← List.all_eq_true,AffineCount.trim_readback ns x g.linear hx]
    exact ⟨fun h => (prepare_readback f x).mpr ⟨h,hx⟩,fun h => ((prepare_readback f x).mp h).1⟩
  constructor
  · rintro ⟨x,hx,s⟩
    exact ⟨_,(avoid x hx).mp s⟩
  · rintro ⟨y,hy⟩
    let x := encode ns y
    have m := ModelCode.model_transfer f y _ hy (fun v hv => (original_bit ns y v hv).symm)
    have hx := ((prepare_readback f x).mp m).2
    exact ⟨x,hx,(avoid x hx).mpr m⟩

def decide? (k : Nat) (f : Formula) : Option Bool :=
  let n := (variables f).length
  let base := (Polynomial.prepare f).linear
  let faces := sourceFaces f
  if !feasible n base then some false else do
    let dirs ← chart? n base faces k []
    evaluate? n faces dirs base

theorem decide_read (k : Nat) (f : Formula) {b : Bool} (done : decide? k f=some b) :
    b=true ↔ SixTypes.root f .survivor := by
  rw [SixTypes.survivor_read,← source_read]
  unfold decide? at done
  dsimp only at done
  split at done
  next h =>
    obtain rfl := Option.some.inj done
    constructor
    · intro h; contradiction
    · rintro ⟨x,hx,_⟩
      have yes := (feasible_iff ..).mpr ⟨x,hx⟩
      simp [yes] at h
  next =>
    cases found : chart? (variables f).length (Polynomial.prepare f).linear (sourceFaces f) k [] with
    | none => simp [found] at done
    | some ds => exact evaluate_read _ _ ds _ (by simpa [found] using done)

/-- Preserve the six original types relative to the frozen method, even after a repair. -/
def repair? (k : Nat) (d : Formula → Option Bool) (f : Formula) : Option SixTypes.Kind :=
  match SixTypes.front f d with
  | some t => some t
  | none => (decide? k f).map (fun b => if b then .threeB else .fourB)

theorem repair_read (k : Nat) (d : Formula → Option Bool) (f : Formula)
    (good : ∀ b, d f=some b → (b=true ↔ CutEnergy.HasModel f)) (t : SixTypes.Kind)
    (done : repair? k d f=some t) : SixTypes.Original f (d f) t := by
  apply (SixTypes.original_iff ..).mpr
  apply (SixTypes.raw_iff f (d f) good t).mp
  cases gate : SixTypes.front f d with
  | some u =>
    obtain rfl : u=t := by simpa [repair?,gate] using done
    exact SixTypes.front_read _ _ _ gate
  | none =>
    rw [SixTypes.remaining _ _ gate]
    cases b : decide? k f with
    | none => simp [repair?,gate,b] at done
    | some yes =>
      have s := Bool.eq_iff_iff.mpr (decide_read _ _ b)
      simpa [repair?,gate,b,s] using done

def clock (f : Formula) := (2+f.length+(f.map List.length).sum).log2

def current? (f : Formula) := repair? (clock f) WitnessSpan.decide? f

/-- The expensive field is invoked only in the unresolved branch. -/
def classifyAll (f : Formula) : SixTypes.Kind :=
  match current? f with
  | some k => k
  | none => SixTypes.rawKind f (WitnessSpan.decide? f)

theorem classifyAll_read (f : Formula) :
    SixTypes.Original f (WitnessSpan.decide? f) (classifyAll f) := by
  cases h : current? f with
  | some t => exact (show classifyAll f=t by simp [classifyAll,h]) ▸
      repair_read _ _ _ (fun _ => WitnessSpan.decide_sound f) t h
  | none =>
    apply (SixTypes.original_iff ..).mpr
    apply (SixTypes.raw_iff _ _ (fun _ => WitnessSpan.decide_sound f) _).mp
    simp [classifyAll,h]

end GAlgebra.SatReadback.FibreDirections
