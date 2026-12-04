import GAlgebra.SatFibreDirections

namespace GAlgebra.SatReadback.MedianFrame

open Eikonal AffineJoin FibreDirections

/-- Up to three shared affine observations suffice to verify a local change on every fibre. -/
structure Move where
  axes : List Nat
  before : Faces
  after : Faces
  deriving Inhabited

def constant? (n : Nat) (cell face : List Row) : Option Bool :=
  if !feasible n (cell++face) then some false
  else if AffineFibre.implies n cell face then some true else none

theorem constant_read (n : Nat) (cell face : List Row) (x : Bits n)
    (atCell : Models n x cell) (b : Bool) (done : constant? n cell face=some b) :
    (b=true ↔ Models n x face) := by
  unfold constant? at done
  split at done
  next empty =>
    obtain rfl : false=b := Option.some.inj done
    constructor
    · intro impossibleBit; cases impossibleBit
    · intro h
      have feasible' := (feasible_iff n (cell++face)).mpr
        ⟨x,List.forall_mem_append.mpr ⟨atCell,h⟩⟩
      simp [feasible'] at empty
  next =>
    split at done
    next all =>
      obtain rfl : true=b := Option.some.inj done
      exact ⟨fun _ => (AffineFibre.implies_readback ..).mp all x atCell,fun _ => rfl⟩
    next => contradiction

def covered? (n : Nat) (cell : List Row) : Faces → Option Bool
  | [] => some false
  | s::rest => do
    let b ← constant? n cell s
    if b then return true else covered? n cell rest

theorem covered_read (n : Nat) (cell : List Row) (x : Bits n) (atCell : Models n x cell)
    (faces : Faces) (b : Bool) (done : covered? n cell faces=some b) :
    (b=true ↔ ∃ face∈faces, Models n x face) := by
  induction faces generalizing b with
  | nil => simpa [covered?] using congrArg (·=some true) done.symm
  | cons s tail ih =>
    cases h : constant? n cell s with
    | none => simp [covered?,h] at done
    | some v =>
      have read := constant_read _ _ _ _ atCell v h
      cases v with
      | false => simpa [List.exists_mem_cons,← read] using ih b (by simpa [covered?,h] using done)
      | true =>
        obtain rfl : true=b := by simpa [covered?,h] using done
        exact ⟨fun _ => ⟨s,List.mem_cons_self,read.mp rfl⟩, fun _ => rfl⟩

def checkMove (n : Nat) (base : List Row) (m : Move) :=
  m.axes.length≤3 && (Boundary.words m.axes).all (fun p =>
    let cell := p++base
    match covered? n cell m.before, covered? n cell m.after with
    | some a,some b => a==b
    | _,_ => false)

private theorem at_word (y : Assignment) (axes : List Nat) : Boundary.word y axes ∈ Boundary.words axes := by
  induction axes with
  | nil => simp [Boundary.word,Boundary.words]
  | cons v vs ih =>
    cases h : y v <;> simp_all [Boundary.word,Boundary.words]

theorem move_read (n : Nat) (base : List Row) (m : Move) (passed : checkMove n base m=true)
    (x : Bits n) (hx : Models n x base) : Avoid n x m.before ↔ Avoid n x m.after := by
  let y := dot n x
  let p := Boundary.word y m.axes
  have atP : Models n x p := by simp [Models,Holds,p,Boundary.word,y]
  have atCell : Models n x (p++base) := List.forall_mem_append.mpr ⟨atP,hx⟩
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp passed).2 p (at_word ..)
  cases a : covered? n (p++base) m.before <;> cases b : covered? n (p++base) m.after <;>
    simp [a,b] at test
  rename_i s t
  subst t
  have eqv := (covered_read _ _ _ atCell m.before s a).symm.trans (covered_read _ _ _ atCell m.after s b)
  simpa only [Avoid,not_exists,not_and] using not_congr eqv

def sameFaces (s t : Faces) := s.all t.contains && t.all s.contains

theorem same_read (n : Nat) (x : Bits n) (s t : Faces) (test : sameFaces s t=true) :
    Avoid n x s ↔ Avoid n x t := by
  have parts := Bool.and_eq_true_iff.mp test
  exact ⟨fun h a ha => h a (List.contains_iff_mem.mp (List.all_eq_true.mp parts.2 a ha)),
    fun h a ha => h a (List.contains_iff_mem.mp (List.all_eq_true.mp parts.1 a ha))⟩

/-- Every emitted pivot equation holds on the original affine candidate space. -/
theorem pivots_hold (n : Nat) (x : Bits n) (k : Nat) (rs : List Row) (ok : Models n x rs) :
    ∀ p∈(eliminate k rs).1, Holds n x p.2 := by
  induction k generalizing rs with
  | zero => simp [eliminate,eliminateWith]
  | succ k ih =>
    cases h : rs.find? (fun r : Row => r.1.testBit k) with
    | none => simpa [eliminate,eliminateWith,h] using ih rs ok
    | some p =>
      have hp : Holds n x p := ok p (List.mem_of_find?_eq_some h)
      have rest : Models n x (rs.map (clear k p)) := by
        intro r member
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
        have pt := ok t ht
        unfold clear clearWith
        split
        · exact (dot_xor n x t.1 p.1).trans (by rw [show dot n x t.1=t.2 from pt,show dot n x p.1=p.2 from hp])
        · exact pt
      simpa [eliminate,eliminateWith,h] using And.intro hp (ih _ rest)

def project (pivots : List Pivot) (f : Faces) := f.map (List.map (reduce pivots))

theorem project_read (n : Nat) (x : Bits n) (pivots : List Pivot)
    (valid : ∀ p∈pivots, Holds n x p.2) (f : Faces) :
    Avoid n x (project pivots f) ↔ Avoid n x f := by
  simp only [Avoid,project,Models,List.forall_mem_map,reduce_readback pivots n x valid]

def compactMove (ps : List Pivot) (m : Move) : Move :=
  ⟨m.axes.map (fun v => (reduce ps (v,false)).1), project ps m.before, project ps m.after⟩

theorem compact_read (n : Nat) (base : List Row) (m : Move)
    (good : checkMove n [] (compactMove (eliminate n base).1 m)=true)
    (x : Bits n) (hx : Models n x base) : Avoid n x m.before ↔ Avoid n x m.after := by
  have ps := pivots_hold n x n base hx
  have localEq := move_read n [] _ good x (by simp [Models])
  exact (project_read n x _ ps _).symm.trans (localEq.trans (project_read n x _ ps _))

def round? (n : Nat) (base : List Row) (current : Faces) (moves : List Move) : Option Faces :=
  let ps := (eliminate n base).1
  if sameFaces current (moves.flatMap Move.before) && moves.all (fun m => checkMove n [] (compactMove ps m))
  then some (moves.flatMap Move.after) else none

theorem round_read (n : Nat) (base : List Row) (current next : Faces) (moves : List Move)
    (done : round? n base current moves=some next) (x : Bits n) (hx : Models n x base) :
    Avoid n x current ↔ Avoid n x next := by
  dsimp only [round?] at done
  split at done
  next passed =>
    obtain rfl := Option.some.inj done
    obtain ⟨cover,localOK⟩ := Bool.and_eq_true_iff.mp passed
    rw [same_read n x current _ cover]
    simp only [Avoid,List.forall_mem_flatMap]
    exact forall_congr' fun m => forall_congr' fun hm => compact_read n base m (List.all_eq_true.mp localOK m hm) x hx
  next => contradiction

def replay (n : Nat) (base : List Row) (current : Faces) : List (List Move) → Option Faces
  | [] => some current
  | step::rest => do
    let next ← round? n base current step
    replay n base next rest

theorem replay_read (n : Nat) (base : List Row) (steps : List (List Move)) (current final : Faces)
    (done : replay n base current steps=some final) (x : Bits n) (hx : Models n x base) :
    Avoid n x current ↔ Avoid n x final := by
  induction steps generalizing current with
  | nil => obtain rfl := Option.some.inj done; rfl
  | cons step rest ih =>
    cases h : round? n base current step with
    | none => simp [replay,h] at done
    | some next => exact (round_read _ _ _ _ _ h x hx).trans (ih next (by simpa [replay,h] using done))

def binaryRows (f : Faces) := f.map Boundary.forbid

theorem binary_read (n : Nat) (x : Bits n) (f : Faces) :
    ModelCode.Model (binaryRows f) (dot n x) ↔ Avoid n x f := by
  have row (face : List Row) : evalClause (dot n x) (Boundary.forbid face)=true ↔ ¬Models n x face := by
    constructor
    · intro yes all
      obtain ⟨_,member,bit⟩ := List.any_eq_true.mp yes
      obtain ⟨⟨v,t⟩,hv,rfl⟩ := List.mem_map.mp member
      have eq : dot n x v=t := all _ hv
      change (dot n x v == !t)=true at bit
      cases t <;> simp_all
    · intro no
      apply Classical.byContradiction
      intro miss
      apply no
      rintro ⟨v,t⟩ member
      change dot n x v=t
      apply Classical.byContradiction
      intro ne
      apply miss
      refine List.any_eq_true.mpr ⟨(v,!t),List.mem_map.mpr ⟨(v,t),member,rfl⟩,?_⟩
      change (dot n x v == !t)=true
      cases h : dot n x v <;> cases t <;> simp_all
  simp only [ModelCode.Model,binaryRows,List.all_eq_true,List.forall_mem_map,row,Avoid]

/-- A contradictory implication component certifies the negative answer on raw masks. -/
def refutes (f : Formula) :=
  let vs := variables f
  let u := vs.flatMap fun v => [(v,false),(v,true)]
  let rows := ImplicationQuotient.close u u (ImplicationQuotient.seed u (f.flatMap CutEnergy.clauseLinks))
  let sees := ImplicationQuotient.seen u rows
  f.any List.isEmpty || vs.any fun v => sees (v,false) (v,true) && sees (v,true) (v,false)

theorem refutes_read (f : Formula) (ok : refutes f=true) : ¬CutEnergy.HasModel f := by
  rintro ⟨x,model⟩
  rcases Bool.or_eq_true_iff.mp ok with empty|clash
  · obtain ⟨c,h,z⟩ := List.any_eq_true.mp empty
    have q := List.all_eq_true.mp model c h
    cases c <;> simp [evalClause] at *
  · obtain ⟨v,_,paths⟩ := List.any_eq_true.mp clash
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp paths
    have pos := ImplicationQuotient.closure_sound _ f x model _ _ a
    have neg := ImplicationQuotient.closure_sound _ f x model _ _ b
    cases h : x v <;> simp [ImplicationQuotient.lit,h] at *

structure Receipt where
  rounds : List (List Move)
  ones : Option (List Nat)
  deriving Inhabited

/-- Both signs are checked against the same source. A positive receipt carries actual raw names. -/
def check? (f : Formula) (c : Receipt) : Option Bool := do
  if !SixTypes.candidate f then return false
  let final ← replay (variables f).length (Polynomial.prepare f).linear (sourceFaces f) c.rounds
  if final.all (fun face => face.length≤2) then
    match c.ones with
    | some vs => if f.all (evalClause vs.contains) then some true else none
    | none => if refutes (binaryRows final) then some false else none
  else none

theorem check_read (f : Formula) (c : Receipt) (b : Bool) (done : check? f c=some b) :
    (b=true ↔ CutEnergy.HasModel f) := by
  unfold check? at done
  split at done
  next impossible =>
    obtain rfl : false=b := Option.some.inj done
    constructor
    · intro impossibleBit; cases impossibleBit
    · intro existsModel
      obtain ⟨x,hx,_⟩ := (source_read f).mpr existsModel
      have cand := (feasible_iff ..).mpr ⟨x,hx⟩
      change feasible _ (Polynomial.prepare f).linear=true at cand
      simp [SixTypes.candidate,cand] at impossible
  next =>
    cases h : replay (variables f).length (Polynomial.prepare f).linear (sourceFaces f) c.rounds with
    | none => simp [h] at done
    | some final =>
      by_cases widths : ∀ face∈final, face.length≤2
      · cases guess : c.ones with
        | some vs =>
          by_cases good : f.all (evalClause vs.contains)=true
          · obtain rfl : true=b := by simp [h,guess,good] at done; exact done.2.symm
            exact ⟨fun _ => ⟨_,good⟩,fun _ => rfl⟩
          · simp [h,guess,good] at done
        | none =>
          by_cases neg : refutes (binaryRows final)=true
          · obtain rfl : false=b := by simp [h,guess,neg] at done; exact done.2.symm
            constructor
            · intro impossibleBit; cases impossibleBit
            · intro existsModel
              obtain ⟨x,hx,good⟩ := (source_read f).mpr existsModel
              exact (refutes_read _ neg ⟨_,(binary_read _ x final).mpr ((replay_read _ _ _ _ _ h x hx).mp good)⟩).elim
          · simp [h,guess,neg] at done
      · simp [h,List.all_eq_true,widths] at done

theorem residual_read (f : Formula) (d : Formula → Option Bool)
    (sound : ∀ b, d f=some b → (b=true ↔ CutEnergy.HasModel f)) (gate : SixTypes.front f d=none)
    (c : Receipt) (b : Bool) (done : check? f c=some b) :
    SixTypes.target f (d f) .threeB=b ∧ SixTypes.target f (d f) .fourB= !b := by
  have bit := Bool.eq_iff_iff.mpr ((check_read f c b done).trans (SixTypes.survivor_read f).symm)
  simpa [bit] using SixTypes.residual_fields f d sound gate

theorem nae_split (a b c d : Bool) :
    (¬(a=b ∧ b=c ∧ c=d)) ↔ ∃ u : Bool, ¬(a=b ∧ b=u) ∧ ¬((!u)=c ∧ c=d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem nae_plane (a b c : Bool) : (¬(a=b ∧ b=c)) ↔ ¬((a ^^ b)=false ∧ (a ^^ c)=false) := by
  cases a <;> cases b <;> cases c <;> decide

end GAlgebra.SatReadback.MedianFrame
