import GAlgebra.SatSyndromeFourier

namespace GAlgebra.SatReadback.Syndrome

open AffineJoin

abbrev Digit := Bool × Bool

def nonzero (p : Digit) := p.1 || p.2
def addDigit (p q : Digit) : Digit := (p.1 ^^ q.1,p.2 ^^ q.2)
def omegaDigit (p : Digit) : Digit := (p.2,p.1 ^^ p.2)

/-- The four evaluations of an affine polynomial over F₄. -/
def line (p d : Digit) : List Digit :=
  [p,addDigit p d, addDigit p (omegaDigit d), addDigit (addDigit p d) (omegaDigit d)]

theorem line_live (p d : Digit) :
    (line p d).all nonzero = true ↔ nonzero p = true ∧ d=(false,false) := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,e⟩ := d
  cases a <;> cases b <;> cases c <;> cases e <;> decide

theorem line_distance (p d : Digit) (h : nonzero p || nonzero d) :
    3 ≤ ((line p d).filter nonzero).length := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,e⟩ := d
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all [line, nonzero, addDigit, omegaDigit]

def pairPlus (p q : PairForm) : PairForm := (plus p.1 q.1,plus p.2 q.2)
def omegaForm (p : PairForm) : PairForm := (p.2,plus p.1 p.2)

def readPair {n : Nat} (x : Bits n) (p : PairForm) : Digit := (readForm x p.1,readForm x p.2)

theorem add_read {n : Nat} (x : Bits n) (p q : PairForm) :
    readPair x (pairPlus p q) = addDigit (readPair x p) (readPair x q) := by
  simp [pairPlus,readPair,addDigit,read_plus]

private theorem omega_read {n : Nat} (x : Bits n) (p : PairForm) :
    readPair x (omegaForm p) = omegaDigit (readPair x p) := by
  simp [readPair,omegaForm,read_plus,omegaDigit]

private theorem add_self (p q : Digit) : addDigit p (addDigit p q)=q := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,d⟩ := q
  simp [addDigit]

/-- Discover all four-point affine lines from the input forms, in any order. -/
def slopes (ps : List PairForm) : List PairForm :=
  (ps.flatMap fun p => ps.filterMap fun q =>
    let d := pairPlus p q
    if p != q && ps.contains (pairPlus p (omegaForm d)) && ps.contains (pairPlus q (omegaForm d))
    then some d else none).eraseDups

theorem slopes_zero {n : Nat} (x : Bits n) (ps : List PairForm)
    (ok : ps.all (liveForm x)=true) (d : PairForm) (member : d ∈ slopes ps) :
    readPair x d=(false,false) := by
  simp only [slopes,List.mem_eraseDups,List.mem_flatMap,List.mem_filterMap] at member
  obtain ⟨p,hp,q,hq,found⟩ := member
  split at found
  next test =>
    cases found
    obtain ⟨t,ons⟩ := Bool.and_eq_true_iff.mp test
    have ont := (Bool.and_eq_true_iff.mp t).2
    let a := readPair x p
    let b := readPair x q
    let k := addDigit a b
    have third : nonzero (addDigit a (omegaDigit k))=true := by
      have hit := List.all_eq_true.mp ok _ (List.contains_iff_mem.mp ont)
      change nonzero (readPair x _) = true at hit
      simpa only [add_read,omega_read] using hit
    have last : nonzero (addDigit b (omegaDigit k))=true := by
      have hit := List.all_eq_true.mp ok _ (List.contains_iff_mem.mp ons)
      change nonzero (readPair x _) = true at hit
      simpa only [add_read,omega_read] using hit
    have middle : addDigit a k=b := add_self a b
    have all : (line a k).all nonzero=true := by
      simp only [line,middle,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨List.all_eq_true.mp ok _ hp,List.all_eq_true.mp ok _ hq,third,last⟩
    exact (add_read x p q).trans ((line_live a k).mp all).2
  next => contradiction

def locks (ps : List PairForm) : List Row :=
  ((slopes ps).flatMap fun d => [d.1,d.2]).eraseDups

private theorem zero_iff {n : Nat} (x : Bits n) (r : Row) :
    readForm x r=false ↔ Holds n x r := by simp [readForm,Holds]

theorem locks_read {n : Nat} (x : Bits n) (ps : List PairForm) (ok : ps.all (liveForm x)=true) :
    Models n x (locks ps) := by
  intro r hr
  simp only [locks,List.mem_eraseDups,List.mem_flatMap] at hr
  obtain ⟨d,hd,part⟩ := hr
  have h := slopes_zero x ps ok d hd
  rcases List.mem_cons.mp part with rfl | tail
  · exact (zero_iff ..).mp (congrArg Prod.fst h)
  · obtain rfl := List.mem_singleton.mp tail
    exact (zero_iff ..).mp (congrArg Prod.snd h)

/-- Two pair readings agree on all solutions of the established linear equations. -/
def agree (n : Nat) (eqs : List Row) (p q : PairForm) : Bool :=
  let d := pairPlus p q
  p == q || [d.1,d.2].all fun r => !feasible n ((r.1,!r.2)::eqs)

private theorem agree_read {n : Nat} (x : Bits n) (eqs : List Row) (base : Models n x eqs)
    (p q : PairForm) (yes : agree n eqs p q=true) : readPair x p=readPair x q := by
  rcases Bool.or_eq_true_iff.mp yes with same | forced
  · rw [beq_iff_eq.mp same]
  · have zero (r : Row) (h : (!feasible n ((r.1,!r.2)::eqs))=true) : readForm x r=false := by
      apply (zero_iff ..).mpr
      cases eq : dot n x r.1 == r.2 with
      | true => exact beq_iff_eq.mp eq
      | false =>
        have opposite : Holds n x (r.1,!r.2) := by
          unfold Holds; cases v : dot n x r.1 <;> cases w : r.2 <;> simp_all
        have feasibleNow := (feasible_iff ..).mpr ⟨x,List.forall_mem_cons.mpr ⟨opposite,base⟩⟩
        simp [feasibleNow] at h
    let d := pairPlus p q
    have h₁ := zero d.1 (List.all_eq_true.mp forced _ List.mem_cons_self)
    have h₂ := zero d.2 (List.all_eq_true.mp forced _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hz : readPair x d=(false,false) := Prod.ext h₁ h₂
    rw [add_read] at hz
    exact Prod.ext (by simpa [addDigit] using congrArg Prod.fst hz)
      (by simpa [addDigit] using congrArg Prod.snd hz)

def thin (n : Nat) (eqs : List Row) : List PairForm → List PairForm
  | [] => []
  | p::ps =>
    let tail := thin n eqs ps
    if tail.any (agree n eqs p) then tail else p::tail

private theorem thin_read {n : Nat} (x : Bits n) (eqs : List Row) (base : Models n x eqs) (ps : List PairForm) :
    (thin n eqs ps).all (liveForm x) = ps.all (liveForm x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [thin]
    split
    next test =>
      obtain ⟨q,hq,same⟩ := List.any_eq_true.mp test
      have val : liveForm x p=liveForm x q := congrArg nonzero (agree_read x eqs base p q same)
      cases ok : (thin n eqs ps).all (liveForm x)
      · simp [← ih,ok]
      · have h := List.all_eq_true.mp ok q hq
        simp [← ih,ok,val,h]
    next => simp [ih]

structure Repair where
  equations : List Row
  pairs : List PairForm

def repair (n : Nat) (ps : List PairForm) : Repair :=
  let eqs := locks ps
  ⟨eqs, if eqs.isEmpty then ps.eraseDups else thin n eqs ps⟩

theorem repair_readback {n : Nat} (x : Bits n) (ps : List PairForm) :
    ps.all (liveForm x)=true ↔ Models n x (repair n ps).equations ∧
      (repair n ps).pairs.all (liveForm x)=true := by
  have same (base : Models n x (locks ps)) : (repair n ps).pairs.all (liveForm x) = ps.all (liveForm x) := by
    unfold repair
    dsimp only
    split
    · exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])
    · exact thin_read x _ base ps
  exact ⟨fun ok => ⟨locks_read x ps ok,(same (locks_read x ps ok)).trans ok⟩,
         fun ⟨base,ok⟩ => (same base).symm.trans ok⟩

def repairedSolve (f : Formula) : Bool :=
  let rs := sourceRows f
  let n := (names rs).length+rs.length
  let g := repair n (forms rs)
  decide (0 < numerator g.pairs.length (checksWith n g.equations g.pairs) 0 false)

theorem repaired_solve_readback (f : Formula) (legal : Direction.Width3 f) :
    repairedSolve f = true ↔ ∃ y, ModelCode.Model f y := by
  let rs := sourceRows f
  let n := (names rs).length+rs.length
  let ps := forms rs
  let g := repair n ps
  have bridge : (∃ x : Bits n, ps.all (liveForm x)=true) ↔ ∃ y, ModelCode.Model f y := source_readback f legal
  change decide (0 < numerator g.pairs.length (checksWith n g.equations g.pairs) 0 false)=true ↔ _
  rw [decide_eq_true_eq,positive_readback,← bridge]
  constructor
  · rintro ⟨y,liveY,hy⟩
    obtain ⟨x,rfl,hx⟩ := (checks_with_readback ..).mp hy
    exact ⟨x,(repair_readback ..).mpr ⟨hx,(image_live x g.pairs).symm.trans liveY⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨base,ok⟩ := (repair_readback ..).mp hx
    exact ⟨image x g.pairs,(image_live x g.pairs).trans ok,
      (checks_with_readback ..).mpr ⟨x,rfl,base⟩⟩

end GAlgebra.SatReadback.Syndrome
