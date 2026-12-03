import GAlgebra.SatAffineJoin
import GAlgebra.SatDirection

namespace GAlgebra.SatReadback.Polynomial

open AffineJoin Eikonal

abbrev Term := List Nat

/-- Terms use sorted, square-free lists of actual names. -/
def insertName (v : Nat) : Term → Term
  | [] => [v]
  | i::is => if v=i then i::is else if v<i then v::i::is else i::insertName v is

private theorem insert_read (x : Assignment) (v : Nat) (t : Term) :
    (insertName v t).all x = (x v && t.all x) := by
  induction t with
  | nil => simp [insertName]
  | cons i is ih =>
    by_cases eq : v=i
    · subst i; simp [insertName]
    · by_cases lt : v<i
      · simp [insertName,eq,lt]
      · simp [insertName,eq,lt,ih,Bool.and_left_comm]

/-- Over the binary field a positive literal is false at 1+x, a negative one at x. -/
def terms : Clause → List Term
  | [] => [[]]
  | (v,b)::c =>
    let p := terms c
    let vp := p.map (insertName v)
    if b then p++vp else vp

private def parity {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | v::vs => f v ^^ parity f vs

private theorem parity_append {α : Type} (g : α → Bool) (a b : List α) :
    parity g (a++b) = (parity g a ^^ parity g b) := by
  induction a with
  | nil => simp [parity]
  | cons i is ih => simp [parity,ih]

private theorem multiply_read (x : Assignment) (v : Nat) (p : List Term) :
    parity (fun t => t.all x) (p.map (insertName v)) = (x v && parity (fun t => t.all x) p) := by
  induction p with
  | nil => simp [parity]
  | cons a as ih =>
    simp only [List.map_cons,parity,insert_read,ih]
    cases x v <;> simp

theorem clause_readback (x : Assignment) (c : Clause) :
    parity (fun t => t.all x) (terms c) = !evalClause x c := by
  induction c with
  | nil => simp [parity,terms,evalClause]
  | cons l c ih =>
    obtain ⟨v,b⟩ := l
    cases b <;> simp [terms,parity_append,multiply_read,ih,evalClause] <;>
      cases x v <;> cases c.any (fun l => x l.1 == l.2) <;> decide

def highTerms (f : Formula) : List Term :=
  ((f.flatMap terms).filter (fun t => 1 < t.length)).eraseDups

def bitsOf : (n : Nat) → (Nat → Bool) → Bits n
  | 0, _ => ()
  | n+1, y => (y n,bitsOf n y)

theorem dot_zero (n : Nat) (x : Bits n) : dot n x 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,y⟩ := x; simp [dot,ih]

theorem dot_basis (n j : Nat) (y : Nat → Bool) :
    dot n (bitsOf n y) (2^j) = if j<n then y j else false := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [bitsOf,dot,Nat.testBit_two_pow,ih]
    by_cases eq : j=n
    · subst j; simp
    · by_cases lt : j<n
      · simp [eq,lt,show j<n+1 by omega]
      · simp [eq,lt,show ¬j<n+1 by omega]

def named (vs : List Nat) (x : Bits vs.length) : Assignment :=
  fun i => dot vs.length x (2^vs.idxOf i)

def encode (vs : List Nat) (y : Assignment) : Bits vs.length :=
  bitsOf vs.length (fun i => (vs[i]?.map y).getD false)

theorem original_bit (vs : List Nat) (y : Assignment) (v : Nat) (hv : v ∈ vs) :
    named vs (encode vs y) v = y v := by
  have lt := List.idxOf_lt_length_of_mem hv
  simp [named,encode,dot_basis,lt,List.getElem_idxOf]

structure Coeff where
  high : Nat
  low : Row
  deriving Inhabited

def sum (a b : Coeff) : Coeff := ⟨a.high ^^^ b.high, a.low.1 ^^^ b.low.1, a.low.2 ^^ b.low.2⟩

def value {d n : Nat} (z : Bits d) (x : Bits n) (r : Coeff) : Bool :=
  dot d z r.high ^^ (dot n x r.low.1 ^^ r.low.2)

private theorem sum_read {d n : Nat} (z : Bits d) (x : Bits n) (a b : Coeff) :
    value z x (sum a b) = (value z x a ^^ value z x b) := by
  simp only [value,sum,dot_xor]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

def single (vs : List Nat) (columns : List Term) : Term → Coeff
  | [] => ⟨0,0,true⟩
  | [v] => ⟨0,2^vs.idxOf v,false⟩
  | t@(_::_::_) => ⟨2^columns.idxOf t,0,false⟩

def coefficients (vs : List Nat) (columns : List Term) (c : Clause) : Coeff :=
  (terms c).foldr (fun t p => sum (single vs columns t) p) ⟨0,0,false⟩

def products (columns : List Term) (x : Assignment) : Bits columns.length :=
  bitsOf columns.length (fun i => (columns[i]?.map (fun t => t.all x)).getD false)

private theorem single_read (vs : List Nat) (columns : List Term) (x : Bits vs.length)
    (t : Term) (included : 1<t.length → t ∈ columns) :
    value (products columns (named vs x)) x (single vs columns t) = t.all (named vs x) := by
  cases t with
  | nil => simp [single,value,dot_zero]
  | cons v ts =>
    cases ts with
    | nil => simp [single,value,dot_zero,named]
    | cons w ws =>
      have mem := included (by simp)
      have lt := List.idxOf_lt_length_of_mem mem
      simp [single,value,products,dot_basis,dot_zero,lt,List.getElem_idxOf]

theorem row_readback (f : Formula) (vs : List Nat) (x : Bits vs.length) (c : Clause) (hc : c ∈ f) :
    value (products (highTerms f) (named vs x)) x (coefficients vs (highTerms f) c) =
      !evalClause (named vs x) c := by
  rw [← clause_readback]
  unfold coefficients
  have loop (ts : List Term) (included : ∀ t ∈ ts, 1<t.length → t ∈ highTerms f) :
      value (products (highTerms f) (named vs x)) x
        (ts.foldr (fun t p => sum (single vs (highTerms f) t) p) ⟨0,0,false⟩) =
        parity (fun t => t.all (named vs x)) ts := by
    induction ts with
    | nil => simp [value,dot_zero,parity]
    | cons t ts ih =>
      simp only [List.foldr_cons,parity,sum_read,single_read vs _ x t (included t List.mem_cons_self)]
      rw [ih (fun w hw => included w (List.mem_cons_of_mem _ hw))]
  apply loop
  intro t ht size
  simpa [highTerms,size] using (show ∃ c ∈ f, t ∈ terms c from ⟨c,hc,ht⟩)


abbrev Tagged := Clause × Coeff

structure Plan where
  chosen : Formula
  linear : List Row
  deriving Inhabited

private def clearRow (i : Nat) (p : Coeff) (r : Tagged) : Tagged :=
  (r.1, if r.2.high.testBit i then sum r.2 p else r.2)

/-- The selected clauses retain their original literals as their coefficient rows change. -/
def splitRows : Nat → List Tagged → Plan
  | 0, rs => ⟨[],rs.map (fun r => r.2.low)⟩
  | d+1, rs =>
    match rs.find? (fun r => r.2.high.testBit d) with
    | none => splitRows d rs
    | some p =>
      let tail := splitRows d (rs.map (clearRow d p.2))
      ⟨p.1::tail.chosen,tail.linear⟩

private theorem nextValue {d n : Nat} (b : Bool) (z : Bits d) (x : Bits n) (r : Coeff) :
    value (d:=d+1) (b,z) x r = ((b && r.high.testBit d) ^^ value z x r) := by
  simp [value,dot]

private theorem clearValue {d n : Nat} (b : Bool) (z : Bits d) (x : Bits n) (p : Coeff)
    (pivot : p.high.testBit d = true) (valid : value (d:=d+1) (b,z) x p = false) (r : Tagged) :
    value z x (clearRow d p r).2 = value (d:=d+1) (b,z) x r.2 := by
  rw [nextValue,pivot,Bool.and_true] at valid
  rw [nextValue]
  cases hit : r.2.high.testBit d with
  | false => simp [clearRow,hit]
  | true =>
    simp only [clearRow,hit,ite_true,sum_read,Bool.and_true]
    have eq : value z x p = b := by cases b <;> simpa using valid
    rw [eq,Bool.xor_comm]

private def allRows (y : Assignment) (rs : List Tagged) := ∀ r ∈ rs, evalClause y r.1 = true

private theorem all_clear (y : Assignment) (d : Nat) (p : Coeff) (rs : List Tagged) :
    allRows y (rs.map (clearRow d p)) ↔ allRows y rs := by
  constructor
  · intro h r hr
    exact h (clearRow d p r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · intro h t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact h r hr

theorem split_readback {n : Nat} (y : Assignment) (x : Bits n)
    (d : Nat) (rs : List Tagged) (z : Bits d)
    (same : ∀ r ∈ rs, value z x r.2 = !evalClause y r.1) :
    allRows y rs ↔ (splitRows d rs).chosen.all (evalClause y) = true ∧
      Models n x (splitRows d rs).linear := by
  induction d generalizing rs with
  | zero =>
    simp only [splitRows,List.all_nil,true_and,Models,List.mem_map]
    constructor
    · rintro h row ⟨r,hr,rfl⟩
      have eq := same r hr
      simp only [h r hr,Bool.not_true,value,dot,Bool.false_xor] at eq
      simpa [Holds] using eq
    · intro h r hr
      have eq := same r hr
      have ok := h r.2.low ⟨r,hr,rfl⟩
      simp only [Holds] at ok
      simpa [value,dot,ok] using eq.symm
  | succ d ih =>
    obtain ⟨b,z⟩ := z
    cases found : rs.find? (fun r => r.2.high.testBit d) with
    | none =>
      have absent := List.find?_eq_none.mp found
      rw [splitRows]
      simp only [found]
      apply ih rs z
      intro r hr
      simpa [nextValue,Bool.eq_false_iff.mpr (absent r hr)] using same r hr
    | some p =>
      have member := List.mem_of_find?_eq_some found
      have pivot := List.find?_some (p := fun r : Tagged => r.2.high.testBit d) found
      let rest := rs.map (clearRow d p.2)
      have step (keep : evalClause y p.1 = true) :
          allRows y rs ↔ (splitRows d rest).chosen.all (evalClause y) = true ∧
            Models n x (splitRows d rest).linear := by
        rw [← all_clear y d p.2 rs]
        apply ih rest z
        intro t ht
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
        rw [clearValue b z x p.2 pivot (by simp [same p member,keep]),same r hr]
        rfl
      rw [splitRows]
      simp only [found,List.all_cons,Bool.and_eq_true]
      constructor
      · intro h
        have keep := h p member
        obtain ⟨a,l⟩ := (step keep).mp h
        exact ⟨⟨keep,a⟩,l⟩
      · rintro ⟨⟨keep,a⟩,l⟩
        exact (step keep).mpr ⟨a,l⟩

def prepare (f : Formula) : Plan :=
  let vs := variables f
  let hs := highTerms f
  splitRows hs.length (f.map fun c => (c,coefficients vs hs c))

theorem prepare_readback (f : Formula) (x : Bits (variables f).length) :
    ModelCode.Model f (named (variables f) x) ↔
      (prepare f).chosen.all (evalClause (named (variables f) x)) = true ∧
      Models (variables f).length x (prepare f).linear := by
  let vs := variables f
  let cols := highTerms f
  let y := named vs x
  let rs := f.map fun c => (c,coefficients vs cols c)
  have origin : ModelCode.Model f y ↔ allRows y rs := by
    simp [ModelCode.Model,allRows,rs,List.all_eq_true]
  apply origin.trans
  apply split_readback y x cols.length rs (products cols y)
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact row_readback f vs x c hc


theorem relaxation_projection {n : Nat} (x : Bits n) (d : Nat) (rs : List Tagged) :
    (∃ z : Bits d, ∀ r ∈ rs, value z x r.2 = false) ↔ Models n x (splitRows d rs).linear := by
  induction d generalizing rs with
  | zero =>
    simp only [splitRows,Models,List.mem_map]
    constructor
    · rintro ⟨z,h⟩ row ⟨r,hr,rfl⟩
      simpa [value,dot,Holds] using h r hr
    · intro h
      refine ⟨(),fun r hr => ?_⟩
      have ok := h r.2.low ⟨r,hr,rfl⟩
      simp [value,dot,Holds] at ok ⊢
      exact ok
  | succ d ih =>
    rw [splitRows]
    cases found : rs.find? (fun r => r.2.high.testBit d) with
    | none =>
      have absent := List.find?_eq_none.mp found
      simp only
      rw [← ih]
      constructor
      · rintro ⟨⟨b,z⟩,h⟩
        exact ⟨z,fun r hr => by simpa [nextValue,Bool.eq_false_iff.mpr (absent r hr)] using h r hr⟩
      · rintro ⟨z,h⟩
        exact ⟨(false,z),fun r hr => by simpa [nextValue] using h r hr⟩
    | some p =>
      have member := List.mem_of_find?_eq_some found
      have pivot := List.find?_some (p := fun r : Tagged => r.2.high.testBit d) found
      simp only
      rw [← ih]
      constructor
      · rintro ⟨⟨b,z⟩,h⟩
        refine ⟨z,?_⟩
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        rw [clearValue b z x p.2 pivot (h p member) s,h s hs]
      · rintro ⟨z,h⟩
        let b := value z x p.2
        have hp : value (d:=d+1) (b,z) x p.2 = false := by simp [nextValue,pivot,b]
        refine ⟨(b,z),fun r hr => ?_⟩
        rw [← clearValue b z x p.2 pivot hp r]
        exact h (clearRow d p.2 r) (List.mem_map.mpr ⟨r,hr,rfl⟩)

private theorem folded_read {d n : Nat} (z : Bits d) (x : Bits n) (vs : List Nat)
    (cols ts : List Term) :
    value z x (ts.foldr (fun t p => sum (single vs cols t) p) ⟨0,0,false⟩) =
      parity (fun t => value z x (single vs cols t)) ts := by
  induction ts with
  | nil => simp [value,dot_zero,parity]
  | cons a as ih => simp [parity,sum_read,ih]

private def push (w : Term → Bool) (l : Literal) (t : Term) : Bool :=
  (l.2 && w t) ^^ w (insertName l.1 t)

private theorem lifted (w : Term → Bool) (l : Literal) (c : Clause) :
    parity w (terms (l::c)) = parity (push w l) (terms c) := by
  obtain ⟨v,b⟩ := l
  let ts := terms c
  suffices ∀ p : List Term, parity w (if b then p++p.map (insertName v) else p.map (insertName v)) =
      parity (push w (v,b)) p by exact this ts
  intro p
  induction p with
  | nil => cases b <;> rfl
  | cons t ts ih =>
    cases b <;> simp [parity,parity_append,push] at ih ⊢ <;>
      simp_all [Bool.xor_left_comm]

private theorem force_sum (w : Term → Bool) (v a b : Nat) (target : Bool) :
    parity (fun c => parity w (terms c)) (Direction.force v a b target) =
      push w (v,target) [] := by
  let g := push w (v,target)
  simp only [Direction.force,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,parity,Bool.xor_false]
  simp only [lifted]
  simp only [terms,parity,Bool.xor_false]
  change (push (push g (a,false)) (b,false) [] ^^
    (push (push g (a,false)) (b,true) [] ^^
    (push (push g (a,true)) (b,false) [] ^^ push (push g (a,true)) (b,true) []))) = g []
  simp only [push,Bool.false_and,Bool.true_and,Bool.false_xor]
  generalize g [] = e
  generalize g (insertName a []) = p
  generalize g (insertName b []) = q
  generalize g (insertName a (insertName b [])) = r
  cases e <;> cases p <;> cases q <;> cases r <;> decide

theorem forced_bit (f : Formula) (v a b : Nat) (target : Bool)
    (present : ∀ c ∈ Direction.force v a b target, c ∈ f) (x : Bits (variables f).length)
    (relaxed : Models (variables f).length x (prepare f).linear) :
    named (variables f) x v = target := by
  let vs := variables f
  let cols := highTerms f
  let rs := f.map fun c => (c,coefficients vs cols c)
  obtain ⟨z,zero⟩ := (relaxation_projection x cols.length rs).mpr relaxed
  let w := fun t => value z x (single vs cols t)
  have each (c : Clause) (hc : c ∈ Direction.force v a b target) : parity w (terms c) = false := by
    rw [← folded_read]
    exact zero (c,coefficients vs cols c) (List.mem_map.mpr ⟨c,present c hc,rfl⟩)
  have allZero (cs : Formula) (h : ∀ c ∈ cs, parity w (terms c) = false) :
      parity (fun c => parity w (terms c)) cs = false := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp [parity,h c List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
  have result := allZero _ each
  rw [force_sum] at result
  simp [push,w,single,insertName,value,dot_zero,named] at result ⊢
  cases target <;> simpa [vs] using result


/-- A private high-degree column can correct its row without moving any later row. -/
def privateColumns (d : Nat) : List Tagged → Bool
  | [] => true
  | r::rs =>
    (List.range d).any (fun i => r.2.high.testBit i && rs.all (fun s => !s.2.high.testBit i))
      && privateColumns d rs

private def spike (d i : Nat) : Bits d := bitsOf d (fun j => i == j)

private theorem spike_read (d i m : Nat) :
    dot d (spike d i) m = (decide (i<d) && m.testBit i) := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    change (((i == d) && m.testBit d) ^^ dot d (spike d i) m) = _
    rw [ih]
    by_cases eq : i=d
    · subst i; simp
    · have unequal : (i == d) = false := by simpa using eq
      by_cases lt : i<d
      · simp [unequal,lt,show i<d+1 by omega]
      · simp [unequal,lt,show ¬i<d+1 by omega]

private theorem move {d n : Nat} (x : Bits n) (z : Bits d) (i : Nat) (hi : i<d) (c : Coeff) :
    value (addBits d z (spike d i)) x c = (c.high.testBit i ^^ value z x c) := by
  simp only [value,addBits_dot,spike_read,hi,decide_true,Bool.true_and]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem private_projection {n : Nat} (x : Bits n) (d : Nat) (rs : List Tagged)
    (marked : privateColumns d rs = true) : Models n x (splitRows d rs).linear := by
  apply (relaxation_projection x d rs).mp
  induction rs with
  | nil => exact ⟨bitsOf d (fun _ => false),by simp⟩
  | cons r rs ih =>
    obtain ⟨has,tail⟩ := Bool.and_eq_true_iff.mp marked
    obtain ⟨i,hi,bits⟩ := List.any_eq_true.mp has
    have small := List.mem_range.mp hi
    obtain ⟨own,others⟩ := Bool.and_eq_true_iff.mp bits
    obtain ⟨z,ok⟩ := ih tail
    cases miss : value z x r.2 with
    | false =>
      exact ⟨z,fun t ht => by rcases List.mem_cons.mp ht with rfl|h; exact miss; exact ok t h⟩
    | true =>
      refine ⟨addBits d z (spike d i),fun t ht => ?_⟩
      rw [move x z i small]
      rcases List.mem_cons.mp ht with rfl|h
      · simp [own,miss]
      · have no : t.2.high.testBit i = false := by simpa using List.all_eq_true.mp others t h
        simp [no,ok t h]

end GAlgebra.SatReadback.Polynomial
