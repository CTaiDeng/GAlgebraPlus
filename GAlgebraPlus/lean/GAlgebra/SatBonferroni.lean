import GAlgebra.SatAffineCount

namespace GAlgebra.SatReadback.Bonferroni

open AffineJoin Polynomial AffineCount Eikonal

/-- Only subsets of at most `degree` failing clauses are included. -/
def partialFaces (vs : List Nat) : Formula → Nat → List Row → Int
  | [], _, base => gauss vs.length base
  | _::_, 0, base => gauss vs.length base
  | c::cs, d+1, base =>
    partialFaces vs cs (d+1) base - partialFaces vs cs d (failure vs c ++ base)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, d+1 => binom n (d+1) + binom n d

def sign : Nat → Int
  | 0 => 1
  | d+1 => -sign d

/-- Value of the truncated sum at one assignment violating `bad` clauses. -/
def point : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, bad+1 => point (d+1) bad - point d bad
termination_by _ bad => bad

private theorem point_empty (d : Nat) : point d 0 = 1 := by cases d <;> simp [point]

theorem point_formula (d bad : Nat) : point d (bad+1) = sign d * binom bad d := by
  induction bad generalizing d with
  | zero => cases d <;> simp [point,binom,sign,point_empty]
  | succ bad ih =>
    cases d with
    | zero => simp [point,sign,binom]
    | succ d =>
      rw [point,ih,ih,binom]
      simp [sign,Int.mul_add,Int.sub_eq_add_neg,Int.neg_mul]

def misses (f : Formula) (x : Assignment) := (f.filter (fun c => !evalClause x c)).length

private theorem failOK (vs : List Nat) (x : Bits vs.length) (c : Clause) (base : List Row) :
    linearOK vs.length x (failure vs c ++ base) =
      (!evalClause (named vs x) c && linearOK vs.length x base) := by
  rw [← AffineCount.failure_read]
  exact List.all_append

theorem partial_exact (vs : List Nat) (f : Formula) (d : Nat) (base : List Row) :
    partialFaces vs f d base = total vs.length (fun x =>
      if linearOK vs.length x base then point d (misses f (named vs x)) else 0) := by
  induction f generalizing d base with
  | nil =>
    cases d <;> simp [partialFaces,gauss_exact,misses,point,weight]
  | cons c cs ih =>
    cases d with
    | zero => simp [partialFaces,gauss_exact,point,weight]
    | succ d =>
      rw [partialFaces,ih,ih,← total_sub]
      apply congrArg (total vs.length)
      funext x
      rw [failOK]
      cases hit : evalClause (named vs x) c <;> cases live : linearOK vs.length x base <;>
        simp [misses,hit,point]

private theorem at_least_one (n d : Nat) (within : d≤n) : 1 ≤ binom n d := by
  induction n generalizing d with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero within; decide
  | succ n ih =>
    cases d with
    | zero => simp [binom]
    | succ d => have := ih d (by omega); simp only [binom]; omega

private theorem covers_excess (n d : Nat) (pos : 0<d) : n+1 ≤ d+binom n d := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      by_cases enough : d≤n
      · have := at_least_one n d enough
        simp only [binom]
        omega
      · omega

private theorem even_sign (k : Nat) : sign (2*k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    simp [sign,ih]

theorem odd_point_bound (k bad : Nat) :
    (bad : Int) + point (2*k+1) bad ≤ (2*k+1 : Nat) := by
  cases bad with
  | zero => simp [point]; omega
  | succ n =>
    rw [point_formula,sign,even_sign]
    have := covers_excess n (2*k+1) (by omega)
    simp; omega

theorem even_point_bound (k bad : Nat) (pos : 0<k) :
    (bad : Int) ≤ (2*k : Nat) + point (2*k) bad := by
  cases bad with
  | zero => rw [show 2*k=2*(k-1)+1+1 by omega]; simp [point]; omega
  | succ n =>
    rw [point_formula,even_sign]
    have := covers_excess n (2*k) (by omega)
    simp; omega


private theorem odd_sum (k : Nat) (bad : List Nat) :
    (bad.sum : Int) + (bad.map (point (2*k+1))).sum ≤ ((2*k+1)*bad.length : Nat) := by
  induction bad with
  | nil => simp
  | cons n ns ih =>
    have bound := odd_point_bound k n
    simp only [List.length_cons,Nat.mul_succ,List.sum_cons,Int.natCast_add,List.map_cons] at *
    omega

private theorem even_sum (k : Nat) (pos : 0<k) (bad : List Nat) :
    (bad.sum : Int) ≤ (2*k*bad.length : Nat) + (bad.map (point (2*k))).sum := by
  induction bad with
  | nil => simp
  | cons n ns ih =>
    have bound := even_point_bound k n pos
    simp only [List.length_cons,Nat.mul_succ,List.sum_cons,Int.natCast_add,List.map_cons] at *
    omega

/-- Each surviving ternary falsifying face contains at least an eighth of the
nonempty affine space. Thus a positive odd lower bound limits the number of rows. -/
theorem odd_barrier (k rows : Nat) (bad : List Nat)
    (incidences : rows * bad.length ≤ 8 * bad.sum)
    (positive : 0 < (bad.map (point (2*k+1))).sum) : rows < 8*(2*k+1) := by
  have bound := odd_sum k bad
  have strict : bad.sum < (2*k+1)*bad.length := by omega
  by_cases small : rows < 8*(2*k+1)
  · exact small
  · have big := Nat.mul_le_mul_right bad.length (Nat.le_of_not_gt small)
    rw [Nat.mul_assoc] at big
    omega

theorem even_barrier (k rows : Nat) (pos : 0<k) (bad : List Nat) (nonempty : 0<bad.length)
    (incidences : rows * bad.length ≤ 8 * bad.sum)
    (vanishes : (bad.map (point (2*k))).sum = 0) : rows ≤ 8*(2*k) := by
  have bound := even_sum k pos bad
  have limit : bad.sum ≤ (2*k)*bad.length := by omega
  have h : rows*bad.length ≤ (8*(2*k))*bad.length := by rw [Nat.mul_assoc]; omega
  exact Nat.le_of_mul_le_mul_right h nonempty

end GAlgebra.SatReadback.Bonferroni
