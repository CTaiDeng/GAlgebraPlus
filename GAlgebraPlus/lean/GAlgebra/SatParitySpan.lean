import GAlgebra.SatParitySource

namespace GAlgebra.SatReadback.ParityFrame

open AffineJoin Syndrome

private def characterTerms (q : Nat) : List Row → Nat → Bool → List Int
  | [], k, b => [if b then -coefficient q k else coefficient q k]
  | r::rs, k, b => characterTerms q rs k b ++ characterTerms q rs (k ^^^ r.1) (b ^^ r.2)

private theorem terms_sum (q : Nat) (rs : List Row) (k : Nat) (b : Bool) :
    (characterTerms q rs k b).sum = numerator q rs k b := by
  induction rs generalizing k b with
  | nil =>
    cases b with
    | false => change [coefficient q k].sum = 1 * coefficient q k; simp
    | true => change [-coefficient q k].sum = (-1) * coefficient q k; simp
  | cons r rs ih => simp only [characterTerms,numerator,List.sum_append,ih]

private theorem terms_len (q : Nat) (rs : List Row) (k : Nat) (b : Bool) :
    (characterTerms q rs k b).length = 2^rs.length := by
  induction rs generalizing k b with
  | nil => rfl
  | cons r rs ih => simp only [characterTerms,List.length_append,ih,List.length_cons,Nat.pow_succ]; omega

/-- The nontrivial row selections only, with their actual target signs. -/
def secondary (q : Nat) : List Row → List Int
  | [] => []
  | r::rs => secondary q rs ++ characterTerms q rs r.1 r.2

theorem secondary_count (q : Nat) (rs : List Row) : (secondary q rs).length+1 = 2^rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [secondary,List.length_append,terms_len,List.length_cons,Nat.pow_succ]; omega

private theorem trivial_coefficient (q : Nat) : coefficient q 0 = (3:Int)^q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [coefficient,ih,Int.pow_succ,Int.mul_comm]

theorem leading_term (q : Nat) (rs : List Row) :
    numerator q rs 0 false = 3^q + (secondary q rs).sum := by
  induction rs with
  | nil =>
    change (1:Int) * coefficient q 0 = _
    simp [secondary,trivial_coefficient]
  | cons r rs ih =>
    simp only [secondary,numerator,Nat.zero_xor,Bool.false_xor,List.sum_append,terms_sum,ih,Int.add_assoc]

private theorem sum_floor (xs : List Int) (bound : Int) (h : ∀ a ∈ xs, -bound ≤ a) :
    -(xs.length:Int) * bound ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have one := h a (by simp)
    have rest := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons,List.sum_cons,Int.natCast_succ,Int.neg_add,Int.add_mul]
    omega

/-- A strict bound on the signed tail certifies support without computing
the number of realizations or enumerating its Fourier terms. -/
theorem strict_support (q : Nat) (rs : List Row) (bound : Int)
    (small : ∀ a ∈ secondary q rs, -bound ≤ a)
    (gap : ((secondary q rs).length:Int)*bound < 3^q) : 0 < walk q rs := by
  have floor := sum_floor _ bound small
  have hit : 0 < numerator q rs 0 false := by
    rw [leading_term]
    rw [Int.neg_mul] at floor
    omega
  rw [walk_spectrum] at hit
  exact Int.lt_of_not_ge fun bad => Int.not_lt_of_ge
    (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (Int.pow_pos (by decide))) bad) hit

private def addVector (basis : Array Nat) (a : Nat) : Array Nat × Nat := Id.run do
  let mut v := a
  for j in [:basis.size] do
    let i := basis.size-1-j
    if v.testBit i then
      let p := basis[i]!
      if p == 0 then return (basis.set! i v,1)
      v := v ^^^ p
  return (basis,0)

private def takeBatch (k : Nat) (pairs : List (Nat × Nat)) : Option (List (Nat × Nat)) := Id.run do
  let mut basis := Array.replicate k 0
  let mut rank := 0
  let mut unused := []
  for (a,b) in pairs do
    if rank == k then
      unused := (a,b)::unused
    else
      let (first,da) := addVector basis a
      let (second,db) := addVector first b
      basis := second
      rank := rank+da+db
      if da+db == 0 then unused := (a,b)::unused
  return if rank == k then some unused.reverse else none

/-- Each successful batch spends at most k whole slots. Unused slots are
available to the next certificate, regardless of the original ordering. -/
def spanningSupport (k : Nat) (pairs : List (Nat × Nat)) : Bool :=
  if k == 0 then true else go k 1 pairs
where
  go : Nat → Nat → List (Nat × Nat) → Bool
    | 0, _, _ => false
    | fuel+1, power, pending =>
      match takeBatch k pending with
      | none => false
      | some rest => power*3 > 2^k-1 || go fuel (power*3) rest

end GAlgebra.SatReadback.ParityFrame
