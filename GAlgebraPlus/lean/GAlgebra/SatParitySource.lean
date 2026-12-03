import GAlgebra.SatParityMatching

namespace GAlgebra.SatReadback.ParityFrame

open AffineJoin Syndrome

def faces (q : Nat) (rs : List Row) : List (List Nat) :=
  ((columns q rs).reverse).map fun (a,b) => [a,b,a ^^^ b]

private theorem pack_map (f : Row → Bool) (g : Row → Row) (rs : List Row) :
    pack f (rs.map g) = pack (fun r => f (g r)) rs := by
  induction rs with | nil => rfl | cons a rs ih => simp [pack,ih]

theorem pack_at (f : Row → Bool) (rs : List Row) (i : Nat) :
    (pack f rs).testBit i = (rs[i]?.map f).getD false := by
  induction rs generalizing i with
  | nil => simp [pack]
  | cons r rs ih =>
    cases i with
    | zero => cases h : f r <;> simp [pack,h,Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ,pack]
      have div : ((f r).toNat + 2 * pack f rs) / 2 = pack f rs := by cases f r <;> simp <;> omega
      rw [div,ih]; rfl

private theorem pack_xor (f g : Row → Bool) (rs : List Row) :
    pack (fun r => f r ^^ g r) rs = pack f rs ^^^ pack g rs := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,pack_at]
  cases rs[i]? <;> rfl

private theorem pack_zero (rs : List Row) :
    pack Prod.snd rs = 0 ↔ rs.all (fun r => !r.2) = true := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih =>
    cases h : r.2 with
    | false =>
      simp only [pack,h,Bool.toNat_false,Nat.zero_add,List.all_cons,Bool.not_false,Bool.true_and]
      exact (show 2 * pack Prod.snd rs = 0 ↔ pack Prod.snd rs = 0 by omega).trans ih
    | true => simp [pack,h]

private theorem face_succ (q : Nat) (rs : List Row) :
    faces (q+1) rs = [pack (fun r => r.1.testBit (2*q)) rs,
      pack (fun r => r.1.testBit (2*q+1)) rs,
      pack (fun r => r.1.testBit (2*q)) rs ^^^ pack (fun r => r.1.testBit (2*q+1)) rs] :: faces q rs := by
  simp [faces,columns,List.range_succ]

private theorem face_shift (q i : Nat) (u v : Bool) (rs : List Row) :
    faces i (shiftPair q u v rs) = faces i rs := by
  simp [faces,columns,shiftPair,pack_map]

private theorem target_shift (q : Nat) (u v : Bool) (rs : List Row) :
    pack Prod.snd (shiftPair q u v rs) =
      pack Prod.snd rs ^^^
        ((if u then pack (fun r => r.1.testBit (2*q+1)) rs else 0) ^^^
         (if v then pack (fun r => r.1.testBit (2*q)) rs else 0)) := by
  cases u <;> cases v <;> simp [shiftPair,pack_map,pack_xor]

private theorem walk_nat (q : Nat) (rs : List Row) : 0 ≤ walk q rs := by
  induction q generalizing rs with
  | zero => cases h : rs.all (fun r => !r.2) <;> simp [walk,AffineCount.weight,h]
  | succ q ih =>
    exact Int.add_nonneg (Int.add_nonneg (ih _) (ih _)) (ih _)

/-- The one-bit readout of the original unique solution is exactly the vector
selection problem supplied to the matching reduction. -/
theorem walk_choices (q : Nat) (rs : List Row) :
    0 < walk q rs ↔ Takes id (faces q rs) (pack Prod.snd rs) := by
  induction q generalizing rs with
  | zero =>
    change 0 < AffineCount.weight _ ↔ pack Prod.snd rs=0
    rw [pack_zero]
    cases rs.all (fun r => !r.2) <;> decide
  | succ q ih =>
    let low := shiftPair q false true rs
    let high := shiftPair q true false rs
    let both := shiftPair q true true rs
    have pos : 0 < walk (q+1) rs ↔ 0 < walk q low ∨ 0 < walk q high ∨ 0 < walk q both := by
      have := walk_nat q low
      have := walk_nat q high
      have := walk_nat q both
      change 0 < walk q low + walk q high + walk q both ↔ _
      omega
    rw [pos,ih,ih,ih,face_succ]
    simp only [Takes,List.mem_cons,List.not_mem_nil,or_false,low,high,both,face_shift,target_shift,
      Bool.false_eq_true,ite_false,ite_true,Nat.zero_xor,Nat.xor_zero,id_eq]
    rw [Nat.xor_comm (pack (fun r => r.1.testBit (2*q+1)) rs)]
    constructor
    · rintro (h|h|h)
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr (Or.inl rfl),h⟩
      · exact ⟨_,Or.inr (Or.inr rfl),h⟩
    · rintro ⟨_,(rfl|rfl|rfl),h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

def rawChecks (f : Formula) : Nat × List Row :=
  let src := sourceRows f
  let ps := forms src
  (ps.length,checks ((names src).length+src.length) ps)

theorem raw_choices (f : Formula) (legal : Direction.Width3 f) :
    Takes id (faces (rawChecks f).1 (rawChecks f).2) (pack Prod.snd (rawChecks f).2) ↔
      ∃ x, ModelCode.Model f x := by
  rw [← Syndrome.solve_readback f legal,← walk_choices]
  change 0 < walk (rawChecks f).1 (rawChecks f).2 ↔
    decide (0 < numerator (rawChecks f).1 (rawChecks f).2 0 false) = true
  rw [decide_eq_true_eq,walk_spectrum]
  have pos : (0:Int) < 2^(rawChecks f).2.length := Int.pow_pos (by decide)
  constructor
  · exact Int.mul_pos pos
  · intro h
    exact Int.lt_of_not_ge fun bad => Int.not_lt_of_ge (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pos) bad) h

end GAlgebra.SatReadback.ParityFrame
