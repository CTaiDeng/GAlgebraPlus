import GAlgebra.SatAffineTransversal

namespace GAlgebra.SatReadback.AffineCascade

open AffineJoin

/-- At width n the new bit equals one of these linear forms on the old bits.
An affine constant can be included as an initial bit fixed to one. -/
def reaches {n : Nat} (x : Bits n) : List (List Nat) → List Nat → Prop
  | [],tests => ∃ t∈tests, dot n x t=true
  | choices::rest,tests => ∃ p∈choices, reaches (n:=n+1) (dot n x p,x) rest tests

def pull (n rhs test : Nat) := if test.testBit n then test ^^^ rhs else test

theorem pull_read (n : Nat) (x : Bits n) (rhs test : Nat) :
    dot (n+1) (dot n x rhs,x) test = dot n x (pull n rhs test) := by
  cases bit : test.testBit n <;> simp [dot,pull,bit,dot_xor,Bool.xor_comm]

def compress (n : Nat) : List (List Nat) → List Nat → List Nat
  | [],tests => independent n tests
  | choices::rest,tests =>
    let following := compress (n+1) rest tests
    independent n (choices.flatMap (fun rhs => following.map (pull n rhs)))

theorem any_basis (n : Nat) (x : Bits n) (tests : List Nat) :
    (∃ t∈independent n tests, dot n x t=true) ↔ ∃ t∈tests, dot n x t=true := by
  have neg (ts : List Nat) : (¬ ∃ t∈ts, dot n x t=true) ↔ Vanishes n x ts := by
    simp [Vanishes]
  have same := (neg _).trans ((independent_vanishes n x tests).trans (neg _).symm)
  exact ⟨fun h => Classical.byContradiction (fun no => same.mpr no h),
    fun h => Classical.byContradiction (fun no => same.mp no h)⟩

theorem compress_readback (n : Nat) (x : Bits n) (steps : List (List Nat)) (tests : List Nat) :
    (∃ t∈compress n steps tests, dot n x t=true) ↔ reaches x steps tests := by
  induction steps generalizing n with
  | nil => exact any_basis n x tests
  | cons choices rest ih =>
    rw [compress,any_basis]
    constructor
    · rintro ⟨_,ht,good⟩
      obtain ⟨rhs,hr,hm⟩ := List.mem_flatMap.mp ht
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp hm
      exact ⟨rhs,hr,(ih (n+1) (dot n x rhs,x)).mp ⟨t,h,(pull_read ..).trans good⟩⟩
    · rintro ⟨rhs,hr,h⟩
      obtain ⟨t,ht,good⟩ := (ih (n+1) (dot n x rhs,x)).mpr h
      exact ⟨_,List.mem_flatMap.mpr ⟨rhs,hr,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,(pull_read ..).symm.trans good⟩

def decide (n : Nat) (base : List Row) (steps : List (List Nat)) (tests : List Nat) :=
  (compress n steps tests).any (fun k => feasible n ((k,true)::base))

theorem decide_readback (n : Nat) (base : List Row) (steps : List (List Nat)) (tests : List Nat) :
    decide n base steps tests=true ↔ ∃ x : Bits n, Models n x base ∧ reaches x steps tests := by
  rw [decide,List.any_eq_true]
  constructor
  · rintro ⟨k,h,yes⟩
    obtain ⟨x,m⟩ := (feasible_iff ..).mp yes
    exact ⟨x,fun r hr => m _ (List.mem_cons_of_mem _ hr),
      (compress_readback ..).mp ⟨k,h,m _ List.mem_cons_self⟩⟩
  · rintro ⟨x,m,h⟩
    obtain ⟨k,hk,yes⟩ := (compress_readback ..).mpr h
    exact ⟨k,hk,(feasible_iff ..).mpr ⟨x,List.forall_mem_cons.mpr ⟨yes,m⟩⟩⟩

end GAlgebra.SatReadback.AffineCascade
