import GAlgebra.SatSyndrome

namespace GAlgebra.SatReadback.Syndrome

open AffineJoin AffineCount

/-- Specification only. Three choices at each pair, including multiplicity. -/
def mass : (q : Nat) → (Bits (2*q) → Int) → Int
  | 0, f => f ()
  | q+1, f => mass q (fun x => f (false,true,x)) + mass q (fun x => f (true,false,x)) +
      mass q (fun x => f (true,true,x))

private theorem mass_add (q : Nat) (f g : Bits (2*q) → Int) :
    mass q (fun x => f x+g x) = mass q f + mass q g := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [mass,ih]; omega

private theorem mass_scale (q : Nat) (c : Int) (f : Bits (2*q) → Int) :
    mass q (fun x => c*f x) = c*mass q f := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [mass,ih,Int.mul_add]

private theorem positive (q : Nat) (g : Bits (2*q) → Bool) :
    0 ≤ mass q (fun x => weight (g x)) ∧
    (0 < mass q (fun x => weight (g x)) ↔ ∃ x, live q x = true ∧ g x = true) := by
  induction q with
  | zero =>
    have uniq (x : Bits (2*0)) : x=() := by cases x; rfl
    simp only [mass, live, true_and]
    rw [show (∃ x, g x = true) ↔ g () = true from
      ⟨fun ⟨x,h⟩ => by rwa [uniq x] at h, fun h => ⟨(),h⟩⟩]
    cases g () <;> decide
  | succ q ih =>
    have A := ih (fun x => g (false,true,x))
    have B := ih (fun x => g (true,false,x))
    have C := ih (fun x => g (true,true,x))
    simp only [mass]
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      have choice : (0 < mass q (fun x => weight (g (false,true,x)))) ∨
                    (0 < mass q (fun x => weight (g (true,false,x)))) ∨
                    (0 < mass q (fun x => weight (g (true,true,x)))) := by omega
      rcases choice with h | h | h
      · obtain ⟨x,hx,hit⟩ := A.2.mp h; exact ⟨(false,true,x),hx,hit⟩
      · obtain ⟨x,hx,hit⟩ := B.2.mp h; exact ⟨(true,false,x),hx,hit⟩
      · obtain ⟨x,hx,hit⟩ := C.2.mp h; exact ⟨(true,true,x),hx,hit⟩
    · rintro ⟨⟨u,v,x⟩,hx,hit⟩
      cases u <;> cases v
      · contradiction
      · have := A.2.mpr ⟨x,hx,hit⟩; omega
      · have := B.2.mpr ⟨x,hx,hit⟩; omega
      · have := C.2.mpr ⟨x,hx,hit⟩; omega

private def sign (b : Bool) : Int := if b then -1 else 1

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private def character {n : Nat} (x : Bits n) (k : Nat) (b : Bool) : Int :=
  sign (dot n x k ^^ b)

/-- Fourier weight of the unrestricted product of punctured two-bit blocks. -/
def coefficient : Nat → Nat → Int
  | 0, _ => 1
  | q+1, k =>
    (if k.testBit (2*q) || k.testBit (2*q+1) then -1 else 3) * coefficient q k

private theorem char_pair (q : Nat) (x : Bits (2*q)) (u v : Bool) (k : Nat) (b : Bool) :
    character (n:=2*(q+1)) (u,v,x) k b =
      sign ((u && k.testBit (2*q+1)) ^^ (v && k.testBit (2*q))) * character x k b := by
  change character (n:=2*q+2) (u,v,x) k b = _
  simp only [character,dot,sign_xor,Int.mul_assoc]

theorem coefficient_read (q k : Nat) (b : Bool) :
    mass q (fun x => character x k b) = sign b * coefficient q k := by
  induction q with
  | zero => simp [mass,character,dot,coefficient]
  | succ q ih =>
    simp only [mass,char_pair,mass_scale,ih,coefficient]
    cases k.testBit (2*q) <;> cases k.testBit (2*q+1) <;> cases b <;> simp [sign] <;> omega

/-- Sum over parity checks in depth-first order. No enumeration of model words. -/
def numerator (q : Nat) : List Row → Nat → Bool → Int
  | [], k, b => sign b * coefficient q k
  | r::rs, k, b => numerator q rs k b + numerator q rs (k ^^^ r.1) (b ^^ r.2)

private def sample {n : Nat} (rs : List Row) (k : Nat) (b : Bool) (x : Bits n) : Int :=
  if linearOK n x rs then character x k b else 0

private theorem split_sample {n : Nat} (x : Bits n) (r : Row) (rs : List Row) (k : Nat) (b : Bool) :
    sample rs k b x + sample rs (k ^^^ r.1) (b ^^ r.2) x = 2 * sample (r::rs) k b x := by
  simp only [sample,character,linearOK,List.all_cons,dot_xor]
  have scalar (ok a v s t : Bool) :
      ((if ok then sign (a ^^ s) else 0) + (if ok then sign ((a ^^ v) ^^ (s ^^ t)) else 0)) =
      2 * (if (v == t && ok) then sign (a ^^ s) else 0) := by
    cases ok <;> cases a <;> cases v <;> cases s <;> cases t <;> decide
  exact scalar _ _ _ _ _

theorem numerator_exact (q : Nat) (rs : List Row) (k : Nat) (b : Bool) :
    numerator q rs k b = (2:Int)^rs.length * mass q (sample rs k b) := by
  induction rs generalizing k b with
  | nil =>
    have blank : sample (n:=2*q) [] k b = fun x => character x k b := by funext x; simp [sample,linearOK]
    simpa [numerator,blank] using (coefficient_read q k b).symm
  | cons r rs ih =>
    rw [numerator,ih,ih,← Int.mul_add,← mass_add]
    have step : (fun x : Bits (2*q) => sample rs k b x + sample rs (k ^^^ r.1) (b ^^ r.2) x) =
        (fun x => 2 * sample (r::rs) k b x) := funext fun x => split_sample x r rs k b
    rw [step,mass_scale,List.length_cons,Int.pow_succ,Int.mul_assoc]

theorem positive_readback (q : Nat) (rs : List Row) :
    0 < numerator q rs 0 false ↔ ∃ y : Bits (2*q), live q y=true ∧ Models (2*q) y rs := by
  have unit : sample (n:=2*q) rs 0 false = (fun x => weight (linearOK (2*q) x rs)) := by
    funext x; simp [sample,character,sign,weight,Polynomial.dot_zero]
  have pos : (0:Int)<2^rs.length := Int.pow_pos (by decide)
  have cancel (v : Int) : 0 < 2^rs.length*v ↔ 0<v :=
    ⟨fun h => Int.lt_of_not_ge fun nonpos => Int.not_lt_of_ge
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pos) nonpos) h, Int.mul_pos pos⟩
  rw [numerator_exact,unit,cancel,(positive q _).2]
  exact exists_congr fun x => and_congr_right fun _ => linear_read (2*q) x rs

/-- Fix the next nonzero pair and pass the outstanding parities to the smaller equation. -/
def shiftPair (q : Nat) (u v : Bool) (rs : List Row) : List Row :=
  rs.map fun r => (r.1,r.2 ^^ ((u && r.1.testBit (2*q+1)) ^^ (v && r.1.testBit (2*q))))

def walk : Nat → List Row → Int
  | 0, rs => weight (rs.all fun r => !r.2)
  | q+1, rs => walk q (shiftPair q false true rs) + walk q (shiftPair q true false rs) +
    walk q (shiftPair q true true rs)

theorem walk_unique (g : Nat → List Row → Int)
    (initial : ∀ rs, g 0 rs = weight (rs.all fun r => !r.2))
    (step : ∀ q rs, g (q+1) rs = g q (shiftPair q false true rs) + g q (shiftPair q true false rs)
      + g q (shiftPair q true true rs)) : g=walk := by
  funext q rs
  induction q generalizing rs with
  | zero => exact initial rs
  | succ q ih => rw [step,walk,ih,ih,ih]

private theorem shift_checks (q : Nat) (u v : Bool) (rs : List Row) (x : Bits (2*q)) :
    linearOK (2*q+2) (u,v,x) rs = linearOK (2*q) x (shiftPair q u v rs) := by
  simp only [linearOK,shiftPair,List.all_map]
  apply List.all_congr rfl
  intro r
  change ((_ ^^ (_ ^^ dot (2*q) x r.1)) == r.2) = (dot (2*q) x r.1 == (r.2 ^^ (_ ^^ _)))
  have scalar (a b d e : Bool) : ((a ^^ (b ^^ d)) == e) = (d == (e ^^ (a ^^ b))) := by
    cases a <;> cases b <;> cases d <;> cases e <;> decide
  exact scalar _ _ _ _

private theorem walk_mass (q : Nat) (rs : List Row) :
    mass q (fun x => weight (linearOK (2*q) x rs)) = walk q rs := by
  induction q generalizing rs with
  | zero => simp [mass,linearOK,dot,walk]
  | succ q ih =>
    change mass q (fun x => weight (linearOK (2*q+2) (false,true,x) rs)) +
      mass q (fun x => weight (linearOK (2*q+2) (true,false,x) rs)) +
      mass q (fun x => weight (linearOK (2*q+2) (true,true,x) rs)) = _
    simp only [shift_checks,ih,walk]

theorem walk_spectrum (q : Nat) (rs : List Row) :
    numerator q rs 0 false = (2:Int)^rs.length * walk q rs := by
  rw [numerator_exact,← walk_mass]
  apply congrArg ((2:Int)^rs.length * ·)
  apply congrArg (mass q)
  funext x
  simp [sample,character,sign,weight,Polynomial.dot_zero]

/-- A single terminal positivity test for the input formula. -/
def solve (f : Formula) : Bool :=
  let rs := sourceRows f
  let ps := forms rs
  decide (0 < numerator ps.length (checks ((names rs).length+rs.length) ps) 0 false)

theorem solve_readback (f : Formula) (legal : Direction.Width3 f) :
    solve f = true ↔ ∃ y, ModelCode.Model f y := by
  let rs := sourceRows f
  let n := (names rs).length+rs.length
  let ps := forms rs
  change decide (0 < numerator ps.length (checks n ps) 0 false) = true ↔ _
  have bridge : (∃ x : Bits n, ps.all (liveForm x) = true) ↔ ∃ y, ModelCode.Model f y := source_readback f legal
  rw [decide_eq_true_eq,positive_readback,← bridge]
  constructor
  · rintro ⟨y,liveY,hy⟩
    obtain ⟨x,rfl⟩ := (checks_readback n ps y).mp hy
    exact ⟨x,(image_live x ps).symm.trans liveY⟩
  · rintro ⟨x,h⟩
    exact ⟨image x ps,(image_live x ps).trans h,(checks_readback ..).mpr ⟨x,rfl⟩⟩

end GAlgebra.SatReadback.Syndrome
