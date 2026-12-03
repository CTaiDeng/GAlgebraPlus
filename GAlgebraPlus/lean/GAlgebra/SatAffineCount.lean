import GAlgebra.SatPolynomial

namespace GAlgebra.SatReadback.AffineCount

open AffineJoin Polynomial Eikonal

/-- The reference sum only specifies the answer. The executable uses Gaussian counts. -/
def total : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

theorem total_add (n : Nat) (f g : Bits n → Int) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem total_sub (n : Nat) (f g : Bits n → Int) :
    total n (fun x => f x - g x) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

def weight (b : Bool) : Int := if b then 1 else 0

private theorem mass_nonneg (n : Nat) (g : Bits n → Bool) :
    0 ≤ total n (fun x => weight (g x)) := by
  induction n with
  | zero => cases h : g () <;> simp [total,weight,h]
  | succ n ih =>
    have l := ih (fun x => g (false,x))
    have r := ih (fun x => g (true,x))
    simp only [total]; omega

private theorem mass_positive (n : Nat) (g : Bits n → Bool) :
    0 < total n (fun x => weight (g x)) ↔ ∃ x, g x = true := by
  induction n with
  | zero =>
    change (0 < weight (g ())) ↔ ∃ x : Unit, g x = true
    rw [show (∃ x : Unit, g x = true) ↔ g () = true from
      ⟨fun ⟨u,h⟩ => by cases u; exact h, fun h => ⟨(),h⟩⟩]
    cases g () <;> decide
  | succ n ih =>
    let l := fun x => g (false,x)
    let r := fun x => g (true,x)
    have a := mass_nonneg n l
    have b := mass_nonneg n r
    change 0 < total n (fun x => weight (l x)) + total n (fun x => weight (r x)) ↔ _
    rw [show 0 < total n (fun x => weight (l x)) + total n (fun x => weight (r x)) ↔
      (0 < total n (fun x => weight (l x)) ∨ 0 < total n (fun x => weight (r x))) by omega,
      ih l,ih r]
    constructor
    · rintro (⟨x,h⟩ | ⟨x,h⟩)
      · exact ⟨(false,x),h⟩
      · exact ⟨(true,x),h⟩
    · rintro ⟨⟨b,x⟩,h⟩
      cases b
      · exact Or.inl ⟨x,h⟩
      · exact Or.inr ⟨x,h⟩

def linearOK (n : Nat) (x : Bits n) (rs : List Row) : Bool :=
  rs.all fun r => dot n x r.1 == r.2

theorem linear_read (n : Nat) (x : Bits n) (rs : List Row) :
    linearOK n x rs = true ↔ Models n x rs := by
  simp [linearOK,Models,Holds,List.all_eq_true]

/-- A free coordinate doubles the mass. A pivot has one possible value. -/
def gauss : Nat → List Row → Int
  | 0, rs => weight (rs.all fun r => !r.2)
  | n+1, rs =>
    match rs.find? (fun r => r.1.testBit n) with
    | none => 2*gauss n rs
    | some p => gauss n (rs.map (clear n p))

theorem gauss_exact (n : Nat) (rs : List Row) :
    gauss n rs = total n (fun x => weight (linearOK n x rs)) := by
  induction n generalizing rs with
  | zero =>
    simp [gauss,linearOK,total,dot]
  | succ n ih =>
    cases found : rs.find? (fun r => r.1.testBit n) with
    | none =>
      have absent := List.find?_eq_none.mp found
      have eq (b : Bool) (x : Bits n) : linearOK (n+1) (b,x) rs = linearOK n x rs := by
        apply Bool.eq_iff_iff.mpr
        change linearOK (n+1) (b,x) rs = true ↔ linearOK n x rs = true
        rw [linear_read (n+1) (b,x) rs,linear_read n x rs]
        constructor <;> intro h r hr <;>
          simpa [Holds,dot,Bool.eq_false_iff.mpr (absent r hr)] using h r hr
      rw [gauss]
      simp only [found,total,eq,ih]
      omega
    | some p =>
      have member := List.mem_of_find?_eq_some found
      have pivot := List.find?_some (p := fun r : Row => r.1.testBit n) found
      let rest := rs.map (clear n p)
      have eq (b : Bool) (x : Bits n) :
          linearOK (n+1) (b,x) rs = ((b == (p.2 ^^ dot n x p.1)) && linearOK n x rest) := by
        apply Bool.eq_iff_iff.mpr
        change (linearOK (n+1) (b,x) rs = true) ↔ (_ && _) = true
        rw [linear_read (n+1) (b,x) rs,Bool.and_eq_true_iff,beq_iff_eq,linear_read n x rest]
        have hb : Holds (n+1) (b,x) p ↔ b = (p.2 ^^ dot n x p.1) := by
          simp only [Holds,dot,pivot,Bool.and_true]
          cases b <;> cases p.2 <;> cases dot n x p.1 <;> decide
        constructor
        · intro h
          have ok := h p member
          refine ⟨hb.mp ok,?_⟩
          intro t ht
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
          exact (clear_iff n x b p r pivot ok).mpr (h r hr)
        · rintro ⟨bit,h⟩ r hr
          exact (clear_iff n x b p r pivot (hb.mpr bit)).mp
            (h (clear n p r) (List.mem_map.mpr ⟨r,hr,rfl⟩))
      rw [gauss]
      simp only [found,total]
      rw [ih,← total_add]
      apply congrArg (total n)
      funext x
      rw [eq,eq]
      change weight (linearOK n x rest) = _
      cases linearOK n x rest <;> cases p.2 ^^ dot n x p.1 <;> decide

def failure (vs : List Nat) (c : Clause) : List Row :=
  c.map (fun (v,b) => (2^vs.idxOf v,!b))

def pins (vs : List Nat) (p : List Literal) : List Row :=
  p.map (fun (v,b) => (2^vs.idxOf v,b))

theorem failure_read (vs : List Nat) (x : Bits vs.length) (c : Clause) :
    linearOK vs.length x (failure vs c) = !evalClause (named vs x) c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨v,b⟩ := l
    change ((_ == !b) && linearOK vs.length x (failure vs c)) = !(_ || evalClause (named vs x) c)
    rw [ih]
    change ((named vs x v == !b) && !evalClause (named vs x) c) =
      !((named vs x v == b) || evalClause (named vs x) c)
    cases named vs x v <;> cases b <;> cases evalClause (named vs x) c <;> decide

def trim (vs : List Nat) (base : List Row) (cs : Formula) : Formula :=
  cs.filter fun c => feasible vs.length (failure vs c ++ base)

theorem trim_readback (vs : List Nat) (x : Bits vs.length) (base : List Row)
    (valid : Models vs.length x base) (cs : Formula) :
    (trim vs base cs).all (evalClause (named vs x)) = cs.all (evalClause (named vs x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [trim,List.all_eq_true,List.mem_filter]
  constructor
  · intro h c hc
    cases b : evalClause (named vs x) c with
    | true => rfl
    | false =>
      have fails : Models vs.length x (failure vs c) := (linear_read ..).mp (by simp [failure_read,b])
      have allowed := (feasible_iff vs.length (failure vs c ++ base)).mpr ⟨x,by
        intro r hr; rcases List.mem_append.mp hr with a|a
        · exact fails r a
        · exact valid r a⟩
      simpa [b] using h c ⟨hc,allowed⟩
  · intro h c hc
    exact h c hc.1

/-- Signed deletion of each remaining original clause's affine falsifying set. -/
def subtractFaces (vs : List Nat) : Formula → List Row → Int
  | [], base => gauss vs.length base
  | c::cs, base =>
    subtractFaces vs cs base - subtractFaces vs cs (failure vs c ++ base)

theorem subtraction_exact (vs : List Nat) (cs : Formula) (base : List Row) :
    subtractFaces vs cs base = total vs.length
      (fun x => weight (cs.all (evalClause (named vs x)) && linearOK vs.length x base)) := by
  induction cs generalizing base with
  | nil => simpa [subtractFaces] using gauss_exact vs.length base
  | cons c cs ih =>
    simp only [subtractFaces,ih,← total_sub]
    apply congrArg (total vs.length)
    funext x
    have both : linearOK vs.length x (failure vs c ++ base) =
        (!evalClause (named vs x) c && linearOK vs.length x base) := by
      rw [← failure_read]; exact List.all_append
    rw [both]
    simp only [List.all_cons]
    cases evalClause (named vs x) c <;> cases cs.all (evalClause (named vs x)) <;>
      cases linearOK vs.length x base <;> decide

structure Core where
  names : List Nat
  clauses : Formula
  linear : List Row

def compile (f : Formula) : Core :=
  let vs := variables f
  let g := Polynomial.prepare f
  ⟨vs,trim vs g.linear g.chosen,g.linear⟩

def count (g : Core) (p : List Literal) : Int :=
  subtractFaces g.names g.clauses (pins g.names p ++ g.linear)

theorem count_exact (f : Formula) (p : List Literal) :
    count (compile f) p = total (variables f).length (fun x =>
      let y := named (variables f) x
      weight (p.all (fun l => y l.1 == l.2) && f.all (evalClause y))) := by
  let vs := variables f
  let g := Polynomial.prepare f
  change subtractFaces vs (trim vs g.linear g.chosen) (pins vs p ++ g.linear) = _
  rw [subtraction_exact]
  apply congrArg (total vs.length)
  funext x
  let y := named vs x
  have left : linearOK vs.length x (pins vs p) = p.all (fun l => y l.1 == l.2) := by
    simp [pins,linearOK,y,named,Function.comp_def]
  have combine : linearOK vs.length x (pins vs p ++ g.linear) =
      (linearOK vs.length x (pins vs p) && linearOK vs.length x g.linear) := List.all_append
  have orig : f.all (evalClause y) = (g.chosen.all (evalClause y) && linearOK vs.length x g.linear) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,linear_read]
    exact Polynomial.prepare_readback f x
  rw [combine,left]
  change weight ((trim vs g.linear g.chosen).all (evalClause y) && _) =
    weight (p.all (fun l => y l.1 == l.2) && f.all (evalClause y))
  rw [orig]
  cases base : linearOK vs.length x g.linear with
  | false => simp
  | true =>
    rw [trim_readback vs x g.linear ((linear_read ..).mp base)]
    simp [y,Bool.and_comm]

theorem count_positive (f : Formula) (p : List Literal)
    (scope : ∀ l ∈ p, l.1 ∈ variables f) :
    0 < count (compile f) p ↔ ∃ y, ModelCode.Model f y ∧ Signature.Fits y p := by
  rw [count_exact,mass_positive]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hp,hf⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,hf,fun l hl => beq_iff_eq.mp (List.all_eq_true.mp hp l hl)⟩
  · rintro ⟨y,hy,matched⟩
    let vs := variables f
    let x := encode vs y
    refine ⟨x,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro l hl
      exact beq_iff_eq.mpr ((original_bit vs y l.1 (scope l hl)).trans (matched l hl))
    · exact ModelCode.model_transfer f y _ hy (fun v hv => (original_bit vs y v hv).symm)

def choose (f : Formula) (v : Nat) : Bool := decide (0 < count (compile f) [(v,true)])

theorem choose_feasible (f : Formula) (v : Nat) (hv : v ∈ variables f) (sat : ∃ y, ModelCode.Model f y) :
    Direction.Feasible f v (choose f v) := by
  have hit := count_positive f [(v,true)] (by intro l hl; obtain rfl := List.mem_singleton.mp hl; exact hv)
  by_cases positive : 0 < count (compile f) [(v,true)]
  · obtain ⟨y,hm,hp⟩ := hit.mp positive
    exact ⟨y,hm,by simpa [choose,positive] using hp (v,true) List.mem_cons_self⟩
  · obtain ⟨y,hm⟩ := sat
    refine ⟨y,hm,?_⟩
    have zero : y v = false := by
      cases b : y v with
      | false => rfl
      | true =>
        exact False.elim (positive (hit.mpr ⟨y,hm,by simp [Signature.Fits,b]⟩))
    simp [choose,positive,zero]

theorem model_readback (f : Formula) (legal : Direction.Width3 f) :
    (Direction.recover choose f).isSome = true ↔ ∃ y, ModelCode.Model f y :=
  Direction.recover_complete choose (fun g _ v hv h => choose_feasible g v hv h) f legal

end GAlgebra.SatReadback.AffineCount
