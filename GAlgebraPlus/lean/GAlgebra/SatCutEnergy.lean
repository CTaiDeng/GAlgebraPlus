import GAlgebra.SatParitySpin

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal

abbrev Bundle := List (Clause × Nat)
abbrev Term := List Nat × Int

def switch (g x : Assignment) : Assignment := fun v => x v ^^ g v

def switchClause (g : Assignment) (c : Clause) : Clause :=
  c.map fun (v,p) => (v,p ^^ g v)

theorem switch_read (g x : Assignment) (c : Clause) :
    evalClause x (switchClause g c) = evalClause (switch g x) c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    obtain ⟨v,p⟩ := l
    change ((x v == (p ^^ g v)) || evalClause x (switchClause g cs)) =
      (((x v ^^ g v) == p) || evalClause (switch g x) cs)
    rw [ih]
    cases p <;> cases x v <;> cases g v <;> rfl

def loss (x : Assignment) : Bundle → Int
  | [] => 0
  | (c,w)::rs => (if evalClause x c then 0 else (w:Int)) + loss x rs

theorem loss_nonneg (x : Assignment) (rs : Bundle) : 0 ≤ loss x rs := by
  induction rs with
  | nil => exact Int.le_refl _
  | cons r rs ih => cases r with
    | mk c w => cases h : evalClause x c <;> simp [loss,h] <;> omega

theorem zero_readback (x : Assignment) (rs : Bundle) :
    loss x rs = 0 ↔ ∀ r ∈ rs, 0 < r.2 → evalClause x r.1 = true := by
  induction rs with
  | nil => simp [loss]
  | cons r rs ih =>
    obtain ⟨c,w⟩ := r
    have nonneg := loss_nonneg x rs
    simp only [List.forall_mem_cons]
    change ((if evalClause x c then 0 else (w:Int)) + loss x rs = 0) ↔
      ((0 < w → evalClause x c = true) ∧ _)
    rw [← ih]
    cases h : evalClause x c <;> simp <;> omega

def readTerm (x : Assignment) (t : Term) : Int := if t.1.all x then t.2 else 0
def readPoly (x : Assignment) : List Term → Int
  | [] => 0
  | t::ts => readTerm x t + readPoly x ts

private theorem read_append (x : Assignment) (a b : List Term) :
    readPoly x (a++b) = readPoly x a + readPoly x b := by
  induction a with
  | nil => simp [readPoly]
  | cons t ts ih => simp [readPoly,ih,Int.add_assoc]

private theorem read_negate (x : Assignment) (ts : List Term) :
    readPoly x (ts.map fun (vs,w) => (vs,-w)) = -readPoly x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨vs,w⟩ := t
    cases h : vs.all x <;> simp [readPoly,readTerm,h,ih,Int.neg_add]

private theorem read_extend (x : Assignment) (v : Nat) (ts : List Term) :
    readPoly x (ts.map fun (vs,w) => (v::vs,w)) =
      if x v then readPoly x ts else 0 := by
  induction ts with
  | nil => cases x v <;> rfl
  | cons t ts ih =>
    obtain ⟨vs,w⟩ := t
    cases h : x v <;> simp [readPoly,readTerm,h,ih]

/-- Expand just one original row. Width three gives at most eight monomials. -/
def expand (w : Int) : Clause → List Term
  | [] => [([],w)]
  | (v,p)::cs =>
    let tail := expand w cs
    let prod := tail.map fun (vs,a) => (v::vs,a)
    if p then tail ++ prod.map (fun (vs,a) => (vs,-a)) else prod

theorem expand_read (x : Assignment) (w : Int) (c : Clause) :
    readPoly x (expand w c) = if evalClause x c then 0 else w := by
  induction c with
  | nil => simp [expand,readPoly,readTerm,evalClause]
  | cons l cs ih =>
    obtain ⟨v,p⟩ := l
    cases p with
    | false =>
      change readPoly x ((expand w cs).map (fun (vs,a) => (v::vs,a))) =
        if ((x v == false) || evalClause x cs) then 0 else w
      rw [read_extend,ih]
      cases x v <;> cases evalClause x cs <;> rfl
    | true =>
      change readPoly x (expand w cs ++ (((expand w cs).map (fun (vs,a) => (v::vs,a))).map
        fun (vs,a) => (vs,-a))) = if ((x v == true) || evalClause x cs) then 0 else w
      rw [read_append,read_negate,read_extend,ih]
      cases x v <;> cases evalClause x cs <;> simp <;> omega

def canonical (vs : List Nat) : List Nat := vs.eraseDups.mergeSort

private theorem canon_read (x : Assignment) (vs : List Nat) :
    (canonical vs).all x = vs.all x := by
  apply Bool.eq_iff_iff.mpr
  simp [canonical,List.all_eq_true]

def insertTerm (t : Term) : List Term → List Term
  | [] => [t]
  | s::ts => if t.1 = s.1 then (s.1,t.2+s.2)::ts else s::insertTerm t ts

private theorem insert_read (x : Assignment) (t : Term) (ts : List Term) :
    readPoly x (insertTerm t ts) = readTerm x t + readPoly x ts := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    obtain ⟨a,p⟩ := t
    obtain ⟨b,q⟩ := s
    by_cases h : a=b
    · subst b
      cases v : a.all x <;> simp [insertTerm,readPoly,readTerm,v,Int.add_assoc]
    · simp [insertTerm,h,readPoly,ih]
      omega

def collect : List Term → List Term
  | [] => []
  | (vs,w)::ts => insertTerm (canonical vs,w) (collect ts)

theorem collect_read (x : Assignment) (ts : List Term) :
    readPoly x (collect ts) = readPoly x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨vs,w⟩ := t
    simp [collect,insert_read,readPoly,readTerm,canon_read,ih]

def polynomial (rs : Bundle) :=
  collect (rs.flatMap fun (c,w) => expand w c)

theorem polynomial_read (x : Assignment) (rs : Bundle) : readPoly x (polynomial rs) = loss x rs := by
  unfold polynomial
  rw [collect_read]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨c,w⟩ := r
    simp [loss,read_append,expand_read,ih]

def bit (x : Bool) : Int := if x then 1 else 0

/-- The least possible quadratic cost for one triple equals its cubic term.
The auxiliary can be chosen separately for every distinct triple. -/
def auxiliary (positive a b c : Bool) : Bool :=
  if positive then (a && b) || (a && c) || (b && c) else a && b && c

def gadget (positive a b c t : Bool) : Int :=
  let x := bit a
  let y := bit b
  let z := bit c
  if positive then x*y+x*z+y*z+bit t*(1-x-y-z)
  else bit t*(2-x-y-z)

theorem cubic_minimum (sig a b c : Bool) :
    let original := (if sig then (1:Int) else -1)*bit a*bit b*bit c
    gadget sig a b c (auxiliary sig a b c) = original ∧ ∀ t, original ≤ gadget sig a b c t := by
  cases sig <;> cases a <;> cases b <;> cases c <;> decide

def liftedTerm (x : Assignment) (r : Term) (t : Bool) : Int :=
  match r.1 with
  | [a,b,c] =>
    match r.2 with
    | .ofNat n => (n:Int)*gadget true (x a) (x b) (x c) t
    | .negSucc n => ((n+1:Nat):Int)*gadget false (x a) (x b) (x c) t
  | _ => readTerm x r

def bestAux (x : Assignment) (r : Term) : Bool :=
  match r.1 with
  | [a,b,c] => auxiliary (decide (0≤r.2)) (x a) (x b) (x c)
  | _ => false

private theorem cubic_weight (x : Assignment) (a b c : Nat) (w : Int) :
    let r : Term := ([a,b,c],w)
    liftedTerm x r (bestAux x r)=readTerm x r ∧ ∀ t, readTerm x r ≤ liftedTerm x r t := by
  cases w with
  | ofNat n =>
    cases h : x a <;> cases j : x b <;> cases k : x c <;>
      simp [liftedTerm,bestAux,readTerm,auxiliary,gadget,bit,h,j,k,Bool.forall_bool] <;> omega
  | negSucc n =>
    cases h : x a <;> cases j : x b <;> cases k : x c <;>
      simp [liftedTerm,bestAux,readTerm,auxiliary,gadget,bit,h,j,k,Bool.forall_bool] <;> omega

private theorem lifted_term_bounds (x : Assignment) (r : Term) :
    liftedTerm x r (bestAux x r)=readTerm x r ∧ ∀ t, readTerm x r ≤ liftedTerm x r t := by
  obtain ⟨names,w⟩ := r
  match names with
  | [a,b,c] => exact cubic_weight x a b c w
  | [] | [_] | [_,_] | _::_::_::_::_ => exact ⟨rfl,fun _ => Int.le_refl _⟩

def quadraticEnergy (x : Assignment) : List Term → List Bool → Int
  | [], _ => 0
  | r::rs, ts => liftedTerm x r (ts.head?.getD false) + quadraticEnergy x rs ts.tail

theorem source_minimum (rs : Bundle) (x : Assignment) :
    let p := polynomial rs
    quadraticEnergy x p (p.map (bestAux x)) = loss x rs ∧
    ∀ ts, loss x rs ≤ quadraticEnergy x p ts := by
  have exactEnergy (p : List Term) :
      quadraticEnergy x p (p.map (bestAux x)) = readPoly x p ∧
      ∀ ts, readPoly x p ≤ quadraticEnergy x p ts := by
    induction p with
    | nil => exact ⟨rfl,fun _ => Int.le_refl _⟩
    | cons r p ih =>
      have bound := lifted_term_bounds x r
      constructor
      · change liftedTerm x r (bestAux x r) + quadraticEnergy x p (p.map (bestAux x)) = readTerm x r + readPoly x p
        rw [bound.1,ih.1]
      · intro ts
        exact Int.add_le_add (bound.2 (ts.head?.getD false)) (ih.2 ts.tail)
  simpa only [polynomial_read] using exactEnergy (polynomial rs)

/-- Curvature as a function of the other spins is affine. These two independently
chosen Boolean words attain both extreme values. -/
def slope (take : Int → Bool → Bool) (a : Int) : List (Int × Bool) → Int
  | [] => a
  | (v,b)::vs => (if take v b then v else 0) + slope take a vs

theorem slope_bounds (a : Int) (vs : List (Int × Bool)) :
    slope (fun w _ => decide (w<0)) a vs ≤ slope (fun _ b => b) a vs ∧
    slope (fun _ b => b) a vs ≤ slope (fun w _ => decide (0<w)) a vs := by
  induction vs with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons v vs ih =>
    obtain ⟨v,b⟩ := v
    simp only [slope,decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem isolated_pair (weight : Int) (positive : 0 < weight) (b : Bool) :
    let p (x y : Bool) := if x=b ∧ y=b then weight else 0
    0 < p false false + p true true - p false true - p true false := by
  cases b <;> simpa using positive

theorem same_pair (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> decide

end GAlgebra.SatReadback.CutEnergy
