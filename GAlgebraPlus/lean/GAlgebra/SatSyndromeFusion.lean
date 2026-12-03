import GAlgebra.SatSyndromeRepair

namespace GAlgebra.SatReadback.Syndrome

open AffineJoin

/-- Subspaces of the binary syndrome group, encoded by masks and xor. -/
structure Space where
  mem : Nat → Prop
  zero : mem 0
  add : ∀ {a b}, mem a → mem b → mem (a ^^^ b)

def InSum (u v : Space) (z : Nat) :=
  ∃ a b, u.mem a ∧ v.mem b ∧ a ^^^ b = z

def BothNonzero (u v : Space) (z : Nat) :=
  ∃ a b, u.mem a ∧ v.mem b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^^^ b = z

private theorem shift (a b d : Nat) : (a ^^^ d) ^^^ (b ^^^ d) = a ^^^ b := by
  rw [Nat.xor_comm b d, ← Nat.xor_assoc, Nat.xor_assoc a d d, Nat.xor_self]
  simp

private theorem xor_ne_zero (a b : Nat) (ne : a≠b) : a ^^^ b≠0 := by
  intro h
  have eq := congrArg (fun t => t ^^^ b) h
  exact ne (by simpa [Nat.xor_assoc] using eq)

private theorem rescue (u v : Space) (z d : Nat) (du : u.mem d) (dv : v.mem d)
    (nonzero : d ≠ 0) (different : z ≠ d) (h : InSum u v z) : BothNonzero u v z := by
  obtain ⟨a,b,ha,hb,ab⟩ := h
  by_cases az : a=0
  · subst a
    have bz : b=z := by simpa using ab
    subst b
    exact ⟨d,z ^^^ d,du,v.add hb dv,nonzero,xor_ne_zero _ _ different,by
      simpa using shift 0 z d⟩
  by_cases bz : b=0
  · subst b
    have eq : a=z := by simpa using ab
    subst a
    exact ⟨z ^^^ d,d,u.add ha du,dv,xor_ne_zero _ _ different,nonzero,by
      simpa using shift z 0 d⟩
  exact ⟨a,b,ha,hb,az,bz,ab⟩

/-- A common line leaves exactly one missing syndrome. -/
theorem line_sum (u v : Space) (d : Nat) (nonzero : d ≠ 0) (du : u.mem d) (dv : v.mem d)
    (only : ∀ a, u.mem a → v.mem a → a=0 ∨ a=d) (z : Nat) :
    BothNonzero u v z ↔ InSum u v z ∧ z ≠ d := by
  constructor
  · rintro ⟨a,b,ha,hb,az,bz,ab⟩
    refine ⟨⟨a,b,ha,hb,ab⟩,?_⟩
    rintro rfl
    have eq : b ^^^ z=a := by rw [Nat.xor_comm,← ab,Nat.xor_assoc]; simp
    have av : v.mem a := eq ▸ v.add hb dv
    rcases only a ha av with bad | same
    · exact az bad
    · rw [same] at ab
      have : b=0 := by simpa [← Nat.xor_assoc] using congrArg (fun t => z ^^^ t) ab
      exact bz this
  · rintro ⟨sum,ne⟩
    exact rescue u v z d du dv nonzero ne sum

/-- Two distinct common nonzero directions fill the entire sum. -/
theorem plane_sum (u v : Space) (d e : Nat) (nd : d≠0) (ne : e≠0) (de : d≠e)
    (ud : u.mem d) (vd : v.mem d) (ue : u.mem e) (ve : v.mem e) (z : Nat) :
    BothNonzero u v z ↔ InSum u v z := by
  constructor
  · rintro ⟨a,b,ha,hb,_,_,ab⟩; exact ⟨a,b,ha,hb,ab⟩
  · intro sum
    by_cases eq : z=d
    · exact rescue u v z e ue ve ne (eq ▸ de) sum
    · exact rescue u v z d ud vd nd eq sum

private def basis (n : Nat) (masks : List Nat) : List Nat :=
  (eliminate n (masks.map fun m => (m,false))).1.map fun p => p.2.1

private def inSpan (n : Nat) (masks : List Nat) (b : Nat) : Bool :=
  let pivots := (eliminate n (masks.map fun m => (m,false))).1
  (reduce pivots (b,false)).1 == 0

private def common (n : Nat) (left right : List Nat) : List Nat :=
  let tagged := left.map (fun a => (a,a)) ++ right.map (fun a => (a,0))
  basis n ((eliminateWith Nat.xor n tagged).2.map Prod.snd)

/-- An entire linear space, or the same space with a specified point removed. -/
structure Factor where
  directions : List Nat
  hole : Option Nat
  deriving Repr

def fromColumns (n : Nat) (a b : Nat) : Factor :=
  let rows := basis n [a,b]
  ⟨rows,if rows.length=2 then some 0 else none⟩

def merge? (n : Nat) (p q : Factor) : Option Factor := Id.run do
  let dirs := p.directions ++ q.directions
  if p.hole.isNone && q.hole.isNone then return some ⟨basis n dirs,none⟩
  match common n p.directions q.directions with
  | [] => return none
  | d::rest =>
    let missing := match p.hole,q.hole,rest with
      | some a,some b,[] => some (a ^^^ b ^^^ d)
      | _,_,_ => none
    return some ⟨basis n dirs,missing⟩

private def partner (n : Nat) (p : Factor) : List Factor → Option (List Factor)
  | [] => none
  | q::qs =>
    match merge? n p q with
    | some z => some (z::qs)
    | none => (partner n p qs).map (q::·)

private def firstPair (n : Nat) : List Factor → Option (List Factor)
  | [] => none
  | p::ps => (partner n p ps).orElse fun _ => (firstPair n ps).map (p::·)

def fuse (n : Nat) : Nat → List Factor → List Factor
  | 0, ps => ps
  | k+1, ps =>
    match firstPair n ps with
    | some next => fuse n k next
    | none => ps

def pack (g : Row → Bool) : List Row → Nat
  | [] => 0
  | r::rs => (g r).toNat+2*pack g rs

def columns (q : Nat) (rs : List Row) : List (Nat × Nat) :=
  (List.range q).map fun i =>
    (pack (fun r => r.1.testBit (2*i)) rs,pack (fun r => r.1.testBit (2*i+1)) rs)

def factors (q : Nat) (rs : List Row) : List Factor :=
  (columns q rs).map fun (a,b) => fromColumns rs.length a b

/-- If the final spaces sum directly, each component of the target is unique. -/
def direct? (n : Nat) (ps : List Factor) (b : Nat) : Option Bool := Id.run do
  let dirs := ps.flatMap Factor.directions
  if !inSpan n dirs b then return some false
  if (basis n dirs).length != dirs.length then return none
  return some (ps.zipIdx.all fun (p,i) =>
    match p.hole with
    | none => true
    | some h => !inSpan n ((ps.eraseIdx i).flatMap Factor.directions) (b ^^^ h))

def fusion? (q : Nat) (rs : List Row) : Option Bool :=
  let ps := factors q rs
  direct? rs.length (fuse rs.length ps.length ps) (pack Prod.snd rs)

/-- Choose the compressed support when available, otherwise evaluate the exact signed sum. -/
def fusedSolve (f : Formula) : Bool :=
  let src := sourceRows f
  let n := (names src).length+src.length
  let g := repair n (forms src)
  let rs := checksWith n g.equations g.pairs
  match fusion? g.pairs.length rs with
  | some verdict => verdict
  | none => decide (0 < numerator g.pairs.length rs 0 false)

end GAlgebra.SatReadback.Syndrome
