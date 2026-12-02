import GAlgebra.SatSignature

namespace GAlgebra.SatReadback.Signature

open Eikonal

/-- On a two-to-two tie the coordinate uses the chosen bit; three votes always suffice. -/
def vote (tie a b c d : Bool) : Bool :=
  let n := a.toNat + b.toNat + c.toNat + d.toNat
  decide (2 < n) || (decide (n = 2) && tie)

def combine (tie a b c d : Assignment) : Assignment :=
  fun v => vote (tie v) (a v) (b v) (c v) (d v)

theorem three_agree (s x t : Bool) :
    vote s x t t t = t ∧ vote s t x t t = t ∧ vote s t t x t = t ∧ vote s t t t x = t := by
  cases s <;> cases x <;> cases t <;> decide

def Closed (f : Formula) (tie : Assignment) : Prop :=
  ∀ a b c d : Assignment,
    f.all (evalClause a) = true → f.all (evalClause b) = true →
    f.all (evalClause c) = true → f.all (evalClause d) = true →
    f.all (evalClause (combine tie a b c d)) = true

/-- Four supported restrictions are sufficient as soon as the same operator preserves models. -/
theorem four_faces (f : Formula) (tie : Assignment) (closed : Closed f tie) (a b c d : Literal) :
    Extends f [a,b,c,d] ↔
      Extends f [b,c,d] ∧ Extends f [a,c,d] ∧ Extends f [a,b,d] ∧ Extends f [a,b,c] := by
  constructor
  · rintro ⟨x, hx, pins⟩
    have restrict (p : List Literal) (h : ∀ l ∈ p, l ∈ [a,b,c,d]) :
        Extends f p := ⟨x,hx,fun l hl => pins l (h l hl)⟩
    exact ⟨restrict _ (by simp_all), restrict _ (by simp_all),
      restrict _ (by simp_all), restrict _ (by simp_all)⟩
  · rintro ⟨⟨w, hw, pw⟩, ⟨x, hx, px⟩, ⟨y, hy, py⟩, ⟨z, hz, pz⟩⟩
    refine ⟨combine tie w x y z, closed w x y z hw hx hy hz, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h <;> subst l
    · simp only [combine, px a (by simp), py a (by simp), pz a (by simp)]
      exact (three_agree _ _ _).1
    · simp only [combine, pw b (by simp), py b (by simp), pz b (by simp)]
      exact (three_agree _ _ _).2.1
    · simp only [combine, pw c (by simp), px c (by simp), pz c (by simp)]
      exact (three_agree _ _ _).2.2.1
    · simp only [combine, pw d (by simp), px d (by simp), py d (by simp)]
      exact (three_agree _ _ _).2.2.2

/-- Local tables are projections of actual models, including the empty relation. -/
def Local (f : Formula) (vs : List Nat) (x : Assignment) : Prop :=
  ∃ y : Assignment, f.all (evalClause y) = true ∧ ∀ v ∈ vs, y v = x v

theorem closure_iff_local (f : Formula) (arity : ∀ c ∈ f, c.length ≤ 3) (s : Assignment) :
    Closed f s ↔ ∀ vs : List Nat, vs.length ≤ 3 → ∀ a b c d,
      Local f vs a → Local f vs b → Local f vs c → Local f vs d →
      Local f vs (combine s a b c d) := by
  constructor
  · intro h vs _ a b c d ha hb hc hd
    obtain ⟨w, hw, ew⟩ := ha
    obtain ⟨x, hx, ex⟩ := hb
    obtain ⟨y, hy, ey⟩ := hc
    obtain ⟨z, hz, ez⟩ := hd
    exact ⟨_, h w x y z hw hx hy hz, fun v hv => by
      simp only [combine, ew v hv, ex v hv, ey v hv, ez v hv]⟩
  · intro h a b c d ha hb hc hd
    apply List.all_eq_true.mpr
    intro row hr
    let vs := row.map Prod.fst
    have localOf (x : Assignment) (hx : f.all (evalClause x) = true) : Local f vs x :=
      ⟨x, hx, fun _ _ => rfl⟩
    obtain ⟨y, hy, ey⟩ := h vs (by simpa [vs] using arity row hr) a b c d
      (localOf a ha) (localOf b hb) (localOf c hc) (localOf d hd)
    obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp hy row hr)
    apply List.any_eq_true.mpr
    exact ⟨l, hl, by simpa only [ey l.1 (List.mem_map.mpr ⟨l,hl,rfl⟩)] using hit⟩

abbrev Table := List (List Literal × Bool)

private def keysOfSize : List Nat → Nat → List (List Literal)
  | _, 0 => [[]]
  | [], _+1 => []
  | v :: vs, k+1 =>
    let tails := keysOfSize vs k
    keysOfSize vs (k+1) ++ tails.map ((v,false) :: ·) ++ tails.map ((v,true) :: ·)

private def entry (t : Table) (p : List Literal) : Bool :=
  t.any fun (q,b) => b && (q.length == p.length) && p.all q.contains

private def opposite (l : Literal) : Literal := (l.1, !l.2)

def readFour (t : Table) (pins : List Literal) : Bool :=
  let p := pins.eraseDups
  if p.any (fun l => p.contains (opposite l)) then false else
    match p with
    | [a,b,c,d] => entry t [b,c,d] && entry t [a,c,d] &&
        entry t [a,b,d] && entry t [a,b,c]
    | _ => entry t p

/-- The current table is fully materialized at each clause, so queries reuse its entries. -/
def update (t : Table) (c : Clause) : Table :=
  t.map fun (p,_) => (p,c.any fun l => readFour t (l :: p))

/-- Unit constraints select the tie for ternary rows. Binary rows contribute one disjunction. -/
def tieConditions : Clause → Formula
  | [a,b,c] => [[a],[b],[c]]
  | [a,b] => [[a,b]]
  | _ => []

private def arcs : Clause → List (Literal × Literal)
  | [a] => [(opposite a,a)]
  | [a,b] => [(opposite a,b),(opposite b,a)]
  | _ => []

/-- Each round follows arcs from the previously reached vertices. -/
private def reachable (links : List (Literal × Literal)) (bound : Nat) (start goal : Literal) : Bool :=
  let expand (seen : List Literal) := links.foldl (fun acc (u,v) =>
    if seen.contains u && !acc.contains v then v :: acc else acc) seen
  ((List.range bound).foldl (fun seen _ => expand seen) [start]).contains goal

def hasOrientation (vs : List Nat) (conditions : Formula) : Bool :=
  let links := conditions.flatMap arcs
  let reach := reachable links (2 * vs.length)
  vs.all fun v => !(reach (v,false) (v,true) && reach (v,true) (v,false))

/-- Update a supplied exact table on the common variable universe. Only minimal
forbidden restrictions constrain the tie values. -/
def updateExact? (vs : List Nat) (t : Table) (c : Clause) : Option Table :=
  if c.length > 3 || !c.all (fun l => vs.contains l.1) then none else
    let conditions := t.flatMap fun (p, supported) =>
      if !supported && p.all (fun l => entry t (p.erase l)) then
        tieConditions (p.map opposite)
      else []
    if hasOrientation vs conditions then some (update t c) else none

/-- Construct the table from raw clauses when the same operation preserves every prefix. -/
def table? (f : Formula) : Option Table :=
  if f.any (fun c => decide (3 < c.length)) then none else
    let rows := normalize f
    let vs := variables f
    if !hasOrientation vs (rows.flatMap tieConditions) then none else
      let keys := (List.range 4).flatMap (keysOfSize vs)
      some (rows.foldl update (keys.map fun p => (p,true)))

def decideWithTables (f : Formula) : Option Bool := (table? f).map (entry · [])

end GAlgebra.SatReadback.Signature
