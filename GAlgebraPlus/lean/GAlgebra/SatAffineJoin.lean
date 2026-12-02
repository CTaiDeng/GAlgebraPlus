import GAlgebra.SatGuard

namespace GAlgebra.SatReadback.AffineJoin

abbrev Row := Nat × Bool
abbrev Pivot := Nat × Row

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

/-- Bit i is the coefficient of coordinate i. Coordinates are dense positions of raw names. -/
def dot : (n : Nat) → Bits n → Nat → Bool
  | 0, _, _ => false
  | n+1, (b,x), mask => (b && mask.testBit n) ^^ dot n x mask

theorem dot_xor (n : Nat) (x : Bits n) (a b : Nat) :
    dot n x (a ^^^ b) = (dot n x a ^^ dot n x b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,x⟩ := x
    simp only [dot, Nat.testBit_xor, ih]
    cases v <;> cases a.testBit n <;> cases b.testBit n <;>
      cases dot n x a <;> cases dot n x b <;> decide

def Holds (n : Nat) (x : Bits n) (r : Row) : Prop := dot n x r.1 = r.2

def Models (n : Nat) (x : Bits n) (rs : List Row) : Prop := ∀ r ∈ rs, Holds n x r

def clearWith (plus : α → α → α) (i : Nat) (p r : Nat × α) : Nat × α :=
  if r.1.testBit i then (r.1 ^^^ p.1,plus r.2 p.2) else r

def eliminateWith (plus : α → α → α) :
    Nat → List (Nat × α) → List (Nat × (Nat × α)) × List (Nat × α)
  | 0, rs => ([],rs)
  | i+1, rs =>
    match rs.find? (fun r => r.1.testBit i) with
    | none => eliminateWith plus i rs
    | some p =>
      let (later,rest) := eliminateWith plus i (rs.map (clearWith plus i p))
      ((i,p) :: later,rest)

abbrev clear := clearWith Bool.xor
abbrev eliminate := eliminateWith Bool.xor

def feasible (n : Nat) (rs : List Row) : Bool := (eliminate n rs).2.all (fun r => !r.2)

private theorem clear_iff (n : Nat) (x : Bits n) (b : Bool) (p r : Row)
    (pivot : p.1.testBit n = true) (hit : Holds (n+1) (b,x) p) :
    Holds n x (clear n p r) ↔ Holds (n+1) (b,x) r := by
  simp only [Holds,dot,pivot,Bool.and_true] at hit
  cases bit : r.1.testBit n with
  | false => simp [Holds, clearWith, dot, bit]
  | true =>
    simp only [Holds, clearWith, bit, ite_true, dot_xor, dot, Bool.and_true]
    rw [← hit]
    cases b <;> cases dot n x p.1 <;> cases dot n x r.1 <;> cases r.2 <;> decide

/-- Exact for every finite system, with the same bits on both sides of every row. -/
theorem feasible_iff (n : Nat) (rs : List Row) :
    feasible n rs = true ↔ ∃ x : Bits n, Models n x rs := by
  induction n generalizing rs with
  | zero =>
    change rs.all (fun r => !r.2) = true ↔ _
    constructor
    · intro h
      refine ⟨(), fun r hr => ?_⟩
      have ht := List.all_eq_true.mp h r hr
      change false = r.2
      cases hv : r.2 <;> simp_all
    · rintro ⟨x,h⟩
      apply List.all_eq_true.mpr
      intro r hr
      have ht : false = r.2 := h r hr
      simp [← ht]
  | succ n ih =>
    cases chosen : rs.find? (fun r => r.1.testBit n) with
    | none =>
      have noBit := List.find?_eq_none.mp chosen
      have same (b : Bool) (x : Bits n) : Models (n+1) (b,x) rs ↔ Models n x rs := by
        unfold Models Holds
        simp only [dot]
        constructor <;> intro h a ha <;> simpa [Bool.eq_false_iff.mpr (noBit a ha)] using h a ha
      change (eliminate (n+1) rs).2.all _ = true ↔ _
      simp only [eliminate, eliminateWith, chosen]
      rw [show (eliminate n rs).2.all (fun r => !r.2) = feasible n rs from rfl, ih]
      exact ⟨fun ⟨x,h⟩ => ⟨(false,x),(same false x).mpr h⟩,
        fun ⟨⟨b,x⟩,h⟩ => ⟨x,(same b x).mp h⟩⟩
    | some p =>
      have hp : p ∈ rs := List.mem_of_find?_eq_some chosen
      have pivot := List.find?_some (p := fun r : Row => r.1.testBit n) chosen
      change (eliminate (n+1) rs).2.all _ = true ↔ _
      simp only [eliminate, eliminateWith, chosen]
      change feasible n (rs.map (clear n p)) = true ↔ _
      rw [ih]
      constructor
      · rintro ⟨x,hx⟩
        let b := p.2 ^^ dot n x p.1
        have hit : Holds (n+1) (b,x) p := by
          simp only [Holds,dot,pivot,Bool.and_true,b]
          cases p.2 <;> cases dot n x p.1 <;> decide
        exact ⟨(b,x),fun r hr => (clear_iff n x b p r pivot hit).mp
          (hx _ (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
      · rintro ⟨⟨b,x⟩,hx⟩
        refine ⟨x,?_⟩
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (clear_iff n x b p s pivot (hx p hp)).mpr (hx s hs)

def reduce (basis : List Pivot) (r : Row) : Row :=
  basis.foldl (fun t p => clear p.1 p.2 t) r

theorem reduce_readback (basis : List Pivot) (n : Nat) (x : Bits n)
    (h : ∀ p ∈ basis, Holds n x p.2) (r : Row) :
    Holds n x (reduce basis r) ↔ Holds n x r := by
  induction basis generalizing r with
  | nil => rfl
  | cons p rest ih =>
    rw [show reduce (p::rest) r = reduce rest (clear p.1 p.2 r) from rfl,
      ih (fun a ha => h a (by simp [ha]))]
    have hp := h p (by simp)
    unfold clear clearWith
    split
    · simp only [Holds, dot_xor] at hp ⊢
      rw [hp]
      cases dot n x r.1 <;> cases r.2 <;> cases p.2.2 <;> decide
    · rfl

/-- Tags follow the same row operations as the coefficients. A zero coefficient
row retains the sum of the selected left masks, which also equals a sum on the right. -/
private def tagged (left right : List Nat) : List (Nat × Nat) :=
  left.map (fun a => (a,a)) ++ right.map (fun b => (b,0))

def independent (n : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest =>
    let basis := independent n rest
    if feasible n ((a,true) :: basis.map (fun k => (k,false))) then a :: basis else basis

def Vanishes (n : Nat) (x : Bits n) (masks : List Nat) : Prop :=
  ∀ k ∈ masks, dot n x k = false

private theorem zeros_iff (n : Nat) (x : Bits n) (masks : List Nat) :
    Models n x (masks.map (fun k => (k,false))) ↔ Vanishes n x masks := by
  simp [Models,Holds,Vanishes]

theorem independent_vanishes (n : Nat) (x : Bits n) (masks : List Nat) :
    Vanishes n x (independent n masks) ↔ Vanishes n x masks := by
  induction masks with
  | nil => rfl
  | cons a rest ih =>
    simp only [independent]
    split
    · simpa only [Vanishes,List.mem_cons,forall_eq_or_imp] using and_congr_right (a := dot n x a = false) (fun _ => ih)
    · next dependent =>
        have forced (h : Vanishes n x (independent n rest)) : dot n x a = false := by
          cases bit : dot n x a with
          | false => rfl
          | true =>
            apply False.elim (dependent ((feasible_iff _ _).mpr ⟨x,?_⟩))
            exact (List.forall_mem_cons.mpr ⟨bit,(zeros_iff _ _ _).mpr h⟩)
        simp only [Vanishes,List.mem_cons,forall_eq_or_imp] at ih forced ⊢
        exact ⟨fun h => ⟨forced h, ih.mp h⟩,fun h => ih.mpr h.2⟩

def intersection (n : Nat) (left right : List Nat) : List Nat :=
  independent n ((eliminateWith Nat.xor n (tagged left right)).2.map Prod.snd)

private def retag (f : α → β) (r : Nat × α) : Nat × β := (r.1,f r.2)

private theorem remainder_map (addA : α → α → α) (addB : β → β → β) (f : α → β)
    (hom : ∀ a b, f (addA a b) = addB (f a) (f b)) (n : Nat) (rows : List (Nat × α)) :
    (eliminateWith addB n (rows.map (retag f))).2 = (eliminateWith addA n rows).2.map (retag f) := by
  induction n generalizing rows with
  | zero => rfl
  | succ i ih =>
    let test : Nat × α → Bool := fun r => r.1.testBit i
    have choice : (rows.map (retag f)).find? (fun r => r.1.testBit i) =
        (rows.find? test).map (retag f) := List.find?_map
    simp only [eliminateWith,choice]
    cases chosen : rows.find? test with
    | none => simpa only [test,chosen,Option.map_none] using ih rows
    | some p =>
      have commute (r : Nat × α) :
          clearWith addB i (retag f p) (retag f r) = retag f (clearWith addA i p r) := by
        by_cases b : r.1.testBit i <;> simp [retag,clearWith,b,hom]
      simpa only [test,chosen,Option.map_some,List.map_map,Function.comp_def,commute] using
        ih (rows.map (clearWith addA i p))

def addBits : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, (a,x), (b,y) => (a ^^ b,addBits n x y)

theorem addBits_dot (n : Nat) (x y : Bits n) (k : Nat) :
    dot n (addBits n x y) k = (dot n x k ^^ dot n y k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    simp only [addBits,dot,ih]
    cases a <;> cases b <;> cases k.testBit n <;> cases dot n x k <;> cases dot n y k <;> decide

private theorem dot_zero (n : Nat) (x : Bits n) : dot n x 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [dot,ih]

def Agrees (n : Nat) (x y : Bits n) (masks : List Nat) : Prop :=
  ∀ m ∈ masks, dot n x m = dot n y m

/-- Readings from two full witnesses glue exactly when they agree on the
computed common subspace. The new witness preserves every original reading. -/
theorem intersection_glues (n : Nat) (left right : List Nat) (x y : Bits n) :
    Agrees n x y (intersection n left right) ↔
      ∃ z : Bits n, Agrees n z x left ∧ Agrees n z y right := by
  let d := addBits n x y
  let src := tagged left right
  have diff (k) : dot n d k = (dot n x k ^^ dot n y k) := addBits_dot n x y k
  have translate : Agrees n x y (intersection n left right) ↔
      Vanishes n d (intersection n left right) := by
    simp [Agrees,Vanishes,diff]
  rw [translate,intersection,independent_vanishes]
  have test : feasible n (src.map (retag (dot n d))) = true ↔
      Vanishes n d ((eliminateWith Nat.xor n src).2.map Prod.snd) := by
    unfold feasible eliminate
    rw [remainder_map Nat.xor Bool.xor (dot n d) (dot_xor n d)]
    simp only [List.all_eq_true,List.forall_mem_map,Vanishes,retag,Bool.not_eq_true']
  rw [← test,feasible_iff]
  have inputs (w : Bits n) : Models n w (src.map (retag (dot n d))) ↔
      Agrees n w d left ∧ Vanishes n w right := by
    simp only [src,tagged,Models,Holds,Agrees,Vanishes,List.forall_mem_map,
      List.forall_mem_append,retag,dot_zero]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hl,hr⟩ := (inputs w).mp hw
    refine ⟨addBits n w y,fun k hk => ?_,fun k hk => ?_⟩
    · rw [addBits_dot,hl k hk,diff]; simp
    · rw [addBits_dot,hr k hk]; simp
  · rintro ⟨z,hl,hr⟩
    refine ⟨addBits n z y,(inputs _).mpr ⟨fun k hk => ?_,fun k hk => ?_⟩⟩
    · rw [addBits_dot,hl k hk,diff]
    · rw [addBits_dot,hr k hk]; simp

def Satisfies (n : Nat) (x : Bits n) (cs : List (List Row)) : Prop :=
  ∀ c ∈ cs, ∃ r ∈ c, Holds n x r

def observables (rows : List (List Row)) : List Nat := (rows.flatMap (List.map Prod.fst)).eraseDups

private theorem transfer (n : Nat) (x y : Bits n) (cs : List (List Row))
    (eqv : Agrees n y x (observables cs)) (h : Satisfies n x cs) : Satisfies n y cs := by
  intro c hc
  obtain ⟨r,hr,hit⟩ := h c hc
  have member : r.1 ∈ observables cs := by
    simp only [observables,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    exact ⟨c,hc,r,hr,rfl⟩
  exact ⟨r,hr,(eqv r.1 member).trans hit⟩

/-- Prefix and suffix can use different models. Agreement on the computed basis
is equivalent to existence of one model satisfying both entire clause families. -/
theorem formula_glues (n : Nat) (before after : List (List Row)) :
    (∃ z : Bits n, Satisfies n z (before ++ after)) ↔
      ∃ x y : Bits n, Satisfies n x before ∧ Satisfies n y after ∧
        Agrees n x y (intersection n (observables before) (observables after)) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨a,b⟩ := List.forall_mem_append.mp h
    exact ⟨z,z,a,b,fun _ _ => rfl⟩
  · rintro ⟨x,y,hx,hy,agree⟩
    obtain ⟨z,l,r⟩ := (intersection_glues _ _ _ _ _).mp agree
    exact ⟨z,List.forall_mem_append.mpr ⟨transfer _ x z _ l hx,transfer _ y z _ r hy⟩⟩

/-- A four-bit discrepancy is encoded relative to the requested value.
For an affine projection with four live faces, the target is reachable iff
some reachable discrepancy has even parity. -/
theorem four_bit_parity (R : Nat → Prop)
    (closed : ∀ a b c, R a → R b → R c → R (a ^^^ b ^^^ c))
    (face : ∀ k ∈ [1,2,4,8], R 0 ∨ R k) :
    R 0 ↔ ∃ k ∈ [0,3,5,6,9,10,12,15], R k := by
  constructor
  · intro h; exact ⟨0,by simp,h⟩
  · rintro ⟨k,hk,h⟩
    by_cases done_ : R 0
    · exact done_
    have a := (face 1 (by decide)).resolve_left done_
    have b := (face 2 (by decide)).resolve_left done_
    have c := (face 4 (by decide)).resolve_left done_
    have d := (face 8 (by decide)).resolve_left done_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact closed 3 1 2 h a b
    · exact closed 5 1 4 h a c
    · exact closed 6 2 4 h b c
    · exact closed 9 1 8 h a d
    · exact closed 10 2 8 h b d
    · exact closed 12 4 8 h c d
    · exact closed 12 4 8 (closed 15 1 2 h a b) c d

private def support (c : Clause) : List Nat := (c.map Prod.fst).mergeSort

private def parityOn (size mask word : Nat) : Bool :=
  (List.range size).foldl (fun b i => b ^^ (mask.testBit i && word.testBit i)) false

/-- At most eight patterns per raw 3-CNF scope. Every row returned is forced by
that scope's clauses; an empty relation contributes the contradictory zero row. -/
private def localEquations (names scope : List Nat) (rows : Formula) : List Row :=
  let small := List.range (2 ^ scope.length)
  let accepted := small.filter fun word =>
    rows.all (evalClause fun v => word.testBit (scope.idxOf v))
  match accepted with
  | [] => [(0,true)]
  | first :: rest => small.filterMap fun mask =>
    let side := parityOn scope.length mask first
    if mask != 0 && rest.all (fun word => parityOn scope.length mask word == side) then
      let full := scope.zipIdx.foldl (fun bits (v,i) =>
        if mask.testBit i then bits ||| (1 <<< names.idxOf v) else bits) 0
      some (full,side)
    else none

structure Problem where
  dimension : Nat
  clauses : List (List Row)

private def negateRow (r : Row) : Row := (r.1,!r.2)

/-- Raw labels are compressed before creating masks. Only clauses with a feasible
falsifying tuple on the affine solution space require a subsequent join. -/
def prepare (f : Formula) : Option Problem := do
  let names := variables f
  let rows := normalize f
  let scopes := (rows.map support).eraseDups
  let laws := scopes.flatMap fun s => localEquations names s (rows.filter fun c => support c == s)
  let (pivots,rest) := eliminate names.length laws
  if rest.any Prod.snd then none else
    let residual := rows.filterMap fun c =>
      let lits := c.map fun (v,s) => reduce pivots (1 <<< names.idxOf v,s)
      if feasible names.length (lits.map negateRow) then some lits else none
    return ⟨names.length,residual⟩

private def readings (basis : List Nat) (word : Nat) : List Row :=
  basis.zipIdx.map fun (mask,i) => (mask,word.testBit i)

/-- Store precisely the reachable readings on the next common subspace. Both
old and new readings and a true literal must hold on the same affine bridge. -/
private def joinStep (n : Nat) (old : List (List Row)) (cut : List Nat) (c : List Row) : List (List Row) :=
  (List.range (2 ^ cut.length)).filterMap fun key =>
    let next := readings cut key
    if old.any (fun previous => c.any (fun l => feasible n (l :: (previous ++ next)))) then
      some next
    else none

private def runJoin (n : Nat) (limit : Option Nat) (past : List Nat)
    (old : List (List Row)) : List (List Row) → Option Bool
  | [] => some (!old.isEmpty)
  | c :: cs =>
    let seen := (past ++ c.map Prod.fst).eraseDups
    let cut := intersection n seen (observables cs)
    if limit.any (fun cap => decide (cap < 2 ^ cut.length)) then none else
      let next := joinStep n old cut c
      if next.isEmpty then some false else runJoin n limit seen next cs

/-- The optional cap bounds the number of readings before allocation. The
unlimited mode decides every legal input. Malformed 3-CNF input is rejected. -/
def solve (limit : Option Nat) (f : Formula) : Option Bool :=
  if f.any (fun c => decide (3 < c.length)) then some false else
    match prepare f with
    | none => some false
    | some p => runJoin p.dimension limit [] [[]] p.clauses

/-- The guarded child alone suffices. On other inputs, impose the three cell literals directly. -/
def solveCell (limit : Option Nat) (h : Formula) : Option Bool :=
  match Guard.decodeCell? h with
  | some g => solve limit g
  | none => solve limit (Signature.pinFormula h Guard.cell)

end GAlgebra.SatReadback.AffineJoin
