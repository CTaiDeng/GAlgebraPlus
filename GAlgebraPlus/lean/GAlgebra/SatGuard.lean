import GAlgebra.SatSignature
namespace GAlgebra.SatReadback.Guard
abbrev Node := Bool × Option Bool

def step (incoming value outgoing : Bool) : Bool := !incoming || value || outgoing
def allowed (pin : Option Bool) (v : Bool) : Bool :=
  match pin with | none => true | some b => v == b

def Run : Bool → List Node → Bool → List Bool → Prop
  | b, [], last, [] => (!b || last) = true
  | b, (d,p)::qs, last, u::us =>
      allowed p u = true ∧ step b d u = true ∧ Run u qs last us
  | _, _, _, _ => False

def read (pair : Bool × Bool) (b : Bool) : Bool := if b then pair.2 else pair.1
def transition (d : Bool) (p : Option Bool) (after : Bool × Bool) : Bool × Bool :=
  let left := allowed p false && after.1
  let right := allowed p true && after.2
  (left || right, (d && left) || right)
def back (last : Bool) : List Node → Bool × Bool
  | [] => (true,last)
  | (d,p) :: rest => transition d p (back last rest)

theorem transition_iff (b d : Bool) (p : Option Bool) (after : Bool × Bool) :
    read (transition d p after) b = true ↔
    ∃ u, allowed p u = true ∧ step b d u = true ∧ read after u = true := by
  rcases after with ⟨a,c⟩
  cases p with
  | none => cases b <;> cases d <;> cases a <;> cases c <;> decide
  | some pin => cases pin <;> cases b <;> cases d <;> cases a <;> cases c <;> decide

theorem dynamic_exact (qs : List Node) (last b : Bool) :
    read (back last qs) b = true ↔ ∃ us, Run b qs last us := by
  induction qs generalizing b with
  | nil =>
    constructor
    · intro h
      exact ⟨[], by cases b <;> simp_all [read,back,Run]⟩
    · rintro ⟨us,h⟩
      cases us with
      | nil => cases b <;> simp_all [read,back,Run]
      | cons _ _ => exact False.elim h
  | cons a rest ih =>
    rcases a with ⟨d,p⟩
    change read (transition d p (back last rest)) b = true ↔ _
    rw [transition_iff]
    constructor
    · rintro ⟨u,hp,hh,hr⟩
      obtain ⟨us,hs⟩ := (ih u).mp hr
      exact ⟨u::us,hp,hh,hs⟩
    · rintro ⟨us,h⟩
      cases us with
      | nil => exact False.elim h
      | cons u tail => exact ⟨u,h.1,h.2.1,(ih u).mpr ⟨tail,h.2.2⟩⟩

theorem free_back (ds : List Bool) (last : Bool) :
    back last (ds.map fun v => (v,none)) = (true, ds.any id || last) := by
  induction ds with
  | nil => simp [back]
  | cons d ds ih =>
    simp only [List.map_cons,back,ih,List.any_cons,id_eq]
    cases d <;> cases ds.any id <;> cases last <;> decide

def Raise : List Node → List Node → Prop
  | [],[] => True
  | (d,p)::ds,(v,q)::vs => (d = true → v = true) ∧ p=q ∧ Raise ds vs
  | _,_ => False

theorem monotone (qs qs' : List Node) (hr : Raise qs qs') (b last : Bool) (us : List Bool)
    (h : Run b qs last us) : Run b qs' last us := by
  induction qs generalizing b qs' us with
  | nil =>
    cases qs' with
    | nil => exact h
    | cons _ _ => exact False.elim hr
  | cons a rest ih =>
    obtain ⟨d,p⟩ := a
    cases qs' with
    | nil => exact False.elim hr
    | cons a' rest' =>
      obtain ⟨v,q⟩ := a'
      obtain ⟨forward,eq,tail⟩ := hr
      subst q
      cases us with
      | nil => exact False.elim h
      | cons u us =>
        refine ⟨h.1,?_,ih rest' tail u us h.2.2⟩
        have ok := h.2.1
        cases b <;> cases d <;> cases u <;> cases v <;> simp_all [step]

open Eikonal
structure SourceRow where
  a : Literal
  b : Literal
  c : Literal
def val (x : Assignment) (l : Literal) := x l.1 == l.2
def clause (r : SourceRow) : Clause := [r.a,r.b,r.c]
def Feasible (fs : List Bool) (x : Assignment) (r : SourceRow) : Prop :=
  ∃ us, Run true ((fs ++ [val x r.a]).map fun v => (v,none))
    (val x r.b || val x r.c) us

theorem local_projection (fs : List Bool) (x : Assignment) (r : SourceRow) :
    Feasible fs x r ↔ fs.any id = true ∨ evalClause x (clause r) = true := by
  unfold Feasible
  rw [← dynamic_exact, free_back]
  simp [read,clause,evalClause,val,Bool.or_assoc]

theorem projection (fs : List Bool) (rs : List SourceRow) :
    (∃ x : Assignment, ∀ r ∈ rs, Feasible fs x r) ↔
    fs.any id = true ∨ ∃ x : Assignment, (rs.map clause).all (evalClause x) = true := by
  constructor
  · rintro ⟨x,h⟩
    cases hf : fs.any id with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr ⟨x,List.all_eq_true.mpr ?_⟩
      intro c hc
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
      simpa only [hf,Bool.false_eq_true,false_or] using (local_projection fs x r).mp (h r hr)
  · rintro (hf|⟨x,h⟩)
    · exact ⟨fun _ => false,fun r _ => (local_projection fs _ r).mpr (Or.inl hf)⟩
    · exact ⟨x,fun r hr => (local_projection fs x r).mpr
        (Or.inr (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)))⟩


def Fixes : List (Option Bool) → List Bool → Prop
  | [],[] => True
  | p :: ps, b :: bs => allowed p b = true ∧ Fixes ps bs
  | _,_ => False

def MaxFlags (ps : List (Option Bool)) : List Bool := ps.map (fun p => p.getD true)

def Up : List Bool → List Bool → Prop
  | [],[] => True
  | a::as,b::bs => (a = true → b = true) ∧ Up as bs
  | _,_ => False

theorem max_fits (ps : List (Option Bool)) : Fixes ps (MaxFlags ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    change allowed p (p.getD true) = true ∧ _
    exact ⟨by cases p <;> simp [allowed],ih⟩

theorem up_to_max (ps : List (Option Bool)) (fs : List Bool) (h : Fixes ps fs) :
    Up fs (MaxFlags ps) := by
  induction ps generalizing fs with
  | nil =>
    cases fs with | nil => trivial | cons _ _ => exact False.elim h
  | cons p ps ih =>
    cases fs with
    | nil => exact False.elim h
    | cons b bs =>
      refine ⟨?_,ih bs h.2⟩
      have here := h.1
      cases p <;> simp_all [allowed]

theorem raise_free (fs gs : List Bool) (hu : Up fs gs) (t : Bool) :
    Raise ((fs++[t]).map fun z => (z,none)) ((gs++[t]).map fun z => (z,none)) := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => simp [Raise]
    | cons _ _ => exact False.elim hu
  | cons a fs ih =>
    cases gs with
    | nil => exact False.elim hu
    | cons b gs => exact ⟨hu.1,rfl,ih gs hu.2⟩

structure ProbedRow where
  row : SourceRow
  touched : Bool
  keeps : List Bool → Prop

def Accepted (fs : List Bool) (x : Assignment) (q : ProbedRow) : Prop :=
  ∃ us, Run true ((fs ++ [val x q.row.a]).map fun b => (b,none))
    (val x q.row.b || val x q.row.c) us ∧ q.keeps us

theorem accepted_raise {fs gs : List Bool} (up : Up fs gs) (x : Assignment) (q : ProbedRow) :
    Accepted fs x q → Accepted gs x q := by
  rintro ⟨us,h,keep⟩
  exact ⟨us,monotone _ _ (raise_free _ _ up _) _ _ _ h,keep⟩

theorem touched_projection (ps : List (Option Bool)) (qs : List ProbedRow)
    (sourcePins : Assignment → Prop) (openFlag : (MaxFlags ps).any id = true)
    (free : ∀ q ∈ qs, q.touched = false → ∀ us, q.keeps us) :
    (∃ fs x, Fixes ps fs ∧ sourcePins x ∧ ∀ q ∈ qs, Accepted fs x q) ↔
    ∃ x, sourcePins x ∧ ∀ q ∈ qs, q.touched = true → Accepted (MaxFlags ps) x q := by
  constructor
  · rintro ⟨fs,x,flags,pins,allRows⟩
    exact ⟨x,pins,fun q hq _ => accepted_raise (up_to_max ps fs flags) x q (allRows q hq)⟩
  · rintro ⟨x,pins,marked⟩
    refine ⟨MaxFlags ps,x,max_fits ps,pins,?_⟩
    intro q hq
    cases hit : q.touched with
    | true => exact marked q hq hit
    | false =>
      obtain ⟨us,h⟩ := (local_projection (MaxFlags ps) x q.row).mpr (Or.inl openFlag)
      exact ⟨us,h,free q hq hit us⟩

theorem touched_vars (fs : List Bool) (q : ProbedRow) (x y : Assignment)
    (ha : x q.row.a.1 = y q.row.a.1) (hb : x q.row.b.1 = y q.row.b.1)
    (hc : x q.row.c.1 = y q.row.c.1) : Accepted fs x q ↔ Accepted fs y q := by
  simp only [Accepted,val,ha,hb,hc]

theorem all_closed (k : Nat) (rs : List SourceRow) :
    (∃ x : Assignment, ∀ r ∈ rs, Feasible (false :: List.replicate k false) x r) ↔
      ∃ x : Assignment, (rs.map clause).all (GAlgebra.SatReadback.evalClause x) = true := by
  have h : (false :: List.replicate k false).any id = false := by
    induction k with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ]
  simpa only [h,Bool.false_eq_true,false_or] using
    (projection (false :: List.replicate k false) rs)

/-- Original names, switches, the forcing path and row-private names occupy disjoint residues. -/
def original (v : Nat) : Nat := 4 * v
def flag (j : Nat) : Nat := 4 * j + 1
def pad (j : Nat) : Nat := 4 * j + 2
def helper (i j : Nat) : Nat := 4 * (5 * i + j) + 3
def rename (l : Literal) : Literal := (original l.1, l.2)

def block (i : Nat) (r : SourceRow) : Formula :=
  [[(flag 0,true), (helper i 0,true)],
   [(helper i 0,false), (flag 1,true), (helper i 1,true)],
   [(helper i 1,false), (flag 2,true), (helper i 2,true)],
   [(helper i 2,false), (flag 3,true), (helper i 3,true)],
   [(helper i 3,false), rename r.a, (helper i 4,true)],
   [(helper i 4,false), rename r.b, rename r.c]]

def parent (rs : List SourceRow) (r : Nat) : Formula :=
  (List.range r).map (fun j => [(pad j,false),(pad (j+1),true)]) ++
    (rs.zipIdx.flatMap fun (row,i) => block i row) ++
    (List.range r).map (fun j => [(pad j,true)])

def child (rs : List SourceRow) (r : Nat) : Formula := parent rs r ++ [[(flag 0,false)]]
def cell : List Literal := [(flag 1,false),(flag 2,false),(flag 3,false)]

private theorem block_closed (y : Assignment) (i : Nat) (row : SourceRow)
    (closed : ∀ j < 4, y (flag j) = false)
    (h : (block i row).all (evalClause y) = true) :
    evalClause (fun v => y (original v)) (clause row) = true := by
  have f0 := closed 0 (by decide)
  have f1 := closed 1 (by decide)
  have f2 := closed 2 (by decide)
  have f3 := closed 3 (by decide)
  simp [block, evalClause, f0, f1, f2, f3] at h
  obtain ⟨h0, h1, h2, h3, h4, tail⟩ := h
  simp [h0] at h1
  simp [h1] at h2
  simp [h2] at h3
  simp [h3, rename] at h4
  simp [rename] at tail
  rcases h4 with ha | carry
  · simp [clause, evalClause, ha]
  · simp [carry] at tail
    simp [clause, evalClause, tail]

/-- The only nonconstant private bit in the all-closed lift is the final carry. -/
def closedLift (rs : List SourceRow) (x : Assignment) (n : Nat) : Bool :=
  match n % 4 with
  | 0 => x (n / 4)
  | 1 => false
  | 2 => true
  | _ => if (n / 4) % 5 = 4 then
           match rs[(n / 4) / 5]? with
           | some row => !(val x row.a)
           | none => false
         else true

private theorem lifted_original (rs : List SourceRow) (x : Assignment) (v : Nat) :
    closedLift rs x (original v) = x v := by simp [closedLift, original]
private theorem lifted_switch (rs : List SourceRow) (x : Assignment) (j : Nat) :
    closedLift rs x (flag j) = false := by simp [closedLift, flag, Nat.mul_add_mod_self_left]
private theorem lifted_pad (rs : List SourceRow) (x : Assignment) (j : Nat) :
    closedLift rs x (pad j) = true := by simp [closedLift, pad, Nat.mul_add_mod_self_left]
private theorem lifted_helper (rs : List SourceRow) (x : Assignment) (i j : Nat)
    (row : SourceRow) (hj : j < 5) (hi : rs[i]? = some row) :
    closedLift rs x (helper i j) = if j = 4 then !(val x row.a) else true := by
  have a : (4*(5*i+j)+3) % 4 = 3 := by omega
  have b : (4*(5*i+j)+3) / 4 = 5*i+j := by omega
  have c : (5*i+j) % 5 = j := by omega
  have d : (5*i+j) / 5 = i := by omega
  simp [closedLift, helper, a, b, c, d, hi]

private theorem lifted_block (rs : List SourceRow) (x : Assignment) (i : Nat) (row : SourceRow)
    (hi : rs[i]? = some row) (hx : evalClause x (clause row) = true) :
    (block i row).all (evalClause (closedLift rs x)) = true := by
  have h := lifted_helper rs x i
  simp [block, evalClause, rename, lifted_switch, lifted_original,
    h 0 row (by decide) hi, h 1 row (by decide) hi, h 2 row (by decide) hi,
    h 3 row (by decide) hi, h 4 row (by decide) hi, val]
  simpa [clause, evalClause, Bool.or_assoc] using hx

/-- A single specified entry of the updated three-variable table reads the source SAT bit. -/
theorem designated_cell (rs : List SourceRow) (r : Nat) :
    Signature.Extends (child rs r) cell ↔
      ∃ x : Assignment, (rs.map clause).all (evalClause x) = true := by
  constructor
  · rintro ⟨y, hy, pins⟩
    simp only [child, parent, List.all_append, Bool.and_eq_true] at hy
    obtain ⟨⟨⟨_, rows⟩, _⟩, unit⟩ := hy
    have f0 : y (flag 0) = false := by simpa [evalClause] using unit
    have closed (j : Nat) (hj : j < 4) : y (flag j) = false := by
      have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases4 with rfl | rfl | rfl | rfl
      · exact f0
      all_goals exact pins (_,false) (by decide)
    refine ⟨fun v => y (original v), List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hc
    have occurrence : row ∈ rs.zipIdx.map Prod.fst := by simpa only [List.zipIdx_map_fst] using hr
    obtain ⟨⟨row', i⟩, hi, same⟩ := List.mem_map.mp occurrence
    change row' = row at same
    subst row'
    apply block_closed y i row closed
    exact List.all_eq_true.mpr fun c hc =>
      List.all_eq_true.mp rows c (List.mem_flatMap.mpr ⟨_,hi,hc⟩)
  · rintro ⟨x, hx⟩
    let y := closedLift rs x
    refine ⟨y, ?_, ?_⟩
    · simp only [child, parent, List.all_append, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp [y, evalClause, lifted_pad, List.all_map]
      · apply List.all_eq_true.mpr
        intro c hc
        obtain ⟨⟨row,i⟩, hi, hc⟩ := List.mem_flatMap.mp hc
        have idx := List.mem_zipIdx' hi
        have atRow : rs[i]? = some row := by
          rw [List.getElem?_eq_getElem idx.1, ← idx.2]
        have mem : row ∈ rs := List.mem_of_getElem? atRow
        exact List.all_eq_true.mp (lifted_block rs x i row atRow
          (List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨row, mem, rfl⟩))) c hc
      · simp [y, evalClause, lifted_pad, List.all_map]
      · simp [y, evalClause, lifted_switch]
    · intro l hl
      simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact lifted_switch rs x _

def sourceRows : Clause → List SourceRow
  | [] => [⟨(0,true),(0,true),(0,true)⟩, ⟨(0,false),(0,false),(0,false)⟩]
  | [a] => [⟨a,a,a⟩]
  | [a,b] => [⟨a,b,b⟩]
  | a :: b :: c :: _ => [⟨a,b,c⟩]

/-- The tautology keeps all switches visible even when the source contains no clauses. -/
def rowsOf (f : Formula) : List SourceRow :=
  ⟨(0,true),(0,false),(0,true)⟩ :: f.flatMap sourceRows

private theorem row_truth (c : Clause) (hc : c.length ≤ 3) (x : Assignment) :
    ((sourceRows c).map clause).all (evalClause x) = evalClause x c := by
  cases c with
  | nil => cases h : x 0 <;> simp [sourceRows, clause, evalClause, h]
  | cons a t =>
    cases t with
    | nil => simp [sourceRows, clause, evalClause]
    | cons b t =>
      cases t with
      | nil => simp [sourceRows, clause, evalClause]
      | cons c t =>
        have ht : t.length = 0 := by simpa using hc
        have empty := List.eq_nil_of_length_eq_zero ht
        subst t
        simp [sourceRows, clause, evalClause]

theorem rows_readback (f : Formula) (h : ∀ c ∈ f, c.length ≤ 3) (x : Assignment) :
    ((rowsOf f).map clause).all (evalClause x) = f.all (evalClause x) := by
  have taut : evalClause x (clause ⟨(0,true),(0,false),(0,true)⟩) = true := by
    cases hx : x 0 <;> simp [clause, evalClause, hx]
  simp only [rowsOf, List.map_cons, List.all_cons, taut, Bool.true_and]
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.all_append, List.all_cons]
    rw [row_truth _ (h c (by simp)), ih (fun a ha => h a (by simp [ha]))]

theorem source_cell (f : Formula) (arity : ∀ c ∈ f, c.length ≤ 3) (r : Nat) :
    Signature.Extends (child (rowsOf f) r) cell ↔ ∃ x : Assignment, f.all (evalClause x) = true := by
  rw [designated_cell]
  simp only [rows_readback f arity]

private def isPrivateRow (c : Clause) : Bool := c.any (fun l => l.1 % 4 == 3)

private def pathUnit : Clause → Bool
  | [(v,true)] => v % 4 == 2
  | _ => false

private def unrename (l : Literal) : Literal := (l.1 / 4,l.2)

private def decodeBody : Formula → Option (List SourceRow)
  | [] => some []
  | _ :: _ :: _ :: _ :: [_,a,_] :: [_,b,c] :: tail => do
    return ⟨unrename a, unrename b, unrename c⟩ :: (← decodeBody tail)
  | _ => none

/-- The parser consumes the actual child bit names. Re-encoding checks the whole frame. -/
def decodeCell? (h : Formula) : Option Formula := do
  let rs ← decodeBody (h.filter isPrivateRow)
  let r := (h.filter pathUnit).length
  if child rs r = h then some (rs.map clause) else none

private theorem block_filters (i : Nat) (s : SourceRow) :
    (block i s).filter isPrivateRow = block i s ∧ (block i s).filter pathUnit = [] := by
  simp [block, pathUnit, isPrivateRow, helper, Nat.mul_add_mod_self_left]

private theorem read_blocks (rows : List (SourceRow × Nat)) :
    decodeBody (rows.flatMap fun (s,i) => block i s) = some (rows.map Prod.fst) := by
  induction rows with
  | nil => rfl
  | cons q rows ih =>
    obtain ⟨⟨a,b,c⟩,i⟩ := q
    simp_all [block, decodeBody, unrename, rename, original]

private theorem body_filters (rows : List (SourceRow × Nat)) :
    (rows.flatMap fun (s,i) => block i s).filter isPrivateRow = rows.flatMap (fun (s,i) => block i s) ∧
    (rows.flatMap fun (s,i) => block i s).filter pathUnit = [] := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons q rows ih => simp [List.filter_append, (block_filters q.2 q.1).1,
      (block_filters q.2 q.1).2, ih.1, ih.2]

theorem decode_child (rs : List SourceRow) (r : Nat) :
    decodeCell? (child rs r) = some (rs.map clause) := by
  let edges : Formula := (List.range r).map (fun j => [(pad j,false),(pad (j+1),true)])
  let units : Formula := (List.range r).map (fun j => [(pad j,true)])
  let rows := rs.zipIdx.flatMap fun (s,i) => block i s
  have pe : edges.filter isPrivateRow = [] ∧ edges.filter pathUnit = [] := by
    simp [edges, List.filter_eq_nil_iff, pathUnit, isPrivateRow, pad, Nat.mul_add_mod_self_left]
  have pu : units.filter isPrivateRow = [] ∧ units.filter pathUnit = units := by
    simp [units, List.filter_eq_nil_iff, List.filter_eq_self, pathUnit, isPrivateRow, pad,
      Nat.mul_add_mod_self_left]
  have hf : child rs r = edges ++ rows ++ units ++ [[(flag 0,false)]] := rfl
  have body := body_filters rs.zipIdx
  have parts : (child rs r).filter isPrivateRow = rows := by
    simp [hf, List.filter_append, pe.1, pu.1, rows, body.1, isPrivateRow, flag]
  have size : ((child rs r).filter pathUnit).length = r := by
    simp [hf, List.filter_append, pe.2, pu.2, rows, body.2, units, pathUnit]
  have parsed : decodeBody rows = some rs := by
    simpa only [rows,List.zipIdx_map_fst] using read_blocks rs.zipIdx
  simp [decodeCell?, parts, size, parsed]

theorem decode_cell_readback {h g : Formula} (ok : decodeCell? h = some g) :
    Signature.Extends h cell ↔ ∃ x : Assignment, g.all (evalClause x) = true := by
  unfold decodeCell? at ok
  cases parse : decodeBody (h.filter isPrivateRow) with
  | none => simp [parse] at ok
  | some rows =>
    rw [parse] at ok
    change (if child rows (h.filter pathUnit).length = h then some (rows.map clause) else none) = some g at ok
    split at ok
    next eq =>
      obtain rfl := Option.some.inj ok
      rw [← eq]
      exact designated_cell _ _
    next bad => contradiction

end GAlgebra.SatReadback.Guard
