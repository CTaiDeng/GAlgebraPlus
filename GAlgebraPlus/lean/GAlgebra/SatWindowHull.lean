import GAlgebra.SatAffineCount

namespace GAlgebra.SatReadback.WindowHull

open Eikonal AffineJoin Polynomial
abbrev Model := ModelCode.Model

/-- Read a local table word at an original variable name. -/
def readWord (scope : List Nat) (word : List Bool) (v : Nat) : Bool :=
  word[scope.idxOf v]?.getD false

private theorem read_map (scope : List Nat) (y : Assignment) (v : Nat) (h : v ∈ scope) :
    readWord scope (scope.map y) v = y v := by
  simp [readWord,List.getElem?_eq_getElem (by simpa using List.idxOf_lt_length_of_mem h),List.getElem_idxOf]

def contained (f : Formula) (scope : List Nat) : Formula :=
  f.filter fun c => c.all (fun l => scope.contains l.1)

def table (vs scope : List Nat) (f : Formula) (base : List Row) : List (List Bool) :=
  let cs := contained f scope
  (Hamming.words scope.length).filter fun word =>
    let y := readWord scope word
    cs.all (evalClause y) && (base.isEmpty ||
      feasible vs.length (AffineCount.pins vs (scope.map fun v => (v,y v)) ++ base))

theorem table_covers (vs scope : List Nat) (f : Formula) (base : List Row) (x : Bits vs.length)
    (raw : Model f (named vs x)) (old : Models vs.length x base) :
    scope.map (named vs x) ∈ table vs scope f base := by
  let y := named vs x
  let w := scope.map y
  apply List.mem_filter.mpr
  refine ⟨(Hamming.words_spec ..).mpr (by simp),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨inF,inside⟩ := List.mem_filter.mp hc
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp raw c inF)
    apply List.any_eq_true.mpr
    refine ⟨l,hl,?_⟩
    have hv := List.contains_iff_mem.mp (List.all_eq_true.mp inside l hl)
    simpa only [read_map _ _ _ hv] using hit
  · apply Bool.or_eq_true_iff.mpr
    right
    apply (feasible_iff ..).mpr
    refine ⟨x,fun r hr => ?_⟩
    rcases List.mem_append.mp hr with pin | prev
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pin
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact (read_map scope y v hv).symm
    · exact old r prev

private theorem names_in (f : Formula) (scope : List Nat) (v : Nat)
    (h : v ∈ variables (contained f scope)) : v ∈ scope := by
  simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map] at h
  obtain ⟨c,hc,l,hl,rfl⟩ := h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hc).2 l hl)

/-- A retained word has a lift to the current global affine space, and
satisfies precisely the original clauses wholly visible in this window. -/
theorem table_projection (vs scope : List Nat) (f : Formula) (base : List Row) (y : Assignment)
    (inscope : ∀ v ∈ scope, v ∈ vs) :
    scope.map y ∈ table vs scope f base ↔
      Model (contained f scope) y ∧ ∃ x : Bits vs.length, Models vs.length x base ∧
        ∀ v ∈ scope, named vs x v = y v := by
  let z := readWord scope (scope.map y)
  have same (v : Nat) (hv : v ∈ scope) : z v = y v := read_map scope y v hv
  have raw : Model (contained f scope) z ↔ Model (contained f scope) y :=
    ⟨fun h => ModelCode.model_transfer _ z y h (fun v hv => same v (names_in f scope v hv)),
     fun h => ModelCode.model_transfer _ y z h (fun v hv => (same v (names_in f scope v hv)).symm)⟩
  have pinned (x : Bits vs.length) :
      Models vs.length x (AffineCount.pins vs (scope.map fun v => (v,z v)) ++ base) ↔
        Models vs.length x base ∧ ∀ v ∈ scope, named vs x v = y v := by
    constructor
    · intro h
      refine ⟨fun r hr => h r (List.mem_append_right _ hr),fun v hv => ?_⟩
      have member : (2^vs.idxOf v,z v) ∈ AffineCount.pins vs (scope.map fun j => (j,z j)) :=
        List.mem_map.mpr ⟨(v,z v),List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩
      exact (h _ (List.mem_append_left _ member)).trans (same v hv)
    · rintro ⟨old,agree⟩ r hr
      rcases List.mem_append.mp hr with pin | mem
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pin
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
        exact (agree v hv).trans (same v hv).symm
      · exact old r mem
  constructor
  · intro word
    obtain ⟨loc,ok⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp word).2
    refine ⟨raw.mp loc,?_⟩
    rcases Bool.or_eq_true_iff.mp ok with empty | fits
    · have no : base=[] := List.isEmpty_iff.mp empty
      refine ⟨encode vs y,by simp [no,Models],fun v hv => original_bit vs y v (inscope v hv)⟩
    · obtain ⟨x,hx⟩ := (feasible_iff ..).mp fits
      exact ⟨x,(pinned x).mp hx⟩
  · rintro ⟨loc,x,old,agree⟩
    exact List.mem_filter.mpr ⟨(Hamming.words_spec ..).mpr (by simp),Bool.and_eq_true_iff.mpr
      ⟨raw.mpr loc,Bool.or_eq_true_iff.mpr (Or.inr ((feasible_iff ..).mpr ⟨x,(pinned x).mpr ⟨old,agree⟩⟩))⟩⟩

def mask (vs : List Nat) : List Nat → Nat
  | [] => 0
  | v::rest => (2^vs.idxOf v) ^^^ mask vs rest

def xorOn (y : Assignment) : List Nat → Bool
  | [] => false
  | v::rest => y v ^^ xorOn y rest

theorem mask_read (vs : List Nat) (x : Bits vs.length) (sel : List Nat) :
    dot vs.length x (mask vs sel) = xorOn (named vs x) sel := by
  induction sel with
  | nil => exact Polynomial.dot_zero ..
  | cons v t ih => simp only [mask,dot_xor,xorOn,← ih,named]

private theorem xor_congr (x y : Assignment) (s : List Nat) (same : ∀ v ∈ s, x v = y v) :
    xorOn x s = xorOn y s := by
  induction s with
  | nil => rfl
  | cons v t ih =>
    simp [xorOn,same v List.mem_cons_self,ih (fun j hj => same j (List.mem_cons_of_mem _ hj))]

/-- All local parity equations which hold on the tested words. The empty
table yields the inconsistent equation. Masks are stored in raw-name coordinates. -/
def equations (vs scope : List Nat) (words : List (List Bool)) : List Row :=
  match words with
  | [] => [(0,true)]
  | first::rest => (Hamming.words scope.length).filterMap fun m =>
      let sel := scope.filter (readWord scope m)
      let b := xorOn (readWord scope first) sel
      if !sel.isEmpty && rest.all (fun w => xorOn (readWord scope w) sel == b) then
        some (mask vs sel,b)
      else none

theorem equations_hold (vs scope : List Nat) (x : Bits vs.length) (words : List (List Bool))
    (present : scope.map (named vs x) ∈ words) :
    Models vs.length x (equations vs scope words) := by
  cases words with
  | nil => simp at present
  | cons a rest =>
    intro r hr
    obtain ⟨m,_,built⟩ := List.mem_filterMap.mp hr
    let sel := scope.filter (readWord scope m)
    let b := xorOn (readWord scope a) sel
    change (if !sel.isEmpty && rest.all (fun w => xorOn (readWord scope w) sel == b)
      then some (mask vs sel,b) else none) = some r at built
    split at built
    · rename_i h
      obtain rfl := Option.some.inj built
      change dot vs.length x (mask vs sel) = b
      rw [mask_read]
      have same := xor_congr (named vs x) (readWord scope (scope.map (named vs x))) sel
        (fun v hv => (read_map scope _ v (List.mem_filter.mp hv).1).symm)
      rw [same]
      rcases List.mem_cons.mp present with eq | mem
      · rw [eq]
      · exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem)
    · contradiction

/-- Retain a new constraint exactly when an old solution can violate it. -/
def addFresh (n : Nat) (base : List Row) (r : Row) : List Row :=
  if r == (0,false) then base else
    if feasible n ((r.1,!r.2)::base) then r::base else base

private theorem zero_hold (n : Nat) (x : Bits n) : Holds n x (0,false) := by
  exact Polynomial.dot_zero ..

theorem add_readback (n : Nat) (x : Bits n) (base : List Row) (r : Row) :
    Models n x (addFresh n base r) ↔ Models n x base ∧ Holds n x r := by
  unfold addFresh
  split
  · rename_i eq
    obtain rfl := beq_iff_eq.mp eq
    simp [zero_hold]
  · split
    · simp [Models,and_comm]
    · rename_i no
      refine ⟨fun old => ⟨old,?_⟩,And.left⟩
      by_cases ok : Holds n x r
      · exact ok
      exfalso
      have hit : Holds n x (r.1,!r.2) := by
        change dot n x r.1 = !r.2
        change dot n x r.1 ≠ r.2 at ok
        cases h : dot n x r.1 <;> cases k : r.2 <;> simp_all
      exact no ((feasible_iff ..).mpr ⟨x,by simpa [Models] using And.intro hit old⟩)

def merge (n : Nat) (base more : List Row) := more.foldl (addFresh n) base

theorem merge_readback (n : Nat) (x : Bits n) (base more : List Row) :
    Models n x (merge n base more) ↔ Models n x base ∧ Models n x more := by
  induction more generalizing base with
  | nil => simp [merge,Models]
  | cons r rs ih =>
    rw [show merge n base (r::rs) = merge n (addFresh n base r) rs from rfl,ih,add_readback]
    simp [Models,and_assoc]

def step (vs : List Nat) (f : Formula) (scopes : List (List Nat)) (base : List Row) : List Row :=
  merge vs.length base (scopes.flatMap fun s => equations vs s (table vs s f base))

theorem step_preserves (vs : List Nat) (f : Formula) (scopes : List (List Nat))
    (x : Bits vs.length) (base : List Row) (raw : Model f (named vs x)) (old : Models vs.length x base) :
    Models vs.length x (step vs f scopes base) := by
  apply (merge_readback ..).mpr
  refine ⟨old,fun r hr => ?_⟩
  obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp hr
  exact equations_hold vs s x _ (table_covers vs s f base x raw old) r mem

/-- Every strict pass excludes a solution of the old affine system. -/
def close (vs : List Nat) (f : Formula) (scopes : List (List Nat)) : Nat → List Row → List Row
  | 0, base => base
  | fuel+1, base =>
    let next := step vs f scopes base
    if next.length == base.length || !feasible vs.length next then next
    else close vs f scopes fuel next

theorem closure_readback (vs : List Nat) (f : Formula) (scopes : List (List Nat))
    (x : Bits vs.length) (budget : Nat) (base : List Row) :
    (Models vs.length x (close vs f scopes budget base) → Models vs.length x base) ∧
    (Model f (named vs x) → Models vs.length x base → Models vs.length x (close vs f scopes budget base)) := by
  induction budget generalizing base with
  | zero => exact ⟨id,fun _ => id⟩
  | succ k ih =>
    let next := step vs f scopes base
    have stronger : Models vs.length x next → Models vs.length x base := fun h => ((merge_readback ..).mp h).1
    have recur : close vs f scopes (k+1) base = (if next.length == base.length || !feasible vs.length next
      then next else close vs f scopes k next) := rfl
    rw [recur]
    split
    · exact ⟨stronger,step_preserves vs f scopes x base⟩
    · exact ⟨fun h => stronger ((ih _).1 h),fun raw h => (ih _).2 raw (step_preserves _ _ _ _ _ raw h)⟩

def refineCore (f : Formula) (scopes : List (List Nat)) : AffineCount.Core :=
  let vs := variables f
  let g := Polynomial.prepare f
  let base := close vs f scopes (vs.length+1) (merge vs.length [] g.linear)
  ⟨vs,AffineCount.trim vs base g.chosen,base⟩

theorem core_readback (f : Formula) (scopes : List (List Nat)) (x : Bits (variables f).length) :
    let g := refineCore f scopes
    Model f (named (variables f) x) ↔
      g.clauses.all (evalClause (named (variables f) x)) = true ∧ Models (variables f).length x g.linear := by
  let vs := variables f
  let g := Polynomial.prepare f
  let start := merge vs.length [] g.linear
  let base := close vs f scopes (vs.length+1) start
  have hi : Models vs.length x start ↔ Models vs.length x g.linear := by
    rw [merge_readback]; simp [Models]
  have h := closure_readback vs f scopes x (vs.length+1) start
  change Model f (named vs x) ↔ (AffineCount.trim vs base g.chosen).all _ = true ∧ Models vs.length x base
  constructor
  · intro raw
    obtain ⟨chosen,linear⟩ := (prepare_readback f x).mp raw
    have hb := h.2 raw (hi.mpr linear)
    exact ⟨(AffineCount.trim_readback vs x base hb g.chosen).trans chosen,hb⟩
  · rintro ⟨chosen,hb⟩
    apply (prepare_readback f x).mpr
    exact ⟨(AffineCount.trim_readback vs x base hb g.chosen).symm.trans chosen,hi.mp (h.1 hb)⟩

theorem count_unchanged (f : Formula) (scopes : List (List Nat)) (p : List Literal) :
    AffineCount.count (refineCore f scopes) p = AffineCount.count (AffineCount.compile f) p := by
  let vs := variables f
  let g := refineCore f scopes
  change AffineCount.subtractFaces vs g.clauses (AffineCount.pins vs p ++ g.linear) = _
  rw [AffineCount.subtraction_exact,AffineCount.count_exact]
  apply congrArg (AffineCount.total vs.length)
  funext x
  let y := named vs x
  have lineq : AffineCount.linearOK vs.length x g.linear = true ↔ Models vs.length x g.linear := by
    simp [AffineCount.linearOK,Models,Holds,List.all_eq_true]
  have orig : (g.clauses.all (evalClause y) && AffineCount.linearOK vs.length x g.linear) =
      f.all (evalClause y) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,lineq]
    exact (core_readback f scopes x).symm
  have pin : AffineCount.linearOK vs.length x (AffineCount.pins vs p) =
      p.all (fun l => y l.1 == l.2) := by simp [AffineCount.linearOK,AffineCount.pins,y,named,Function.comp_def]
  rw [show AffineCount.linearOK vs.length x (AffineCount.pins vs p ++ g.linear) =
    (AffineCount.linearOK vs.length x (AffineCount.pins vs p) && AffineCount.linearOK vs.length x g.linear)
    from List.all_append,pin]
  change AffineCount.weight (g.clauses.all (evalClause y) && (_ && _)) =
    AffineCount.weight ((_ : Bool) && f.all (evalClause y))
  rw [← orig]
  simp only [Bool.and_left_comm]
  rfl

def certify (f : Formula) (scopes : List (List Nat)) : Option Bool :=
  let g := refineCore f scopes
  if g.clauses.isEmpty then some (decide (0 < AffineCount.count g [])) else none

theorem certify_sound (f : Formula) (scopes : List (List Nat)) (b : Bool) (hit : certify f scopes = some b) :
    b = true ↔ ∃ y, Model f y := by
  unfold certify at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    rw [decide_eq_true_eq,count_unchanged,AffineCount.count_positive _ [] (by simp)]
    simp [Signature.Fits]
  · contradiction

/-- Build components by shared pairs of variable names; no clause ordering,
sign convention, or contiguous range of names is required. -/
private def meet (a b : List Nat) : Bool := (a.filter b.contains).length ≥ 2

private def group (next : List Nat) (groups : List (List (List Nat))) : List (List (List Nat)) :=
  let (touch,rest) := groups.partition (fun g => g.any (meet next))
  (next::touch.flatten)::rest

def windows (f : Formula) (width : Nat) : List (List Nat) :=
  let supports := f.map fun c => (c.map Prod.fst).eraseDups
  let groups := supports.foldl (fun gs s => group s gs) []
  (groups.flatMap fun g =>
    let s := g.flatten.eraseDups
    if s.length ≤ width then [s] else g.filter (fun t => t.length ≤ width)).eraseDups

def read? (f : Formula) (width : Nat) := certify f (windows f width)

end GAlgebra.SatReadback.WindowHull
