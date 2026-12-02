import GAlgebra.SatEikonal

namespace GAlgebra.SatReadback.Eikonal.Cut

inductive Node where
  | source
  | variable (name : Nat)
  | sink
  deriving DecidableEq

abbrev Arc := Node × Node

/-- Source side is true. A directed edge charges true at its tail and false at its head. -/
def side (x : Assignment) : Node → Bool
  | .source => true
  | .variable v => x v
  | .sink => false

def crosses (x : Assignment) (a : Arc) : Bool := side x a.1 && !side x a.2

def clauseArc : Clause → Option Arc
  | [] => some (.source, .sink)
  | [(v,true)] => some (.source, .variable v)
  | [(v,false)] => some (.variable v, .sink)
  | [(u,false),(v,true)] => some (.variable u, .variable v)
  | [(v,true),(u,false)] => some (.variable u, .variable v)
  | _ => none

theorem clause_arc_readback (c : Clause) (a : Arc) (h : clauseArc c = some a) (x : Assignment) :
    crosses x a = !evalClause x c := by
  unfold clauseArc at h
  split at h <;> cases h <;> simp [crosses, side, evalClause, Bool.and_comm]

theorem compiled_readback (f : Formula) (arcs : List Arc) (h : f.mapM clauseArc = some arcs)
    (x : Assignment) : arcs.any (crosses x) = !f.all (evalClause x) := by
  induction f generalizing arcs with
  | nil => simp at h; subst arcs; rfl
  | cons c f ih =>
    cases hc : clauseArc c with
    | none => simp [List.mapM_cons, hc] at h
    | some a =>
      cases ht : f.mapM clauseArc with
      | none => simp [List.mapM_cons, hc, ht] at h
      | some tail =>
        simp [List.mapM_cons, hc, ht] at h
        subst arcs
        simp [clause_arc_readback c a hc x, ih tail ht, Bool.not_and]

theorem capped_penalty (cap d bad : Nat) (bound : d ≤ cap) :
    min cap (d + cap * bad) = if bad = 0 then d else cap := by
  cases bad with
  | zero => simp [Nat.min_eq_right bound]
  | succ k => simp only [Nat.mul_succ, Nat.succ_ne_zero, ↓reduceIte]; omega

private abbrev Network := Array (Array Nat)

private def arcIndex (names : List Nat) : Node → Nat
  | .source => names.length
  | .variable v => names.idxOf v
  | .sink => names.length+1

private def addCapacity (g : Network) (u v w : Nat) : Network :=
  g.modify u fun row => row.modify v (· + w)

private def capacity (g : Network) (u v : Nat) : Nat := (g[u]?.bind (·[v]?)).getD 0

/-- Find one simple augmenting path. Vertices are marked when enqueued. -/
private def augmentingPath (g : Network) (source sink : Nat) : Option (List (Nat × Nat)) :=
  visit g.size [(source, [])] [source]
where
  visit : Nat → List (Nat × List (Nat × Nat)) → List Nat → Option (List (Nat × Nat))
    | 0, _, _ | _, [], _ => none
    | fuel+1, (u, path) :: pending, seen =>
      if capacity g u sink > 0 then some ((u,sink) :: path)
      else
        let fresh := (List.range g.size).filter fun v => !seen.contains v && capacity g u v > 0
        visit fuel (fresh.map (fun v => (v, (u,v) :: path)) ++ pending) (fresh ++ seen)

private def pushUnit (g : Network) (u v : Nat) : Network :=
  addCapacity (g.modify u (fun row => row.modify v (· - 1))) v u 1

/-- The readout is clipped at cap. Each round sends one unit of integral flow. -/
private def cappedFlow (source sink : Nat) : Nat → Network → Nat
  | 0, _ => 0
  | fuel+1, g =>
    match augmentingPath g source sink with
    | none => 0
    | some path => 1 + cappedFlow source sink fuel (path.foldl (fun net (u,v) => pushUnit net u v) g)

/-- An exact point query on the implication and unit-clause domain. All names in the
matrix are indexed by occurrence, including when the input uses sparse binary names. -/
def value? (f : Formula) (free ones : List Nat) : Option Nat := do
  let arcs ← (normalize f).mapM clauseArc
  let names := variables f
  let n := names.length
  let cap := n+1
  let size := n+2
  let empty := Array.replicate size (Array.replicate size 0)
  let hard := arcs.foldl (fun net a =>
    addCapacity net (arcIndex names a.1) (arcIndex names a.2) cap) empty
  let graph := names.zipIdx.foldl (fun net (v,j) =>
    let cost := if free.contains v then 1 else cap
    if ones.contains v then addCapacity net n j cost else addCapacity net j (n+1) cost) hard
  return cappedFlow n (n+1) cap graph

/-- Endpoints of a maximal matching of same-sign co-occurrences in normalized clauses. -/
def conflictCover (f : Formula) : List Nat :=
  let edges := f.flatMap fun c => c.flatMap fun a =>
    (c.filter fun b => a.1 < b.1 && a.2 == b.2).map fun b => (a.1,b.1)
  edges.foldl (fun marked (u,v) =>
    if marked.contains u || marked.contains v then marked else u :: v :: marked) []

/-- Satisfied clauses disappear and fixed false literals disappear from the others. -/
def restrictClause (fixed : List Nat) (state : Assignment) (c : Clause) : Option Clause :=
  if c.any (fun (v,s) => fixed.contains v && state v == s) then none
  else some (c.filter (fun l => !fixed.contains l.1))

def restrict (f : Formula) (fixed : List Nat) (state : Assignment) : Formula :=
  f.filterMap (restrictClause fixed state)

theorem restrict_readback (f : Formula) (fixed : List Nat) (p y : Assignment)
    (agree : ∀ v ∈ fixed, p v = y v) :
    (restrict f fixed p).all (evalClause y) = f.all (evalClause y) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    by_cases hit : c.any (fun (v,s) => fixed.contains v && p v == s) = true
    · obtain ⟨⟨v,s⟩, hv, both⟩ := List.any_eq_true.mp hit
      obtain ⟨mem, val⟩ := Bool.and_eq_true_iff.mp both
      have good : evalClause y c = true := List.any_eq_true.mpr
        ⟨(v,s), hv, (agree v (List.contains_iff_mem.mp mem)) ▸ val⟩
      have reduced : restrictClause fixed p c = none := ite_eq_left hit
      simp only [restrict, List.filterMap_cons, reduced, List.all_cons, good, Bool.true_and]
      exact ih
    · have eqc : evalClause y (c.filter fun l => !fixed.contains l.1) = evalClause y c := by
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          obtain ⟨l, hl, ok⟩ := List.any_eq_true.mp h
          exact List.any_eq_true.mpr ⟨l, (List.mem_filter.mp hl).1, ok⟩
        · intro h
          obtain ⟨⟨v,s⟩, hv, ok⟩ := List.any_eq_true.mp h
          have outside : v ∉ fixed := fun mem => hit (List.any_eq_true.mpr
            ⟨(v,s), hv, Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr mem,
              (agree v mem).symm ▸ ok⟩⟩)
          exact List.any_eq_true.mpr ⟨(v,s), List.mem_filter.mpr ⟨hv, by simp [outside]⟩,ok⟩
      have reduced : restrictClause fixed p c = some (c.filter fun l => !fixed.contains l.1) :=
        ite_eq_right hit
      simp only [restrict, List.filterMap_cons, reduced, List.all_cons, eqc]
      exact congrArg (fun a => evalClause y c && a) ih

def flipSets : List Nat → List (List Nat)
  | [] => [[]]
  | v :: vs =>
    let tail := flipSets vs
    tail ++ tail.map (v :: ·)

theorem flip_sets_length (vs : List Nat) : (flipSets vs).length = 2^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [flipSets, ih, Nat.pow_succ, Nat.mul_two]

/-- Compile the remaining directions after fixing a conflict cover. The initial cap
uses all raw variables. An infeasible restricted point carries its own local cap. -/
def pointValue (f : Formula) (free ones : List Nat) : Nat :=
  let normalized := normalize f
  let fixed := conflictCover normalized
  let cap := (variables f).length+1
  let candidates := flipSets (fixed.filter free.contains)
  candidates.foldl (fun best edits =>
    let state := fun v => ones.contains v != edits.contains v
    let g := restrict normalized fixed state
    let names := variables g
    let localFree := names.filter free.contains
    let localOnes := names.filter state
    let d := match value? g localFree localOnes with
      | some value => value
      | none => solve (obstacle g) localFree state
    if d ≤ names.length then min best (d + edits.length) else best) cap

/-- Visible input bits are pinned. Every auxiliary bit is free to select its side. -/
def ProjectsZero (positiveArcs : List Arc) (visible : List Nat) (x : Assignment) : Prop :=
  ∃ y : Assignment, (∀ a ∈ positiveArcs, crosses y a = false) ∧ ∀ v ∈ visible, y v = x v

private theorem closed_edge (a : Arc) (x y : Assignment) (hx : crosses x a = false)
    (hy : crosses y a = false) :
    crosses (fun v => x v && y v) a = false ∧ crosses (fun v => x v || y v) a = false := by
  have mand (n : Node) : side (fun v => x v && y v) n = (side x n && side y n) := by
    cases n <;> rfl
  have mor (n : Node) : side (fun v => x v || y v) n = (side x n || side y n) := by
    cases n <;> rfl
  simp only [crosses, mand, mor] at *
  revert hx hy
  cases side x a.1 <;> cases side x a.2 <;> cases side y a.1 <;> cases side y a.2 <;> decide

theorem projected_zero_lattice (arcs : List Arc) (visible : List Nat) (x y : Assignment)
    (hx : ProjectsZero arcs visible x) (hy : ProjectsZero arcs visible y) :
    ProjectsZero arcs visible (fun i => x i && y i) ∧
      ProjectsZero arcs visible (fun i => x i || y i) := by
  obtain ⟨p, hp, px⟩ := hx
  obtain ⟨q, hq, qy⟩ := hy
  constructor
  · exact ⟨fun i => p i && q i, fun a ha => (closed_edge a p q (hp a ha) (hq a ha)).1,
      fun v hv => by simp only [px v hv, qy v hv]⟩
  · exact ⟨fun i => p i || q i, fun a ha => (closed_edge a p q (hp a ha) (hq a ha)).2,
      fun v hv => by simp only [px v hv, qy v hv]⟩

/-- A common orientation cannot make the endpoints of all three positive edges opposite. -/
theorem triangle_orientation (a b c : Bool) : ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
  cases a <;> cases b <;> cases c <;> decide

end GAlgebra.SatReadback.Eikonal.Cut
