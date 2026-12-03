import GAlgebra.SatWindowHull
import GAlgebra.SatEikonalCut

namespace GAlgebra.SatReadback.WindowCount

open Eikonal AffineJoin Polynomial AffineCount

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem no_affine_mass (vs : List Nat) (cs : Formula) (base : List Row)
    (empty : feasible vs.length base = false) : subtractFaces vs cs base = 0 := by
  rw [subtraction_exact,← total_zero vs.length]
  apply congrArg (total vs.length)
  funext x
  have no : linearOK vs.length x base = false := by
    cases h : linearOK vs.length x base with
    | false => rfl
    | true =>
      have yes := (feasible_iff ..).mpr ⟨x,(linear_read ..).mp h⟩
      simp_all
  simp [no,weight]

private theorem no_clause_mass (vs : List Nat) (cs : Formula) (base : List Row)
    (empty : [] ∈ cs) : subtractFaces vs cs base = 0 := by
  rw [subtraction_exact,← total_zero vs.length]
  apply congrArg (total vs.length)
  funext x
  have no : cs.all (evalClause (named vs x)) = false := by
    cases h : cs.all (evalClause (named vs x)) with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (List.all_eq_true.mp h [] empty))
  simp [no,weight]

def cut (cs : Formula) (v : Nat) (b : Bool) := Cut.restrict cs [v] (fun _ => b)

def fixRow (vs : List Nat) (v : Nat) (b : Bool) : Row := (2^vs.idxOf v,b)

theorem split_mass (vs : List Nat) (cs : Formula) (base : List Row) (v : Nat) :
    subtractFaces vs cs base =
    subtractFaces vs (cut cs v false) (fixRow vs v false::base) +
    subtractFaces vs (cut cs v true) (fixRow vs v true::base) := by
  rw [subtraction_exact,subtraction_exact,subtraction_exact,← total_add]
  apply congrArg (total vs.length)
  funext x
  let y := named vs x
  have cutOK (b : Bool) (eq : b=y v) : (cut cs v b).all (evalClause y) = cs.all (evalClause y) :=
    Cut.restrict_readback cs [v] (fun _ => b) y (by simpa using eq)
  have fixOK (b : Bool) : linearOK vs.length x (fixRow vs v b::base) =
      ((y v == b) && linearOK vs.length x base) := rfl
  rw [fixOK,fixOK]
  change weight (cs.all (evalClause y) && _) = weight ((cut cs v false).all (evalClause y) && _) +
    weight ((cut cs v true).all (evalClause y) && _)
  cases h : y v with
  | false => simp [cutOK false h.symm,weight]
  | true => simp [cutOK true h.symm,weight]

/-- Branch only on coordinates seen by the remaining raw clauses. An affine
infeasibility or a newly empty clause stops that branch immediately. -/
def coordinates (vs : List Nat) : List Nat → Formula → List Row → Int
  | [],cs,base =>
    if cs.isEmpty then gauss vs.length base else
      if cs.contains [] then 0 else subtractFaces vs cs base
  | v::rest,cs,base =>
    if cs.isEmpty then gauss vs.length base else
      if cs.contains [] || !feasible vs.length base then 0 else
        coordinates vs rest (cut cs v false) (fixRow vs v false::base) +
        coordinates vs rest (cut cs v true) (fixRow vs v true::base)

theorem coordinates_exact (vs pending : List Nat) (cs : Formula) (base : List Row) :
    coordinates vs pending cs base = subtractFaces vs cs base := by
  induction pending generalizing cs base with
  | nil =>
    unfold coordinates
    split
    · rename_i h; obtain rfl := List.isEmpty_iff.mp h; rfl
    · split
      · rename_i h; exact (no_clause_mass _ _ _ (List.contains_iff_mem.mp h)).symm
      · rfl
  | cons v t ih =>
    unfold coordinates
    split
    · rename_i h; obtain rfl := List.isEmpty_iff.mp h; rfl
    · split
      · rename_i h
        rcases Bool.or_eq_true_iff.mp h with bad | failed
        · exact (no_clause_mass _ _ _ (List.contains_iff_mem.mp bad)).symm
        · exact (no_affine_mass _ _ _ (by simpa using failed)).symm
      · rw [ih,ih,← split_mass]

/-- Size of a fiber of the projection to every name observed by a residual clause. -/
def kernelSize (vs obs : List Nat) (base : List Row) :=
  gauss vs.length (base.map (fun r => (r.1,false)) ++ obs.map (fun v => fixRow vs v false))

def count (g : Core) (p : List Literal) : Int :=
  let vs := g.names
  let base := pins vs p ++ g.linear
  let cs := g.clauses
  let obs := variables cs
  let mass := gauss vs.length base
  if mass ≤ (2 : Int)^cs.length * kernelSize vs obs base then coordinates vs obs cs base
  else subtractFaces vs cs base

theorem count_readback (f : Formula) (scopes : List (List Nat)) (p : List Literal) :
    count (WindowHull.refineCore f scopes) p = AffineCount.count (compile f) p := by
  rw [← WindowHull.count_unchanged f scopes p]
  generalize WindowHull.refineCore f scopes = g
  unfold count AffineCount.count
  dsimp only
  split
  · apply coordinates_exact
  · rfl

theorem positive_readback (f : Formula) (ws : List (List Nat)) (p : List Literal)
    (legal : ∀ l ∈ p, l.1 ∈ variables f) :
    0 < count (WindowHull.refineCore f ws) p ↔ ∃ y, ModelCode.Model f y ∧ Signature.Fits y p := by
  rw [count_readback]
  exact count_positive _ _ legal

def solve (width : Nat) (f : Formula) : Bool :=
  decide (0 < count (WindowHull.refineCore f (WindowHull.windows f width)) [])

theorem solve_readback (width : Nat) (f : Formula) :
    solve width f = true ↔ ∃ y, ModelCode.Model f y := by
  rw [solve,decide_eq_true_eq,positive_readback _ _ [] (by simp)]
  simp [Signature.Fits]

end GAlgebra.SatReadback.WindowCount
