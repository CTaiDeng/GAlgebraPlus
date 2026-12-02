import Init

namespace GAlgebra.SatReadback

/-- Bit true denotes a positive literal. Variable names need not be dense. -/
abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def evalClause (x : Nat → Bool) (c : Clause) : Bool :=
  c.any fun l => x l.1 == l.2

def negativePair (f : Formula) (u v : Nat) : Bool :=
  decide ([(u, false), (v, false)] ∈ f ∨ [(v, false), (u, false)] ∈ f)

namespace Capacity

def positiveRow (vs : List Nat) : Clause := vs.map (fun v => (v, true))

/-- Rows and columns contain original variable names, so a cut can be replayed
without trusting the construction or the matching search. -/
structure Cut where
  rows : List (List Nat)
  cols : List (List Nat)
  deriving Repr

def validCut (f : Formula) (cut : Cut) : Bool :=
  decide (cut.cols.length < cut.rows.length) &&
  cut.rows.all (fun row => f.contains (positiveRow row)) &&
  decide cut.rows.flatten.Nodup &&
  cut.rows.flatten.all (fun v => cut.cols.flatten.contains v) &&
  cut.cols.all (fun col => decide (col.Pairwise (fun u v => negativePair f u v = true)))

private theorem pair_excludes {f : Formula} {x : Nat → Bool} (hm : f.all (evalClause x) = true)
    {u v : Nat} (pair : negativePair f u v = true) (hu : x u = true) : x v ≠ true := by
  intro hv
  rcases of_decide_eq_true pair with h | h
  all_goals
    have bad := List.all_eq_true.mp hm _ h
    simp [evalClause, hu, hv] at bad

private theorem rows_demand (rows : List (List Nat)) (x : Nat → Bool)
    (h : ∀ r ∈ rows, ∃ v ∈ r, x v = true) :
    rows.length ≤ (rows.flatten.filter x).length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    obtain ⟨v, hv, hx⟩ := h r (by simp)
    have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨hv, hx⟩)
    have tail := ih (fun row hr => h row (by simp [hr]))
    simp only [List.length_cons, List.flatten_cons, List.filter_append, List.length_append]
    omega

private theorem column_bound {f : Formula} {x : Nat → Bool} (hm : f.all (evalClause x) = true)
    (col : List Nat) (h : col.Pairwise (fun u v => negativePair f u v = true)) :
    (col.filter x).length ≤ 1 := by
  induction col with
  | nil => simp
  | cons u us ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    cases hu : x u with
    | false => simpa [hu] using ih tail
    | true =>
      have clear : us.filter x = [] :=
        List.filter_eq_nil_iff.mpr fun v hv => pair_excludes hm (head v hv) hu
      simp [hu, clear]

private theorem columns_supply {f : Formula} {x : Nat → Bool} (hm : f.all (evalClause x) = true)
    (cols : List (List Nat)) (h : ∀ c ∈ cols, c.Pairwise (fun u v => negativePair f u v = true)) :
    (cols.flatten.filter x).length ≤ cols.length := by
  induction cols with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have one := column_bound hm c (h c (by simp))
    have rest := ih (fun col hc => h col (by simp [hc]))
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    omega

theorem cut_refutes (f : Formula) (cut : Cut) (hc : validCut f cut = true) (x : Nat → Bool) :
    ¬ f.all (evalClause x) = true := by
  intro hm
  simp only [validCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨less, rows⟩, distinct⟩, covers⟩, cols⟩ := hc
  have need := rows_demand cut.rows x fun r hr => by
    obtain ⟨l, hl, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm _ (rows r hr))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact ⟨v, hv, by simpa using hx⟩
  have supply := columns_supply hm cut.cols cols
  have within : cut.rows.flatten.filter x ⊆ cut.cols.flatten.filter x := by
    intro v hv
    obtain ⟨hr, hx⟩ := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨covers v hr, hx⟩
  have distinctTrue := distinct.sublist (List.filter_sublist (p := x))
  have bound := distinctTrue.length_le_of_subset within
  omega

inductive Certificate where
  | witness (ones : List Nat)
  | deficit (cut : Cut)
  deriving Repr

def replay (f : Formula) : Certificate → Option Bool
  | .witness ones => if f.all (evalClause ones.contains) then some true else none
  | .deficit cut => if validCut f cut then some false else none

theorem replay_sound (f : Formula) (cert : Certificate) (b : Bool) (h : replay f cert = some b) :
    b = true ↔ ∃ x : Nat → Bool, f.all (evalClause x) = true := by
  cases cert with
  | witness ones =>
    by_cases hm : f.all (evalClause ones.contains) = true
    · simp only [replay, ite_eq_left hm, Option.some.injEq] at h
      subst b
      exact ⟨fun _ => ⟨_, hm⟩, fun _ => rfl⟩
    · simp [replay, hm] at h
  | deficit cut =>
    by_cases hc : validCut f cut = true
    · simp only [replay, ite_eq_left hc, Option.some.injEq] at h
      subst b
      constructor
      · intro impossible
        contradiction
      · rintro ⟨x, hx⟩
        exact False.elim (cut_refutes f cut hc x hx)
    · simp [replay, hc] at h

/-- Use a disjoint set of positive rows. Clauses omitted here still take part in both replay rules. -/
def extractRows (f : Formula) : List (List Nat) :=
  let (_, rows) := f.foldl (fun (state : List Nat × List (List Nat)) c =>
    let vs := c.map Prod.fst
    if c.all Prod.snd && !vs.any state.1.contains then
      (vs ++ state.1, vs :: state.2)
    else state) ([], [])
  rows.reverse

def insertColumn (f : Formula) (v : Nat) : List (List Nat) → List (List Nat)
  | [] => [[v]]
  | col :: cs =>
    if col.all (negativePair f v) then (v :: col) :: cs else col :: insertColumn f v cs

abbrev Matching := List (Nat × Nat)

inductive SearchResult where
  | augment (path : Matching)
  | blocked (rows : List Nat)
  | exhausted
  deriving Repr

/-- Discover each row at most once, recording the alternating path to it.
The budget guard is conservative: exhausting it yields no certificate. -/
def augmentFrom (graph : List (List Nat)) (matching : Matching) (start : Nat) : SearchResult :=
  visit (graph.length + 1) [(start, [])] [start]
where
  visit : Nat → List (Nat × Matching) → List Nat → SearchResult
    | _, [], seen => .blocked seen
    | 0, _ :: _, _ => .exhausted
    | fuel+1, (row, path) :: pending, seen =>
      let neighbors := graph[row]?.getD []
      match neighbors.find? (fun c => !matching.any (fun e => e.2 == c)) with
      | some free => .augment ((row, free) :: path)
      | none =>
        let (todo, seen') := neighbors.foldl (fun (st : List (Nat × Matching) × List Nat) col =>
          match matching.find? (fun e => e.2 == col) with
          | none => st
          | some (owner, _) =>
            if st.2.contains owner then st
            else ((owner, (row, col) :: path) :: st.1, owner :: st.2)) (pending, seen)
        visit fuel todo seen'

inductive MatchingResult where
  | full (matching : Matching)
  | deficit (rows : List Nat)
  | incomplete
  deriving Repr

def matchRows (graph : List (List Nat)) : MatchingResult := go [] (List.range graph.length)
where
  go (matching : Matching) : List Nat → MatchingResult
    | [] => .full matching
    | r :: rs =>
      match augmentFrom graph matching r with
      | .augment path =>
        go (path ++ matching.filter (fun e => !path.any (fun a => a.1 == e.1))) rs
      | .blocked subset => .deficit subset
      | .exhausted => .incomplete

def propose (f : Formula) : Option Certificate :=
  let rows := extractRows f
  let cols := rows.flatten.foldl (fun cs v => insertColumn f v cs) []
  let graph := rows.map fun row =>
    (List.range cols.length).filter (fun j => row.any (cols[j]?.getD []).contains)
  match matchRows graph with
  | .incomplete => none
  | .deficit ids =>
    let neighbors := (ids.flatMap (fun i => graph[i]?.getD [])).eraseDups
    some (.deficit ⟨ids.filterMap (fun i => rows[i]?), neighbors.filterMap (fun j => cols[j]?)⟩)
  | .full matching =>
    let ones := matching.filterMap fun (i, j) =>
      (rows[i]?.getD []).find? (cols[j]?.getD []).contains
    some (.witness ones)

def read? (f : Formula) : Option Bool :=
  (propose f).bind (replay f)

theorem read_sound (f : Formula) (b : Bool) (h : read? f = some b) :
    b = true ↔ ∃ x : Nat → Bool, f.all (evalClause x) = true := by
  unfold read? at h
  cases hp : propose f with
  | none => simp [hp] at h
  | some cert => exact replay_sound f cert b (by simpa [hp] using h)

end Capacity
end GAlgebra.SatReadback
