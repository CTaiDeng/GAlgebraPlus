import GAlgebra.SatBoundary

namespace GAlgebra.SatReadback.Boundary

open Eikonal

private def smallest (f : Formula) : Clause :=
  f.foldl (fun a c => if c.length < a.length then c else a) (f.headD [])

/-- Search a bounded number of distinct names, recording the original literals. -/
def findModel : Nat → Formula → Option (List Literal)
  | 0,f => if f.isEmpty then some [] else none
  | fuel+1,f => Id.run do
    if f.isEmpty then return some []
    if f.contains [] then return none
    let clause := smallest f
    let some (v,b) := clause.head? | return none
    let attempt (value : Bool) :=
      (findModel fuel (Cut.restrict f [v] (fun _ => value))).map ((v,value)::·)
    if let some result := attempt b then return some result
    if clause.length==1 then return none
    return attempt (!b)

/-- Both answers have independent readbacks on the original local input. -/
def local? (fuel : Nat) (f : Formula) : Option Bool :=
  match findModel fuel f with
  | some ls =>
    if f.all (evalClause (fun v => ls.contains (v,true))) then some true else none
  | none => if WindowObstruction.replay (fuel+1) f then some false else none

theorem local_sound (fuel : Nat) (f : Formula) (result : local? fuel f=some b) :
    b=true ↔ HasModel f := by
  unfold local? at result
  split at result
  next ls given =>
    split at result
    next pass =>
      cases result
      exact ⟨fun _ => ⟨_,pass⟩,fun _ => rfl⟩
    next => contradiction
  next noneFound =>
    split at result
    next refuted =>
      cases result
      constructor
      · intro h; contradiction
      · rintro ⟨x,h⟩
        exact False.elim (WindowObstruction.replay_refutes _ _ refuted x h)
    next => contradiction

def collectTable (oracle : List Literal → Option Bool) : List (List Literal) → Option Formula
  | [] => some []
  | w::ws => do
    let yes ← oracle w
    let tail ← collectTable oracle ws
    return if yes then tail else forbid w :: tail

private theorem collect_exact (oracle : List Literal → Option Bool) (ws : List (List Literal))
    {out} (ok : collectTable oracle ws=some out) :
    (∀ w∈ws, (oracle w).isSome=true) ∧
    out=((ws.filter fun w => !(oracle w).getD false).map forbid) := by
  induction ws generalizing out with
  | nil =>
    simp [collectTable] at ok
    subst out
    simp
  | cons w ws ih =>
    cases h : oracle w with
    | none => simp [collectTable,h] at ok
    | some b =>
      cases t : collectTable oracle ws with
      | none => simp [collectTable,h,t] at ok
      | some cs =>
        obtain ⟨total,eq⟩ := ih t
        refine ⟨?_,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|inside
          · simp [h]
          · exact total v inside
        · cases b <;> simp [collectTable,h,t] at ok <;> subst out <;> simp [h,eq]

/-- Query each boundary word once, with a bound measured on the parent. -/
def transfer? (cap : Nat) (f : Formula) (u : List Nat) : Option Formula := do
  let part := inside f u
  let vs := variables part
  let b := frontier f u
  if part.isEmpty || vs.length>cap || b.length>2 then none else
    let rows ← collectTable (fun w => local? vs.length (pinned part w)) (words b)
    return rows ++ outside f u

theorem transfer_readback (cap : Nat) (f : Formula) (u : List Nat) {out}
    (ok : transfer? cap f u=some out) (x : Assignment) :
    ModelCode.Model out x ↔ ∃ y, ModelCode.Model f y ∧ ∀ v, v∉u → y v=x v := by
  let oracle := fun w => local? (variables (inside f u)).length (pinned (inside f u) w)
  unfold transfer? at ok
  dsimp only at ok
  split at ok
  next => contradiction
  next pass =>
    change (do let rows ← collectTable oracle (words (frontier f u))
               return rows ++ outside f u) = some out at ok
    cases t : collectTable oracle (words (frontier f u)) with
    | none => simp [t] at ok
    | some cs =>
      simp [t] at ok
      subst out
      obtain ⟨total,exactRows⟩ := collect_exact _ _ t
      rw [exactRows]
      apply parent_readback
      intro w hw
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (total w hw)
      have sound := local_sound _ _ hb
      simpa only [hb,Option.getD_some] using sound

theorem transfer_exists (cap : Nat) (f : Formula) (u : List Nat) {out}
    (ok : transfer? cap f u=some out) : HasModel out ↔ HasModel f := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,hy,_⟩ := (transfer_readback cap f u ok x).mp h
    exact ⟨y,hy⟩
  · rintro ⟨x,h⟩
    exact ⟨x,(transfer_readback cap f u ok x).mpr ⟨x,h,fun _ _ => rfl⟩⟩

structure Bag where
  port : Nat
  privateNames : List Nat
  deriving Repr

private def adjacency (f : Formula) (names : List Nat) := Id.run do
  let mut graph := Array.replicate names.length (#[] : Array Nat)
  for c in f do
    let vs := (c.map (fun l => names.idxOf l.1)).eraseDups
    for i in vs do
      for j in vs do
        if i != j && !graph[i]!.contains j then graph := graph.modify i (·.push j)
  return graph

/-- Iterative DFS. Pop each biconnected block at the moment its last child
returns, so that descendants can be summarized before their parent. -/
def blocks (f : Formula) : List Bag := Id.run do
  let raw := variables f
  let names := raw.toArray
  let graph := adjacency f raw
  let n := names.size
  let edges := graph.foldl (fun count vs => count+vs.size) 0
  let mut order := Array.replicate n n
  let mut low := Array.replicate n n
  let mut parent := Array.replicate n n
  let mut next := Array.replicate n 0
  let mut clock := 0
  let mut result := []
  for root in [:n] do
    if order[root]! != n then continue
    order := order.set! root clock
    low := low.set! root clock
    clock := clock+1
    let mut stack := [root]
    let mut path : List (Nat × Nat) := []
    for _ in [:edges+n+1] do
      let v::rest := stack | break
      let atEdge := next[v]!
      if atEdge<graph[v]!.size then
        let w := graph[v]![atEdge]!
        next := next.set! v (atEdge+1)
        if order[w]! == n then
          parent := parent.set! w v
          order := order.set! w clock
          low := low.set! w clock
          clock := clock+1
          path := (v,w)::path
          stack := w::stack
        else if w != parent[v]! && order[w]!<order[v]! then
          path := (v,w)::path
          low := low.set! v (min low[v]! order[w]!)
      else
        stack := rest
        let p := parent[v]!
        if p<n then
          low := low.set! p (min low[p]! low[v]!)
          if order[p]!≤low[v]! then
            let mut group := []
            for _ in [:path.length] do
              let (a,b)::tail := path | break
              path := tail
              group := a::b::group
              if a==p && b==v then break
            let members := (group.eraseDups.filter (· != p)).map (fun i => names[i]!)
            result := ⟨names[p]!,members⟩ :: result
  return result.reverse

def budget (f : Formula) := 4*(1+Nat.log2 (2+(f.map List.length).sum))

def foldBags (cap : Nat) : List Bag → Formula → Formula
  | [], f => f
  | bag::rest, f =>
    if f.contains [] then f else
    if bag.privateNames.length>cap then foldBags cap rest f else
      foldBags cap rest ((transfer? cap f bag.privateNames).getD f)

def residual (f : Formula) := foldBags (budget f) (blocks f) f

theorem fold_readback (cap : Nat) (bags : List Bag) (f : Formula) :
    HasModel (foldBags cap bags f) ↔ HasModel f := by
  induction bags generalizing f with
  | nil => rfl
  | cons g gs ih =>
    unfold foldBags
    split
    · rfl
    · split
      · exact ih f
      · rw [ih]
        cases t : transfer? cap f g.privateNames with
        | none => rfl
        | some cs => exact transfer_exists _ _ _ t

def units? (f : Formula) : Option Bool := do
  if f.contains [] then return false
  if !f.all (fun c => c.length≤1) then none else
    let ls := f.flatten
    return !ls.any (fun (v,b) => ls.contains (v,!b))

theorem units_sound (f : Formula) {b : Bool} (ok : units? f=some b) :
    b=true ↔ HasModel f := by
  unfold units? at ok
  split at ok
  next empty =>
    cases ok
    constructor
    · intro h; contradiction
    · rintro ⟨x,h⟩
      exact List.all_eq_true.mp h [] (List.contains_iff_mem.mp empty)
  next notEmpty =>
    split at ok
    next => contradiction
    next widths =>
      simp only [Bool.not_eq_true'] at widths
      have narrow : ∀ c∈f, c.length≤1 := by simpa [List.all_eq_true] using widths
      have singleton {c : Clause} (hc : c∈f) : ∃ l, c=[l] := by
        cases c with
        | nil => exact False.elim (notEmpty (List.contains_iff_mem.mpr hc))
        | cons l tail =>
          have le := narrow _ hc
          cases tail <;> simp_all
      have holds (x : Assignment) (h : ModelCode.Model f x) : ∀ l∈f.flatten, x l.1=l.2 := by
        intro l hl
        obtain ⟨c,hc,mem⟩ := List.mem_flatten.mp hl
        obtain ⟨v,rfl⟩ := singleton hc
        obtain rfl : l=v := by simpa using mem
        simpa [evalClause] using List.all_eq_true.mp h _ hc
      cases ok
      constructor
      · intro accepted
        let x : Assignment := fun v => f.flatten.contains (v,true)
        refine ⟨x,List.all_eq_true.mpr ?_⟩
        intro c hc
        obtain ⟨⟨v,bit⟩,rfl⟩ := singleton hc
        have here : (v,bit) ∈ f.flatten := List.mem_flatten.mpr ⟨_,hc,List.mem_cons_self⟩
        have no : (f.flatten.any (fun (v,b) => f.flatten.contains (v,!b)))=false :=
          by simpa using accepted
        have opposite := List.any_eq_false.mp no (v,bit) here
        cases bit <;> simp_all [x,evalClause]
      · rintro ⟨x,h⟩
        change (!(f.flatten.any (fun (v,b) => f.flatten.contains (v,!b))))=true
        simp only [Bool.not_eq_true']
        apply List.any_eq_false.mpr
        intro l hl bad
        have a := holds x h l hl
        have b := holds x h (l.1,!l.2) (List.contains_iff_mem.mp bad)
        cases l.2 <;> simp_all

def solve (f : Formula) : Bool :=
  let reduced := residual f
  match units? reduced with
  | some verdict => verdict
  | none => CutEnergy.solve reduced

theorem finished_readback (f : Formula) {b : Bool} (done : units? (residual f)=some b) :
    solve f=b ∧ (b=true ↔ HasModel f) :=
  ⟨by simp [solve,done],(units_sound (residual f) done).trans (fold_readback _ _ _)⟩

end GAlgebra.SatReadback.Boundary
