import GAlgebra.SatCutProjection
import GAlgebra.SatEikonalCut

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal Eikonal.Cut

def termPairs : List Nat → List (Nat × Nat)
  | [a,b] => [(a,b)]
  | [a,b,c] => [(a,b),(a,c),(b,c)]
  | _ => []

def curvature (ts : List Term) (ij : Nat × Nat) : Int × Int :=
  ts.foldl (fun (lo,hi) (vs,w) =>
    if (termPairs vs).contains ij then
      if vs.length=2 then (lo+w,hi+w) else (lo+min 0 w,hi+max 0 w)
    else (lo,hi)) (0,0)

/-- A mixed-sign curvature has no Boolean switch. Every one-sided nonzero
interval imposes just one parity equation on its endpoint switches. -/
def orientation? (names : List Nat) (ts : List Term) : Option Nat := do
  let pairs := (ts.flatMap fun t => termPairs t.1).eraseDups
  let mut constraints : List AffineJoin.Row := []
  for (a,b) in pairs do
    let (lo,hi) := curvature ts (a,b)
    if lo<0 && hi>0 then return ← none
    if lo != 0 || hi != 0 then
      let mask := 2^(names.idxOf a) + 2^(names.idxOf b)
      constraints := (mask,decide (0<hi)) :: constraints
  let (pivots,extra) := AffineJoin.eliminate names.length constraints
  if extra.any Prod.snd then none else some (ParityFrame.completeMask names.length pivots 0)

private def shiftTerm (names : List Nat) (t : Term) : Term :=
  (t.1.map (fun v => 2+names.idxOf v),t.2)

/-- Nodes 0 and 1 are the source and sink. Each nonzero cubic receives its
own auxiliary. Raw variable names never determine an array size. -/
def quadratic? (names : List Nat) (ts : List Term) : Option (Nat × List Term) := do
  let mut size := names.length+2
  let mut terms := []
  for t in ts do
    if t.2=0 then continue
    let (vs,w) := shiftTerm names t
    match vs with
    | [a,b,c] =>
      let aux := size
      size := size+1
      let mag := (w.natAbs:Int)
      let positive := w>0
      terms := ([aux],if positive then mag else 2*mag) ::
        ([a,aux],-mag) :: ([b,aux],-mag) :: ([c,aux],-mag) :: terms
      if positive then terms := ([a,b],mag)::([a,c],mag)::([b,c],mag)::terms
    | [] | [_] | [_,_] => terms := (vs,w)::terms
    | _ => return ← none
  return (size,collect terms)

structure NetworkForm where
  offset : Int
  graph : Network

def network? (size : Nat) (terms : List Term) : Option NetworkForm := do
  let mut graph := Array.replicate size (Array.replicate size 0)
  let mut unary := Array.replicate size (0:Int)
  let mut base := 0
  for (vs,w) in terms do
    match vs with
    | [] => base := base+w
    | [i] => unary := unary.modify i (· + w)
    | [i,j] =>
      if 0<w then return ← none
      graph := addCapacity graph i j w.natAbs
      unary := unary.modify i (· + w)
    | _ => return ← none
  for i in [2:size] do
    let a := unary[i]!
    if a<0 then
      base := base+a
      graph := addCapacity graph 0 i a.natAbs
    else graph := addCapacity graph i 1 a.toNat
  return ⟨base,graph⟩

/-- Breadth-first predecessors for all vertices reachable in the residual graph. -/
def search (g : Network) (s : Nat) : Array Nat := Id.run do
  let n := g.size
  let mut prev := (Array.replicate n n).set! s s
  let mut queue := #[s]
  for i in [:n] do
    if i >= queue.size then break
    let u := queue[i]!
    for v in [:n] do
      if prev[v]! == n && capacity g u v > 0 then
        prev := prev.set! v u
        queue := queue.push v
  return prev

structure FlowResult where
  value : Nat
  residual : Network

/-- Edmonds--Karp uses a shortest path and sends its entire bottleneck.
Fuel depends only on the vertex count, including for large binary capacities. -/
def maximumFlow? (g : Network) : Option FlowResult := Id.run do
  let n := g.size
  if n<2 then return none
  let mut residual := g
  let mut value := 0
  for _ in [:n^3+1] do
    let prev := search residual 0
    if prev[1]! == n then return some ⟨value,residual⟩
    let mut path : List (Nat × Nat) := []
    let mut v := 1
    for _ in [:n] do
      if v==0 then break
      let u := prev[v]!
      path := (u,v)::path
      v := u
    if v != 0 then return none
    let some first := path.head? | return none
    let amount := path.foldl (fun a (u,v) => min a (capacity residual u v))
      (capacity residual first.1 first.2)
    if amount==0 then return none
    for (a,b) in path do
      residual := residual.modify a (fun r => r.modify b (· - amount))
      residual := addCapacity residual b a amount
    value := value+amount
  return none

structure CutProfile where
  names : List Nat
  mask : Nat
  minimum : Int
  residual : Network

def profile? (rs : Bundle) : Option CutProfile := do
  if !(rs.all (fun r => r.1.length≤3)) then none else
    let names := variables (rs.map Prod.fst)
    let mask ← orientation? names (polynomial rs)
    let flip (v : Nat) := mask.testBit (names.idxOf v)
    let switched := rs.map fun (c,w) => (switchClause flip c,w)
    let (size,quadratic) ← quadratic? names (polynomial switched)
    let form ← network? size quadratic
    let result ← maximumFlow? form.graph
    return ⟨names,mask,form.offset+(result.value:Int),result.residual⟩

/-- Output clauses are over the original names. A positive minimum refutes
the chosen bundle. At zero the residual paths describe every original model. -/
def exportClauses (p : CutProfile) : Formula := Id.run do
  if p.minimum != 0 then return [[]]
  let visible := p.names.length+2
  let mut out := []
  for i in [:visible] do
    if i==1 then continue
    let reach := search p.residual i
    for j in [:visible] do
      if j==0 || i==j || reach[j]! == p.residual.size then continue
      let left := if i==0 then [] else [(p.names[i-2]!,p.mask.testBit (i-2))]
      let right := if j==1 then [] else [(p.names[j-2]!,!p.mask.testBit (j-2))]
      out := (left++right)::out
  return out

end GAlgebra.SatReadback.CutEnergy
