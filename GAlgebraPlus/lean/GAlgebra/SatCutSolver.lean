import GAlgebra.SatCutRepair

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal.Cut

def unitWeights (f : Formula) : Bundle := f.map fun c => (c,1)

def binaryWeights (f : Formula) : Bundle :=
  f.map fun c => (c,if c.length=2 then f.length+1 else 1)

def support (c : Clause) := canonical (c.map Prod.fst)

private def partners (c : Clause) := termPairs (support c)

/-- A ternary row whose three variable pairs occur nowhere else obstructs
every positive weighting and every choice of switches. -/
def privateRow (f : Formula) := f.any fun c =>
  c.length==3 && (f.erase c).all (fun d => !((partners d).any (partners c).contains))

def summarize? (f : Formula) : Option Formula := do
  if privateRow f then none else
    let answer ← (profile? (unitWeights f)).orElse (fun _ => profile? (binaryWeights f))
    return exportClauses answer

def unpaid (rs : Bundle) : Formula := (rs.filter (fun r => r.2==0)).map Prod.fst

theorem weight_projection (rs : Bundle) (shadow : Formula) (x : Eikonal.Assignment)
    (exactShadow : shadow.all (evalClause x)=true ↔ loss x rs=0) :
    (shadow++unpaid rs).all (evalClause x)=true ↔ (rs.map Prod.fst).all (evalClause x)=true := by
  rw [List.all_append,Bool.and_eq_true,exactShadow,zero_readback]
  simp only [unpaid,List.all_map,Function.comp_def,List.all_eq_true,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨paid,rest⟩ r hr
    by_cases z : r.2=0
    · exact rest r ⟨hr,z⟩
    · exact paid r hr (by omega)
  · intro all
    exact ⟨fun r hr _ => all r hr, fun r hr => all r hr.1⟩

/-- Replay any nonnegative integral weighting, including rational LP witnesses
after denominators have been cleared. Rows of weight zero stay in the parent. -/
def applyWeights? (f : Formula) (weights : List Nat) : Option Formula := do
  if weights.length != f.length then none else
    let rs := f.zip weights
    let p ← profile? rs
    return exportClauses p ++ unpaid rs

def clauseLinks : Clause → List (Literal × Literal)
  | [l] => [((l.1,!l.2),l)]
  | [a,b] => [((a.1,!a.2),b),((b.1,!b.2),a)]
  | _ => []

/-- All paths on the literal implication graph. Unit consequences carry the
infeasible one-bit choices across different ternary bundles. -/
def binaryClosure (f : Formula) : Formula := Id.run do
  if f.any List.isEmpty then return [[]]
  let names := variables f
  let n := 2*names.length
  if n==0 then return []
  let mut g := Array.replicate n (Array.replicate n 0)
  let node (l : Literal) := 2*names.idxOf l.1 + l.2.toNat
  let literal (i : Nat) : Literal := (names[i/2]!,i%2==1)
  for c in f do
    for (a,b) in clauseLinks c do g := addCapacity g (node a) (node b) 1
  let paths := (List.range n).map (search g) |>.toArray
  let reaches (a b : Nat) := paths[a]![b]! != n
  for i in [:names.length] do
    if reaches (2*i) (2*i+1) && reaches (2*i+1) (2*i) then return [[]]
  let mut cs := []
  for i in [:n] do
    for j in [:n] do
      if i==j || !reaches i j then continue
      let a := literal (i ^^^ 1)
      let b := literal j
      if a==b then cs := [a]::cs
      else if a.1 < b.1 then cs := [a,b]::cs
  return cs.eraseDups

/-- At most eight words are used on one three-name support. The emitted
binary shadow is accepted only when it agrees on all eight words. -/
def ternaryShadow? (names : List Nat) (f : Formula) : Option Formula := do
  if names.length>3 || !(variables f).all names.contains then none else
    let read (mask v : Nat) := mask.testBit (names.idxOf v)
    let words := List.range (2^names.length)
    let models := words.filter fun m => f.all (evalClause (read m))
    if models.isEmpty then return [[]]
    let mut clauses := []
    for (a,i) in names.zipIdx do
      for u in [false,true] do
        if !(models.any fun m => m.testBit i==u) then clauses := [(a,!u)]::clauses
        for (b,j) in names.zipIdx do
          if i>=j then continue
          for v in [false,true] do
            if !(models.any fun m => m.testBit i==u && m.testBit j==v) then
              clauses := [(a,!u),(b,!v)]::clauses
    if words.all (fun m => clauses.all (evalClause (read m)) == models.contains m) then
      return clauses
    else none

private def pairComponents (rows : Formula) : List Formula :=
  rows.foldl (fun groups c =>
    let ps := partners c
    let (near,far) := groups.partition fun block => block.any (fun d => (partners d).any ps.contains)
    (c::near.flatten)::far) []

private def localBinary (binary : Formula) (names : List Nat) :=
  binary.filter fun c => c.all (fun l => names.contains l.1)

private def projectBlock (binary block : Formula) : Formula := Id.run do
  let names := variables block
  let joined := block ++ localBinary binary names
  if names.length>3 then
    if let some answer := summarize? joined then return answer
  let mut out := []
  for vs in (block.map support).eraseDups do
    let rows := block.filter (fun c => support c == vs)
    let input := rows ++ localBinary binary vs
    match ternaryShadow? vs input with
    | some answer => out := answer ++ out
    | none => out := rows ++ out
  return out

def pairPrivate (f : Formula) : Bool := Id.run do
  let mut pairs : List (Nat × Nat) := []
  for c in f do
    let vs := support c
    if c.length != 3 || vs.length != 3 then return false
    pairs := termPairs vs ++ pairs
  let ordered := pairs.mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  return !(ordered.zip (ordered.drop 1)).any (fun (a,b) => a==b)

/-- Every productive round removes at least one ternary row. Independent
switches may be used on sets that share any number of original variables. -/
def reduceBundles (f : Formula) : Formula := go (f.length+1) f
where
  go : Nat → Formula → Formula
    | 0, cs => cs
    | fuel+1, cs => Id.run do
      if pairPrivate cs then return cs
      let bin := binaryClosure (cs.filter fun c => c.length≤2)
      if bin.any List.isEmpty then return [[]]
      let triples := cs.filter (fun c => c.length==3)
      if triples.isEmpty then return bin
      let blocks := pairComponents triples
      if blocks.length>1 then
        if let some answer := summarize? (triples++bin) then return answer
      let rows := (bin ++ blocks.flatMap (projectBlock bin)).eraseDups
      if rows.any List.isEmpty then return [[]]
      if (rows.filter fun c => c.length==3).length < triples.length then return go fuel rows
      return rows

def residual (f : Formula) : Formula :=
  let cs := (normalize f).eraseDups
  let votes := pluralityNames cs
  let voted := peel cs (fromAssignment cs votes.contains)
  let reverse := peel voted (fromAssignment voted (fun v => !votes.contains v))
  let one := peel reverse (fromAssignment reverse (fun _ => true))
  let two := peel one (fromAssignment one (fun _ => false))
  reduceBundles (peel two (matchingFix two))

def decide? (f : Formula) : Option Bool :=
  if !(f.all (fun c => c.length≤3)) then none else
    let rs := residual f
    if rs.any List.isEmpty then some false
    else if rs.all (fun c => c.length≤2) then some (!((binaryClosure rs).any List.isEmpty))
    else none

def solve (f : Formula) : Bool :=
  if !(f.all (fun c => c.length≤3)) then decideCNF f else
    let rs := residual f
    if rs.any List.isEmpty then false else
    if rs.all (fun c => c.length≤2) then !((binaryClosure rs).any List.isEmpty)
    else ParityFrame.solve rs

end GAlgebra.SatReadback.CutEnergy
