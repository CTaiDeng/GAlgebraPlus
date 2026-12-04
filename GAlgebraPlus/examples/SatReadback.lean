import GAlgebra.SatLift
import GAlgebra.SatEikonalCut
import GAlgebra.SatGuard
import GAlgebra.SatPatch
import GAlgebra.SatAffineJoin
import GAlgebra.SatGateRepair
import GAlgebra.SatWitnessClock
import GAlgebra.SatDirection
import GAlgebra.SatBonferroni
import GAlgebra.SatCubicLift
import GAlgebra.SatMomentCycle
import GAlgebra.SatWindowCount
import GAlgebra.SatWindowObstruction
import GAlgebra.SatSyndromeFusion
import GAlgebra.SatSyndromeGraph
import GAlgebra.SatWitnessSpan
import GAlgebra.SatFibreDirections
import GAlgebra.SatMedianResidual
import GAlgebra.SatAffinePorts
import GAlgebra.SatSeparatorBlocks
import GAlgebra.SatBalancedCuts
import GAlgebra.SatMajorityCells
import GAlgebra.SatIsolatedWord
import GAlgebra.SatCubicPhase
import GAlgebra.SatQuadraticFibre
import GAlgebra.SatPolarAlgebra
import GAlgebra.SatIntegerBox
import GAlgebra.SatChoiceProjection
import GAlgebra.SatRoofCuts

open GAlgebra.SatReadback

namespace SatReadbackExample

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as =>
    let tails := subsets as
    tails ++ tails.map (a :: ·)

def truthTable (f : Formula) : Bool :=
  (subsets (variables f)).any fun ones =>
    f.all fun c => c.any fun (v, polarity) => ones.contains v == polarity

def compare (f : Formula) : Bool :=
  let expected := truthTable f
  let g := normalize f
  decideByWalsh g == expected && decideByOrbits g (exchangeBlocks g) == expected &&
    decideCNF f == expected

def clique (n : Nat) : Formula :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun j => [(i, false), (j, false)]

def triples (n : Nat) : Formula :=
  (List.range (n-2)).map fun i => [(i, true), (i+1, true), (i+2, true)]

def prefixTable (n : Nat) : Spectrum :=
  let live := List.range n
  (clique n).foldl (fun prior c => projectProduct prior (clauseSpectrum c) live) [([], 1)]

def threeHoles (m : Nat) : Formula :=
  let conflicts := (List.range 3).flatMap fun col =>
    (clique m).map fun c => c.map fun (i, s) => (3*i + col, s)
  let choices := (List.range m).map fun i => [(3*i,true), (3*i+1,true), (3*i+2,true)]
  conflicts ++ choices

def incidenceFormula (rows : List (List Nat)) : Formula :=
  let stride := rows.flatten.foldl max 0 + 1
  let entries := rows.zipIdx.flatMap fun (row, i) => row.map fun c => (i*stride+c, c)
  let conflicts := entries.flatMap fun (v, col) =>
    (entries.filter fun (w, other) => v < w && col == other).map fun e => [(v,false),(e.1,false)]
  conflicts ++ rows.zipIdx.map (fun (row,i) => row.map (fun c => (i*stride+c, true)))

def distinctChoices : List (List Nat) → List Nat → Bool
  | [], _ => true
  | row :: rs, used => row.any (fun c => !used.contains c && distinctChoices rs (c :: used))

/-- Edges of the Mycielski graph of a cycle, followed by vertex-choice clauses and the guard. -/
def shadowCycle (t : Nat) : Formula :=
  let edges := (List.range t).flatMap fun i =>
    [(i,(i+1)%t), (t+i,(i+1)%t), (t+i,(i+t-1)%t), (2*t,t+i)]
  let neg := edges.flatMap (fun (a,b) => (List.range 3).map (fun c => [(3*a+c,false),(3*b+c,false)]))
  let vs := 2*t+1
  let pos := (List.range vs).map (fun v => (List.range 3).map (fun c => (3*v+c,true)))
  neg ++ pos ++ (List.range 3).map (fun c => [(c,false),(3*vs,true)])

def check (ok : Bool) (what : String) : IO Unit :=
  if ok then IO.println what else throw (IO.userError what)

def directDistance (f : Formula) (free ones : List Nat) : Nat :=
  let vs := variables f
  (subsets vs).foldl (fun best model =>
    let diff := vs.filter fun v => ones.contains v != model.contains v
    if diff.all free.contains && f.all (evalClause model.contains) then min best diff.length else best)
    (vs.length + 1)

def forcedPath (r : Nat) (contradiction : Bool) : Formula :=
  (List.range r).map (fun i => [(100+i,false),(101+i,true)]) ++
    (List.range r).map (fun i => [(100+i,true)]) ++ (if contradiction then [[(100+r,false)]] else [])

def checkEikonal : IO Unit := do
  let bits := subsets [0,1]
  let rows : Formula := [[],[(0,true)],[(1,true)],[(0,false)],[(1,false)],
    [(0,false),(1,true)],[(1,false),(0,true)]]
  let pieces := subsets rows
  check (pieces.length * bits.length^2 == 2048 && pieces.all fun f =>
    bits.all fun s => bits.all fun x =>
      let expected := directDistance f s x
      Eikonal.solve (Eikonal.obstacle f) ((variables f).filter s.contains) x.contains == expected &&
        Eikonal.Cut.value? f s x == some expected)
    "2048 point queries: independent pinned Hamming minimum, G-PDE, and integral cut agree"
  let triangle : Formula := [[(0,true),(1,true)],[(1,true),(2,true)],[(2,true),(0,true)]]
  let emptyOnes : List Nat := []
  check (Eikonal.solve (Eikonal.obstacle triangle) [0,1,2] emptyOnes.contains == 2 &&
    (Eikonal.Cut.value? triangle [0,1,2] []).isNone &&
    residualRegion 1 (triangle ++ forcedPath 14 false))
    "positive triangle: exact distance two, outside the cut compiler, padded image in the residual"
  let triples : List Formula := [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [[(0,a),(1,b),(2,c)],[(0,!a),(1,!b)]]
  let trials := triangle :: [[(0,true),(0,false)],[(2,true),(2,true)],[]] :: triples
  let points := subsets [0,1,2]
  check (trials.length * points.length^2 == 640 && trials.all fun f =>
    points.all fun s => points.all fun x => Eikonal.Cut.pointValue f s x == directDistance f s x)
    "640 general point queries: conflict cover, frozen coordinates, local caps and exact minimum agree"
  let cycle : Formula := (List.range 5).map fun i => [(i,true),((i+1)%5,true)]
  check ((Eikonal.Cut.conflictCover cycle).length == 4 &&
    Eikonal.Cut.pointValue cycle (variables cycle) [] == 3)
    "odd cycle on five vertices: four cover coordinates, distance three"
  let f : Formula := [[(1048576,true),(1048576,false)],[(13,true),(13,true)]]
  check (Eikonal.Cut.value? f [13] [] == some 1 && Eikonal.Cut.value? f [] [] == some 3)
    "sparse names and normalization preserve the raw dimension, distance, and frozen bits"
  for bad in [false,true] do
    let f := forcedPath 14 bad
    let n := (variables f).length
    check (residualRegion 1 f && !clockCandidate 1 f && n == 15 &&
      Eikonal.Cut.value? f (variables f) [] == some (if bad then n+1 else n))
      s!"implicit G-PDE in the residual: contradiction={bad}, distance={if bad then n+1 else n}"

private def checkSilent (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError "table or guard differs from its independent readback")

def checkSignatures : IO Unit := do
  let vs := [0,1,2,3]
  let a : Clause := [(0,true),(1,true),(2,true)]
  let b : Clause := [(1,true),(2,true),(3,true)]
  let units := vs.map fun v => [(v,false)]
  let compatible := subsets ([a,b,[(0,true),(3,false)]] ++ units)
  check (compatible.length == 128 && compatible.all fun f =>
    Signature.decideWithTables f == some (truthTable f))
    "128 four-variable prefixes: uniform table verdict agrees with direct truth, including both endpoints"
  let extra : Formula := [[(0,true)],[(0,true),(2,true),(3,true)],[],[(1,false),(3,true)]]
  let mut fchecks := 0
  for f in compatible do
    let base := f ++ vs.map (fun v => [(v,false),(v,true)])
    let some t := Signature.table? base | throw (IO.userError "missing exact parent table")
    for c in extra do
      let some t' := Signature.updateExact? vs t c | throw (IO.userError "missing semantic orientation")
      let models := (subsets vs).filter fun ones => (c::base).all (evalClause ones.contains)
      checkSilent (t'.all fun (p,live) =>
        live == models.any (fun ones => p.all (fun (v,sgn) => ones.contains v == sgn)))
      fchecks := fchecks + t'.length
  check (fchecks == 33280) "33280 updated cells agree with independent full assignment projections"
  let oppositeTernary : Formula := [a,[(0,false),(1,false),(2,false)]]
  let recovered := [(0,true)] :: oppositeTernary
  check (Signature.table? recovered == none &&
      Signature.decideWithTables [[(3257,false),(3257,true)],[]] == some false &&
      Signature.decideWithTables [[(13,true),(14,true),(15,true),(16,true)]] == none)
    "raw orientation conflict, sparse tautology with empty clause, invalid arity"
  for source in [[],[[]],[a], [[(17,true)],[(17,false)]]] do
    let rows := Guard.rowsOf source
    let common := fun v : Nat =>
      if v % 4 == 1 then v / 4 == 1
      else if v % 4 == 3 then (v/4) % 5 == 0
      else v % 4 == 2
    checkSilent ((Guard.parent rows 3).all (evalClause common) &&
      (Guard.child rows 3).all (evalClause common) && residualRegion 0 (Guard.parent rows 3) &&
      residualRegion 0 (Guard.child rows 3))
  IO.println "four source encodings: shared models and both raw endpoints in the fixed residual"

private def xorScope (a b c : Nat) (rhs : Bool) : Formula :=
  (List.range 8).filterMap fun w =>
    let x := w.testBit 0
    let y := w.testBit 1
    let z := w.testBit 2
    if (x ^^ y ^^ z) == rhs then none else some [(a,!x),(b,!y),(c,!z)]

private def prism (t : Nat) (oddCharge : Bool) : Formula :=
  (List.range t).flatMap fun i =>
    let j := (i+1)%t
    xorScope i j (2*t+i) (oddCharge && i == 0) ++ xorScope (t+i) (t+j) (2*t+i) false

private def span (gs : List Nat) : List Nat :=
  gs.foldl (fun ls a => (ls ++ ls.map (· ^^^ a)).eraseDups.mergeSort) [0]

def checkAffineJoin (small triples : List Formula) : IO Unit := do
  let spaces := ((subsets [1,2,3,4,5,6,7]).map span).eraseDups
  check (spaces.length == 16 && spaces.all fun u => spaces.all fun v =>
    span (AffineJoin.intersection 3 u v) == u.filter v.contains)
    "256 ordered pairs of binary subspaces: independent span intersection agrees"
  check ((small ++ triples).all fun f => AffineJoin.solve none f == some (truthTable f))
    "768 raw formulas: affine join agrees with exhaustive truth on both endpoints"
  let mixed : Formula := [[(0,true),(1,true),(3,false)],[(0,false),(2,false),(4,true)],
      [(1,true),(3,false),(4,true)],[(2,true),(3,true),(4,false)],[(0,false)],[(4,false)]]
  let tests := (subsets mixed).flatMap fun cs =>
    [xorScope 0 1 2 false ++ cs,xorScope 0 1 2 true ++ cs]
  check (tests.length == 128 && tests.all fun f =>
    AffineJoin.solve none f == some (truthTable f))
    "128 five-variable mixed systems: exact quotient, nonlinear clauses and direct truth agree"
  for t in [3,7] do
    for oddCharge in [false,true] do
      let f := prism t oddCharge
      let h := Guard.child (Guard.rowsOf f) 5
      checkSilent (AffineJoin.solveCell (some 1) h == some (!oddCharge) &&
        Guard.decodeCell? h == some ((Guard.rowsOf f).map Guard.clause))
  IO.println "four guarded prisms: even and odd total charges solved with one allowed reading"
  let raw := GateRepair.denseTriples 4
  check (raw.length == 64 && raw.all (evalClause fun _ => true) &&
    AffineJoin.solveCell (some 4) (Guard.child (Guard.rowsOf raw) 3) == none)
    "dense tripartite controls: known satisfying assignment and separator budget exhausted"
  let sparse : Formula := [[(2^95,true)],[(2^95,false)]]
  check (AffineJoin.solve none sparse == some false &&
    Guard.decodeCell? [[(11,true)]] == none && AffineJoin.solveCell none [[(Guard.flag 1,true)]] == some false &&
    AffineJoin.solve none [[(0,true),(1,true),(2,true),(3,true)]] == some false)
    "sparse 96-bit name, damaged guard, direct pin fallback and invalid arity"

private def verifyRepair (f : Formula) : Bool :=
  let expected := truthTable f
  let renameable := (subsets (variables f)).any fun xs =>
    (normalize f).all fun c => (c.filter (fun (v,b) => xs.contains v != b)).length ≤ 1
  match GateRepair.solve f with
  | .yes xs => expected && f.all (evalClause xs.contains)
  | .no => !expected
  | .unknown => !renameable

private def star (first : Nat) : List GateRepair.Gate :=
  [1,2,3].flatMap fun j =>
    [⟨.conj,0,j,first+2*(j-1)⟩,⟨.disj,0,j,first+2*(j-1)+1⟩]

private def verifyOperations (k : Nat) : Bool :=
  let n := 2^k
  let words := List.range n
  (List.range (2^n)).all fun table =>
    let good := !table.testBit 0 && table.testBit (n-1) && words.all fun x => words.all fun y =>
      table.testBit (x &&& y) == (table.testBit x && table.testBit y) &&
      table.testBit (x ||| y) == (table.testBit x || table.testBit y)
    let selects := (List.range k).any fun i => words.all fun w => table.testBit w == w.testBit i
    good == selects

def checkGateRepair (small triples : List Formula) : IO Unit := do
  check ((small ++ triples).all verifyRepair)
    "768 independent raw truth and orientation checks, including every renamable Horn case"
  check ((List.range 4).all verifyOperations)
    "278 Boolean operation tables through arity three: precisely projections preserve both gates and constants"
  let rigid := GateRepair.decorate [] (star 4)
  let models := (List.range 1024).filter fun w => rigid.all (evalClause w.testBit)
  check (models.length == 16 && (models.map (· % 16)).eraseDups.length == 16)
    "1024 wire words: every four-switch setting has exactly one six-gate extension"
  let dense := GateRepair.denseTriples 4
  let forced : Formula := [[(0,true)],[(4,false)],[(8,false)]]
  let cases_ := [(dense,true),(dense ++ forced,false)]
  for (f,expected) in cases_ do
    let withGates := (GateRepair.decorate f (star (2^70))).reverse.map List.reverse
    let witnessOK := match GateRepair.solve withGates with
      | .yes xs => expected && withGates.all (evalClause xs.contains)
      | .no => !expected
      | .unknown => false
    let fixed := Guard.child (Guard.rowsOf withGates) 3
    checkSilent (witnessOK && GateRepair.clockCell 0 fixed == some expected)
  IO.println "dense positive and pinned negative endpoints, shuffled gates, sparse names, one-reading clock"
  let base := GateRepair.decorate [] (star 4)
  check (GateRepair.solve (base ++ [[(0,true)],[(1,true)],[(4,false)]]) == .no &&
    GateRepair.cell? [[(Guard.flag 1,true)]] == some false)
    "pinned functional output and protected original switch"
  let hard : List Formula := [[],[[]],[[(0,true)],[(0,false)]],
    [[(2,true),(2,false)],[(2,true),(5,false),(8,true)]]]
  for f in hard do
    let g := GateRepair.residualSource 4 f
    checkSilent (GateRepair.solve g == .unknown &&
      GateRepair.clockCell 0 (Guard.child (Guard.rowsOf g) 3) == none)
  IO.println "four arbitrary-source residual lifts: both outcomes survive the combined clock"

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).flatMap fun s => [false::s,true::s]

def checkWitnessClock (small triples : List Formula) : IO Unit := do
  let cases := small ++ triples
  check (cases.length == 768 && cases.all fun f =>
    let result := ModelCode.findModel f
    result.isSome == truthTable f && result.all (fun xs => f.all (evalClause xs.contains)))
    "weighted model decoder: 768 original formulas agree with independent truth"
  check ((List.range 16).all fun k => (List.range (ModelCode.count k)).all fun j =>
    match ModelCode.unrank k j with
    | some w => ModelCode.price w ≤ k && ModelCode.rank k w == j
    | none => false) "weighted ranks: every stored index decodes within its token budget"
  let points := List.range 5
  let orders := points.flatMap fun a => points.flatMap fun b => points.flatMap fun c =>
    (points.filter (fun d => (a*d+25-b*c)%5 != 0)).map fun d => ModelCode.order points 5 a b c d
  check (orders.length == 480 && points.all fun i => points.all fun j => points.all fun k =>
    i == j || j == k || i == k ||
    (orders.filter (fun vs => vs.idxOf i < vs.idxOf j && vs.idxOf j < vs.idxOf k)).length == 80)
    "480 projective matrices: six relative orders of every distinct triple are equally frequent"
  let seeds := (List.range 6).flatMap words
  let raw : List Formula := [[],[[]],[[(0,true)]],[[(7,false)],[(7,true)]],
    ModelCode.pairFamily 1,[[(2^96,true),(2^96,true)],[(3,false),(2^96,false)]]]
  check (raw.all fun f => (List.range 32).all fun B =>
    (WitnessClock.solve f [] B).isSome == seeds.any fun u =>
      (WitnessClock.trial f u (B/2^u.length)).isSome)
    "fixed clock: 192 roots match independent paid-code enumeration including zero credit"
  check (WitnessClock.solve [[(0,true)]] [] 1 == none &&
         WitnessClock.solve [[(0,true)]] [] 2 == some [0] &&
         WitnessClock.nodes 0 == 0 && (List.range 80).all (fun B => WitnessClock.nodes B ≤ 2*B-1))
    "empty search and the first funded child have distinct outcomes"
  let rows : List WitnessClock.Row := [(.halt true,.halt true,.halt true)]
  let prog := true :: WitnessClock.machineCode rows []
  check ([0,1,2,4,16,30].all (fun n =>
    let f := ModelCode.pairFamily n
    WitnessClock.trial f prog 1 == some (variables f)) &&
    WitnessClock.trial [[(2^96,false)]] prog 1 == none &&
    WitnessClock.trial [[(2^96,true)]] prog 0 == none)
    "one fixed machine covers 30 independent pairs, rejects a false model and respects its clock"
  let delayed : List WitnessClock.Row :=
    [(.move 1 none .right,.move 1 none .right,.move 1 none .right),(.halt false,.halt false,.halt false)]
  let w : List Bool := [true,false,true]
  let input := GAlgebra.Complexity.Tape.input (WitnessClock.input [[(2^96,false)]] (2^96) w)
  check (WitnessClock.simulate delayed 1 0 input == none && WitnessClock.simulate delayed 2 0 input == some false
    && WitnessClock.trial [[(2^96,false)]] (true::WitnessClock.machineCode delayed w) 2 == some []
    && (WitnessClock.parseMachine [true,true]).isNone)
    "serialized two-step machine: sparse names, exact halting time, trailing advice and truncated table"
  let f := ModelCode.pairFamily 2
  check (orders.all fun vs =>
    let order := vs.filter (· < 4)
    let w := ModelCode.pack f (fun _ => true) [] order
    let j := ModelCode.rank 8 w
    w == [true,true] && j > ModelCode.count 6 && (ModelCode.candidate f order j).isSome)
    "paired witnesses: all tested orders skip the whole zero branch of the weighted dictionary"
  let sparse : Formula := [[(2^96,true)],[(11,false),(2^96,false)]]
  check ((ModelCode.findModel sparse).any (fun xs => xs.contains (2^96) && !xs.contains 11) &&
    (List.range 512).all (fun j => WitnessClock.value (WitnessClock.bits j) == j))
    "original sparse variables recovered; binary ranks round-trip"

def checkDirections (small triples : List Formula) : IO Unit := do
  check ((small++triples).all fun f =>
    let result := Hamming.solve f
    result.isSome == truthTable f && result.all (fun xs => f.all (evalClause xs.contains)))
    "Hamming solver: 768 original formulas checked against independent truth and raw names"
  let units : Formula := (List.range 4).map (fun i => [(2^96+i,true)])
  check ((Hamming.ball units (variables units) 3 (fun _ => false)).isNone &&
    (Hamming.ball units (variables units) 4 (fun _ => false)).any (fun xs => xs == variables units) &&
    (Hamming.solve (units++[[]])).isNone)
    "radius boundary: exact four flips on sparse names and empty-clause rejection"
  check ([4,5,6,7].all fun b =>
    let table := Hamming.blockTable b
    table.length < 2^b && (words b).all (fun w => table.any (fun c => Hamming.wordDist w c ≤ b/4)))
    "greedy block covers independently cover every target for four nonzero radii cases"
  check ([2,3].all fun k =>
    let q := 2^k
    let table := Hamming.centers k
    table.length == 2*q && (words q).all (fun w =>
      table.any fun c => let d := Hamming.wordDist w c
                         2*d ≤ q && q ≤ (q-2*d)^2))
    "signed Walsh directions: every four-bit and eight-bit word has the predicted advantage"
  check ((words 5).all fun w => (Hamming.centers 3).any fun c =>
    let d := Hamming.wordDist w (c.take 5)
    2*d ≤ 5 && 5 ≤ (5-2*d)^2)
    "zero-weight padding preserves the original five-bit advantage"
  let tests : List Formula := [[],[[]],[[(17,true)]],[[(17,false)]],
    [[(3,false),(2^96,true)],[(3,true)]],[[(7,false)],[(7,true)]]]
  check (tests.all fun f => (variables f).all (fun v =>
    Direction.chooseBit Direction.fewestMisses f v == Direction.scoreBit f v))
    "raw Walsh minimization agrees with the two constant scores on small amplified inputs"
  let oracle := fun (g : Formula) (v : Nat) =>
    ((subsets (variables g)).find? (fun xs => g.all (evalClause xs.contains))).any (fun xs => xs.contains v)
  check (tests.all (fun f =>
    let result := Direction.recover oracle f
    result.isSome == truthTable f && result.all (fun xs => f.all (evalClause xs.contains))) &&
    !Direction.vote [3,7,11,15] ([3,11].contains) && Direction.vote [3,7,11,15] ([3,7,11].contains))
    "pinned recovery preserves feasibility, verifies the original clauses and resolves strict majorities"
  check (tests.all (fun f =>
    let g := Direction.guardedSource f
    let offset := 3+3*(f.length+2)
    let extend := fun (xs : List Nat) (i : Nat) =>
      if i=0 then false else if i<offset then true else xs.contains (i-offset)
    ((subsets (variables f)).any (fun xs => g.all (evalClause (extend xs)))) == truthTable f &&
    Direction.scoreBit g 0 && (Direction.recover Direction.scoreBit g).isNone) &&
    Direction.chooseBit Direction.fewestMisses (Direction.guardedSource []) 0)
    "arbitrary-source guard: both truth values preserved, score first bit wrong even on the empty yes source"

private def directMass (f : Formula) (p : List Literal) : Int :=
  Int.ofNat ((subsets (variables f)).filter (fun xs =>
    f.all (evalClause xs.contains) && p.all (fun l => xs.contains l.1 == l.2))).length

def checkAffineCounts (small triples : List Formula) : IO Unit := do
  check ((small++triples).all fun f =>
    let g := AffineCount.compile f
    let queries := [] :: (variables f).flatMap (fun v => [[(v,false)],[(v,true)],[(v,false),(v,true)]])
    queries.all fun p => AffineCount.count g p == directMass f p)
    "affine face counts: 768 raw formulas, both pivot values and contradictory pins"
  let sources : List Formula := [[],[[]],[[(2^96,true)],[(2^96,false)]],
    [[(2^96,false),(2^96,true)],[(13,true),(13,true)]],
    [[(3,false),(7,true),(8,false)],[(3,true),(7,false)]],
    [[(2,true),(3,false),(4,true)],[(2,true),(3,false),(4,true)]]]
  check (sources.all fun f =>
    let h := Direction.guardedSource f
    let g := AffineCount.compile h
    let result := Direction.recover AffineCount.choose h
    let expected := directMass f []
    g.clauses.length == (AffineCount.compile f).clauses.length &&
    AffineCount.count g [] == 4^(f.length+3)*expected && AffineCount.count g [(0,true)] == 0 &&
    result.isSome == decide (0 < expected) && result.all (fun xs => h.all (evalClause xs.contains)))
    "four-clause force blocks: no residual growth, exact multiplicities and the original pivot repaired"
  let frame := AffineCount.compile CubicLift.frame
  check (frame.clauses.length == 9 && AffineCount.count frame [] == 2 &&
    AffineCount.count frame [(0,true)] == 0 && AffineCount.count frame [(4,true)] == 1 &&
    (subsets (List.range 6)).filter (fun xs => CubicLift.frame.all (evalClause xs.contains)) == [[4],[3,5]])
    "nine distinct ternary supports: full affine projection and two original models"
  check (sources.all fun f =>
    let body := CubicLift.image f 1
    let g := AffineCount.compile body
    let cols := Polynomial.highTerms body
    let vs := variables body
    let rows := body.map (fun c => (c,Polynomial.coefficients vs cols c))
    let scopes := body.map (fun c => (c.map Prod.fst).mergeSort)
    let raw := subsets (variables f)
    let rs := CubicLift.rows f 1
    let ext := raw.any (fun xs => body.all (evalClause (CubicLift.extend rs xs.contains)))
    Polynomial.privateColumns cols.length rows && g.clauses.length == body.length &&
    scopes.eraseDups.length == body.length && scopes.all (fun t => t.eraseDups.length == 3) &&
    ext == truthTable f)
    "distinct-support reduction: private columns for six arbitrary sources including both outcomes"
  let sample := ((List.range 128).map fun k => (List.range 4).map (fun j =>
    ((k*7+j*11+j*k)%16, (k+3*j)%3 == 0)))
  check (sample.all fun rs =>
    let num := (List.range 16).filter fun i =>
      let x := Polynomial.bitsOf 4 (fun j => i.testBit j)
      AffineCount.linearOK 4 x rs
    AffineCount.gauss 4 rs == Int.ofNat num.length)
    "Gaussian cardinalities: 128 binary systems checked independently"
  let disjoint := fun (n : Nat) => (List.range n).map
    (fun i => [(3*i,true),(3*i+1,true),(3*i+2,true)])
  let seven := AffineCount.compile (disjoint 7)
  let eight := AffineCount.compile (disjoint 8)
  check (Bonferroni.partialFaces seven.names seven.clauses 1 seven.linear > 0 &&
    Bonferroni.partialFaces eight.names eight.clauses 1 eight.linear == 0 &&
    AffineCount.count eight [] == 7^8)
    "first moment boundary: seven independent faces certify, eight give zero with 7^8 models"
  check ((small.take 32 ++ triples.take 32).all fun f =>
    let vs := variables f
    let raw := subsets vs
    (List.range 6).all fun d =>
      let estimate := Bonferroni.partialFaces vs f d []
      let ref := (raw.map fun xs => Bonferroni.point d (Bonferroni.misses f xs.contains)).sum
      estimate == ref && (if d%2==0 then directMass f [] ≤ estimate else estimate ≤ directMass f []))
    "384 truncated counts agree with independent pointwise sums and sign bounds"

/-- Binomial moments of an edge, enumerated from its twenty original clauses. -/
private def edgeMoments (e a b : Bool) (degree : Nat) : List Int := Id.run do
  let cs := MomentCycle.edge 0 1 e
  let mut hist := Array.replicate 21 (0 : Nat)
  for bits in List.range 4096 do
    let x := fun v => if v=0 then a else if v=13 then b else bits.testBit (v-1)
    let fails := Bonferroni.misses cs x
    hist := hist.modify fails (· + 1)
  return (List.range (degree+1)).map (fun j => Int.ofNat <|
    ((List.range 21).map fun t => hist[t]! * Bonferroni.binom t j).sum)

private def convolution (p q : List Int) (degree : Nat) : List Int :=
  (List.range (degree+1)).map (fun j => ((List.range (j+1)).map
    fun k => p[k]! * q[j-k]!).sum)

private def cyclicMoment (n degree : Nat) (charged : Bool) (a b : List Int) : List Int :=
  let weights := (List.range (2^n)).map fun boundary =>
    (List.range n).foldl (fun acc i =>
      let error := (boundary.testBit i ^^ boundary.testBit ((i+1)%n)) ^^ (charged && i==0)
      convolution acc (if error then b else a) degree)
      (1 :: List.replicate degree 0)
  (List.range (degree+1)).map fun j => (weights.map fun w => w[j]!).sum

def checkMomentCycles : IO Unit := do
  let n := 4
  let a := edgeMoments false false false n
  let b := edgeMoments false false true n
  for e in [false,true] do
    for x in [false,true] do
      for y in [false,true] do
        checkSilent (edgeMoments e x y n == if (x ^^ y)==e then a else b)
  for len in [3,4] do
    let pos := cyclicMoment len len false a b
    let neg := cyclicMoment len len true a b
    checkSilent (pos.take len == neg.take len &&
      pos[len]! - neg[len]! == 2 * (-2048 : Int)^len)
  check true "raw cycle edge histograms: equal moments below cycle length, first differences at orders three and four"
  let charges := (List.range 5).flatMap fun k =>
    (List.range (2^(k+3))).map fun bits => (List.range (k+3)).map bits.testBit
  check (charges.all fun cs =>
    let body := MomentCycle.wheel cs
    MomentCycle.recognize body == some (cs.count true % 2 == 0) &&
      (MomentCycle.recognize (body.drop 1)).isNone)
    "cycle parity recovered from all 248 raw charge strings of lengths three through seven"
  let body := MomentCycle.wheel [false,false,true]
  let changed := body.set 2 []
  check ((MomentCycle.recognize changed).isNone &&
    (AffineCount.compile body).clauses.length == 60 && (variables body).length == 39)
    "cycle core retains all 60 faces on 39 names and rejects a malformed private block"

/-- Signed graph equations encoded with independent raw frames at every end of
every edge. Boundary names and private names deliberately use unrelated orders. -/
private def graphBody (n : Nat) (edges : List (Nat × Nat × Bool)) : Formula :=
  edges.zipIdx.flatMap fun ((i,j,e),k) => (MomentCycle.edge 0 1 e).map fun c =>
    c.map fun (v,b) => (if v=0 then i else if v=13 then j else n+12*k+v-1,b)

private def disguise (f : Formula) : Formula := f.reverse.map fun c =>
  c.reverse.map fun (v,b) => (2^80+7*v,b ^^ (v%3==1))

private def graphCheck (n : Nat) (es : List (Nat × Nat × Bool)) : Bool :=
  let f := disguise (graphBody n es)
  let g := WindowHull.refineCore f (WindowHull.windows f 6)
  let assignments := (List.range (2^n)).filter (fun w => es.all
    (fun (i,j,e) => (w.testBit i ^^ w.testBit j) == e))
  g.clauses.isEmpty && WindowCount.count g [] == Int.ofNat (assignments.length * 4^es.length)

def checkWindowHulls (small triples : List Formula) : IO Unit := do
  check ((small ++ triples).all fun f =>
    let g := WindowHull.refineCore f (WindowHull.windows f 6)
    let cases := [[]] ++ ((variables f).flatMap (fun v => [[(v,false)],[(v,true)],[(v,true),(v,false)]]))
    cases.all fun p => WindowCount.count g p == directMass f p)
    "affine windows and projected counts: 768 original formulas with both pin values and contradictions"
  let words := WindowHull.table [0,1,2] [0,1] [] [(5,false),(6,true)]
  check (words == [[false,true],[true,false]])
    "the affine projection uses an outside coordinate even when no original clause lies inside the window"
  let tree := [(0,1,true),(0,2,true),(0,3,false)]
  let chord := tree ++ [(1,2,false),(2,3,true)]
  let separate := [(0,1,false),(1,2,false),(2,0,false),(3,4,true)]
  check (graphCheck 4 tree && graphCheck 4 chord && graphCheck 4 (tree ++ [(1,2,true)]) &&
    graphCheck 5 separate && graphCheck 5 [(0,1,false),(1,2,true),(2,0,false),(3,4,true)])
    "renamed signed graphs: trees, chords, disconnected components, and inconsistent cycles read without a shape parser"
  let cs := (List.range 6).flatMap fun i => (List.range i).flatMap fun j =>
    (List.range j).map fun k => [(i,true),(j,true),(k,true)]
  let free := (List.range 64).map fun v => [(v+6,true),(v+6,false)]
  let g := WindowHull.refineCore (cs++free) (WindowHull.windows (cs++free) 3)
  check (g.names.length == 70 && g.clauses.length == 20 &&
    WindowCount.kernelSize g.names (variables g.clauses) g.linear == (2 : Int)^64 &&
    WindowCount.count g [] == 22*(2 : Int)^64)
    "twenty residual faces on seventy names reduce to six observed bits with 22 times 2^64 models"
  let bad := WindowObstruction.steiner.take 139
  let good := bad.map fun c => c.map fun (v,_) => (v,true)
  check (WindowHull.read? bad 6 == none && WindowHull.read? good 6 == none &&
    good.all (evalClause (fun _ => true)) &&
    (WindowObstruction.steiner.take 138).all (evalClause (fun v => (390085576 : Nat).testBit v)) &&
    WindowObstruction.replay 31 bad)
    "139 Steiner clauses: both signs remain unresolved by windows; a verified finite refutation separates the negative input"

private def pairCount (q : Nat) (rs : List AffineJoin.Row) : Nat :=
  ((List.range (4^q)).filter fun w =>
    (List.range q).all (fun i => w.testBit (2*i) || w.testBit (2*i+1)) &&
    rs.all (fun (m,b) => ((List.range (2*q)).countP (fun i => w.testBit i && m.testBit i))%2 == b.toNat)).length

private def fourForms (p d : Syndrome.PairForm) : List Syndrome.PairForm :=
  [p,Syndrome.pairPlus p d,Syndrome.pairPlus p (Syndrome.omegaForm d),
    Syndrome.pairPlus (Syndrome.pairPlus p d) (Syndrome.omegaForm d)]

def checkSyndromes (small triples : List Formula) : IO Unit := do
  let raw := (small++triples).filter (fun f => f.length ≤ 2)
  check (raw.length == 83 && raw.all (fun f =>
    let expected := truthTable f
    Syndrome.solve f == expected && Syndrome.repairedSolve f == expected && Syndrome.fusedSolve f == expected) &&
    Syndrome.fusedSolve [[(2^82+5,true)],[(7,false),(2^82+5,false)]] &&
    !(Syndrome.fusedSolve [[(2^82+5,true)],[(2^82+5,false)]]))
    "global syndrome: 83 raw formulas and sparse names, both signs checked against truth"
  let spectral := (List.range 4).all fun q => (List.range 96).all fun salt =>
    let rs := (List.range (salt%5)).map fun i =>
      (((salt+13)*(i+3)^2+7*i)%(4^q),salt.testBit i)
    let expected := pairCount q rs
    let compressed := Syndrome.fusion? q rs
    Syndrome.walk q rs == (expected:Int) &&
      Syndrome.numerator q rs 0 false == (2:Int)^rs.length*(expected:Int) &&
      compressed.all (· == decide (0<expected))
  check spectral "384 signed systems: syndrome walk, character sum and every compressed verdict match direct counting"
  let q := 40
  let chain := (List.range q).map fun i => Syndrome.fromColumns (q+1) (2^i) (2^(i+1))
  let reduced := Syndrome.fuse (q+1) chain.length chain
  let hole := 2^q-2
  check (reduced.length == 1 && (reduced.head?).any (fun p => p.hole == some hole) &&
    Syndrome.direct? (q+1) reduced hole == some false &&
    (List.range (q+1)).all (fun i => Syndrome.direct? (q+1) reduced (hole ^^^ 2^i) == some true))
    "forty overlapping planes: one missing 41-bit syndrome and every one-bit neighbor is reachable"
  let cs : List Syndrome.PairForm := [((1,false),(0,false)),((1,true),(0,false))]
  let lifted := (fourForms cs[0]! ((2,false),(4,false)) ++
    fourForms cs[1]! ((8,false),(16,false))).reverse.rotateLeft 3
  let yes := (fourForms cs[0]! ((2,false),(4,false))).reverse
  let checkLine (n : Nat) (fs : List Syndrome.PairForm) (truth : Bool) (limit : Nat) :=
    let fix := Syndrome.repair n fs
    let table := Syndrome.checksWith n fix.equations fix.pairs
    !fix.equations.isEmpty && fix.pairs.length ≤ limit &&
      decide (0 < Syndrome.numerator fix.pairs.length table 0 false) == truth &&
      (List.range (2^n)).all (fun i =>
        let x := Polynomial.bitsOf n i.testBit
        fs.all (Syndrome.liveForm x) ==
        (AffineCount.linearOK n x fix.equations && fix.pairs.all (Syndrome.liveForm x)))
  check (checkLine 5 lifted false 2 && checkLine 3 yes true 1)
    "four-point repair finds hidden zero slopes on reordered yes and no instances"
  let zero : Syndrome.PairForm := ((0,false),(0,false))
  let one : Syndrome.PairForm := ((0,true),(0,false))
  let hidden := [zero,one].map fun p =>
    let fs := Syndrome.hide Syndrome.port23 0 [p]
    let rs := Syndrome.checks 138 fs
    let dirs := (Syndrome.columns fs.length rs).flatMap fun (a,b) => [a,b,a ^^^ b]
    (fs.length,rs.length,(Syndrome.locks fs).isEmpty,dirs.length == dirs.eraseDups.length && !dirs.contains 0)
  check (hidden == [(213,294,true,true),(213,294,true,true)])
    "23-vertex port: both endpoints have 213 pairs, 294 parity checks and pairwise disjoint planes"
  let dense (f : Formula) :=
    let src := Syndrome.sourceRows f
    let n := (Syndrome.names src).length
    let ps := Syndrome.forms src
    let rs := Syndrome.checks (n+src.length) ps
    let minThree := (variables f).all fun v => 3 ≤ f.countP (fun c => (c.map Prod.fst).contains v)
    (n,src.length,rs.length,minThree,(Syndrome.locks ps).isEmpty)
  let hard := WindowObstruction.steiner.take 139
  let planted := hard.map fun c => c.map fun l => (l.1,true)
  let smallCore := Syndrome.occurrenceBlock 0
  let src := Syndrome.sourceRows smallCore
  let checks := Syndrome.checks ((Syndrome.names src).length+src.length) (Syndrome.forms src)
  check (dense hard == (31,139,386,true,true) && dense planted == dense hard &&
    dense smallCore == (4,4,8,true,true) && (Syndrome.fusion? 8 checks).isNone &&
    Syndrome.fusedSolve smallCore)
    "raw source obstruction: both 139-row signs leave 386 independent checks; the four-row control takes the fallback"

private def prismEdges (s : Nat) : List (Nat × Nat) :=
  (List.range s).flatMap fun i => [(i,(i+1)%s),(s+i,s+(i+1)%s),(i,s+i)]

private def blockedEdges : List (Nat × Nat) :=
  (List.range 3).flatMap fun i =>
    let b := 1+5*i
    [(0,b+4),(b,b+4),(b+4,b+1),(b,b+2),(b,b+3),(b+1,b+2),(b+1,b+3),(b+2,b+3)]

private def incident (n : Nat) (es : List (Nat × Nat)) : List (List Nat) :=
  (List.range n).map fun i => (es.zipIdx.filter fun (edge,_) => edge.1 == i || edge.2 == i).map Prod.snd

private def gatedGraph (rows : List (List Nat)) : Formula :=
  let gate := rows.flatten.foldl max 0 + 1
  (ParityFrame.exactRows rows).flatMap fun c =>
    match c with
    | [a,b] => [[a,(gate,true),b],[(gate,false),b,a]]
    | _ => [c]

private def brutePairs : Nat → List Nat → ParityFrame.Graph → Bool
  | 0, rest, _ => rest.isEmpty
  | _+1, [], _ => true
  | fuel+1, i::rest, g =>
    rest.any fun j => g[i]!.contains j && brutePairs fuel (rest.erase j) g

private def mulByte (x y : Nat) : Nat := Id.run do
  let mut v := x
  let mut z := 0
  for i in [:8] do
    if y.testBit i then z := z ^^^ v
    v := (v*2)%256 ^^^ (if v.testBit 7 then 27 else 0)
  return z

def checkParityFrames (small triples : List Formula) : IO Unit := do
  let raw := (small++triples).filter fun f => f.length ≤ 2
  check (raw.length == 83 && raw.all fun f => ParityFrame.solve f == truthTable f)
    "parent parity solver: 83 raw formulas agree with direct truth"
  let spinInputs := [[] , [[]], [[], []]] ++ raw
  check (spinInputs.all fun f =>
    let rows := Syndrome.sourceRows f
    (subsets (0 :: variables f).eraseDups).all fun ones =>
      let x := ones.contains
      let minimum := 2*rows.length + 2*f.countP (fun c => !(evalClause x c))
      ParityFrame.energy x rows (ParityFrame.bestBits x rows) == minimum &&
        (words rows.length).all (fun ts => decide (minimum ≤ ParityFrame.energy x rows ts)))
    "signed spin minima: 86 raw formulas, every original and private assignment"
  check ((List.range 4).all fun q => (List.range 96).all fun salt =>
    let rs := (List.range (salt%5)).map fun i =>
      (((salt+13)*(i+3)^2+7*i)%(4^q),salt.testBit i)
    ParityFrame.readSyndrome q rs == decide (pairCount q rs > 0))
    "384 terminal signs agree with independent counting after affine parity matching"
  let checkGraphs (n : Nat) :=
    let edges := (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)
    (List.range (2^edges.length)).all fun mask =>
      let g := ParityFrame.graph (incident n ((edges.zipIdx.filter (fun (_,i) => mask.testBit i)).map Prod.fst))
      ParityFrame.hasPerfect g == brutePairs n (List.range n) g
  check ((List.range 7).all checkGraphs)
    "33868 simple graphs through six vertices: blossom and direct pairing agree"
  for (es,truth) in [(prismEdges 8,true),(blockedEdges,false)] do
    let rows := incident 16 es
    let f := (gatedGraph rows).reverse
    let parent := ParityFrame.writeBack f
    let read := ParityFrame.matchingRows? parent
    let (_,rs) := ParityFrame.rawChecks f
    check (f.length == 112 && (f.flatMap (List.map Prod.fst)).eraseDups.length == 25 &&
      parent.length == 64 && read.isSome && rs.length == 311 && ParityFrame.solve f == truth)
      s!"112 gated ternary clauses, 311 raw checks: polynomial parent matching returns {truth}"
  let spread := (List.range 32).flatMap fun t => (List.range 4).map fun i =>
    let a := 2^(2*i)
    let b := 2*a
    (a+256*mulByte t a,b+256*mulByte t b)
  let dirs := spread.flatMap fun (a,b) => [a,b,a ^^^ b]
  check (spread.length == 128 && dirs.eraseDups.length == 384 &&
    ParityFrame.spanningSupport 16 spread && ParityFrame.spanningSupport 16 spread.reverse &&
    !(ParityFrame.spanningSupport 17 spread))
    "128 disjoint planes span sixteen checks in batches; an extra uncovered bit is rejected"
  let fano : List (Nat × Nat) := [(1,2),(1,4),(1,6)]
  let fs := fano.map fun (a,b) => [a,b,a ^^^ b]
  let fallback := ParityFrame.neutralChart fano
  check ((ParityFrame.coordinateChart? 3 fs).isNone && (fs.flatten.eraseDups.length == 7) &&
    (List.range 8).all (fun target =>
      let oracle := ([1,2,3] : List Nat).any (fun a => ([1,4,5] : List Nat).any (fun b =>
        ([1,6,7] : List Nat).any (fun c => (a ^^^ b ^^^ c) == target)))
      ParityFrame.readProfile fallback (ParityFrame.profile 3 target fallback) == oracle))
    "seven Fano directions: affine parity fibers recover all eight target verdicts"

private def exactCurvature (f : Formula) (phase : Nat) : Bool :=
  let count (y : Nat) := f.countP (fun c => !(evalClause (fun v => (y ^^^ phase).testBit v) c))
  (List.range 3).all fun j => (List.range j).all fun i =>
    (List.range 8).all fun base => base.testBit i || base.testBit j ||
      decide (count base + count (base+2^i+2^j) ≤ count (base+2^i) + count (base+2^j))

private def localCutRows (h a b : Nat) (phase : Bool) : Formula :=
  let names := [h,a,b]
  let parity := (List.range 8).filterMap fun w =>
    if (w.testBit 0 ^^ w.testBit 1 ^^ w.testBit 2) then
      some (names.zipIdx.map fun (v,i) => (v,!w.testBit i))
    else none
  let order : Formula := [[(h,false),(a,true)],[(h,false),(b,true)],[(a,false),(b,true)]]
  CutEnergy.switched (fun v => v==b && phase) (parity++order)

private def hasTransversal : List (List Nat) → List Nat → Bool
  | [], _ => true
  | r::rs, available => available.any fun v => r.contains v && hasTransversal rs (available.erase v)

def checkCutParents (small triples : List Formula) : IO Unit := do
  check ((small++triples).all (fun f => CutEnergy.solve f == truthTable f))
    "cut parent solver: 768 original formulas agree with direct witnesses"
  check (triples.all fun f =>
    let weighted := CutEnergy.unitWeights f
    let oracle := (List.range 8).any (exactCurvature f)
    let profile := CutEnergy.profile? weighted
    profile.isSome == oracle &&
      (profile.all (fun p =>
        let costs := (List.range 8).map (fun m => f.countP fun c => !(evalClause m.testBit c))
        p.minimum == (costs.min?.getD 0 : Int) &&
          (List.range 8).all (fun m => (CutEnergy.exportClauses p).all (evalClause m.testBit) ==
            f.all (evalClause m.testBit)))))
    "256 truth functions: switch recognition, minimum loss and every projected model agree"
  check ((List.range 160).all fun seed =>
    let n := 2+seed%5
    let scale := if seed%7==0 then 2^85 else 1
    let g := ((List.range n).map (fun i => ((List.range n).map (fun j =>
      if i==j then 0 else scale*((seed*11+3*i+7*j+i*j*(seed+1))%9))).toArray)).toArray
    let candidates := (List.range (2^n)).filter (fun s => s.testBit 0 && !s.testBit 1)
    let capacity (s : Nat) := (List.range n).foldl (fun total i => total +
      (if s.testBit i then ((List.range n).filter (fun j => !s.testBit j)).foldl
        (fun a j => a+g[i]![j]!) 0 else 0)) 0
    let optimum := (candidates.map capacity).min?.getD 0
    (CutEnergy.maximumFlow? g).any (fun answer => answer.value==optimum && candidates.all (fun s =>
      let closed := (List.range n).all (fun i => !s.testBit i || (List.range n).all
        (fun j => s.testBit j || answer.residual[i]![j]! == 0))
      closed == (capacity s == optimum))))
    "160 capacitated networks: maximum flow and every minimum cut agree with enumeration"
  let sparse := 2^95+17
  let f := localCutRows sparse (sparse+10) (sparse+100) true
  let weighted := CutEnergy.profile? (CutEnergy.binaryWeights f)
  check ((CutEnergy.profile? (CutEnergy.unitWeights f)).isNone && weighted.isSome &&
    (weighted.all fun p => (subsets (variables f)).all (fun ones =>
      (CutEnergy.exportClauses p).all (evalClause ones.contains) == f.all (evalClause ones.contains))))
    "binary reweighting repairs a mixed curvature on 96-bit names without losing an assignment"
  let tail : Clause := [(1,true),(2,false),(3,true)]
  let projected := CutEnergy.applyWeights? (f++[tail]) (((CutEnergy.binaryWeights f).map Prod.snd)++[0])
  check (projected.any fun rows => rows.contains tail && (subsets (variables (f++[tail]))).all
    (fun ones => rows.all (evalClause ones.contains) == (f++[tail]).all (evalClause ones.contains)))
    "a zero-weight ternary row survives projection on all 64 original assignments"
  for odd in [false,true] do
    let cycle := (List.range 12).flatMap fun i => localCutRows (100+i) i ((i+1)%12) (odd && i==0)
    let remainder := CutEnergy.reduceBundles cycle
    check (cycle.length==84 && (remainder.all fun c => c.length≤2) &&
      (CutEnergy.binaryClosure remainder).any List.isEmpty == odd && CutEnergy.solve cycle == !odd)
      s!"twelve overlapping cut bundles preserve the signed cycle, contradiction={odd}"
  check ((List.range 512).all fun seed =>
    let board := (List.range 3).map fun i => (List.range 3).filter fun v => seed.testBit (3*i+v)
    let input := board.map fun r => r.map fun v => (v,(seed+v).testBit 0)
    let fix := CutEnergy.matchingFix input
    let allNames := variables input
    let valid := (subsets allNames).filter fun u =>
      hasTransversal (board.filter fun row => row.any u.contains) u
    CutEnergy.accepted fix input && allNames.all (fun v =>
      fix.names.contains v == valid.any (fun u => u.contains v)))
    "512 incidence boards: matching fixes exactly the largest admissible variable set"
  let pinned : Formula := [[(0,true)],[(0,false)]]
  let planted := CutEnergy.padded pinned
  let fixing := CutEnergy.fromAssignment planted (CutEnergy.plurality planted)
  check (fixing.names.length==14 && CutEnergy.accepted fixing planted &&
    (CutEnergy.peel planted fixing).length==2 && !CutEnergy.solve planted)
    "mixed-sign private spins are recovered by the source vote on a refuted parent"
  let sample := CutEnergy.balancedImage [[(0,true),(1,true),(2,true)]]
  let (q,rs) := ParityFrame.rawChecks sample
  let cols := Syndrome.columns q rs
  let chart := ParityFrame.neutralChart cols
  let free := (ParityFrame.profile rs.length (Syndrome.pack Prod.snd rs) chart).free.length
  check (sample.length==106 && (variables sample).length==45 && CutEnergy.pairPrivate sample &&
    CutEnergy.residual sample == sample && rs.length==273 && free==45 &&
    (ParityFrame.coordinateChart? rs.length (cols.map fun (a,b) => [a,b,a ^^^ b])).isNone)
    "106 raw ternary clauses: 273 independent checks leave exactly 45 free matching bits"
  for polarity in [false,true] do
    let base := WindowObstruction.steiner.take 139
    let source := if polarity then base.map (fun c => c.map fun l => (l.1,true)) else base
    let hard := CutEnergy.balancedImage source
    check (hard.length==1224 && (variables hard).length==465 && CutEnergy.pairPrivate hard &&
      CutEnergy.denseIncidence hard && CutEnergy.residual hard == hard)
      s!"1224 raw rows retain all 465 names after source repairs, positive control={polarity}"

private def reachesWithin (edges : List (Nat × Nat)) (set : List Nat) : Bool := Id.run do
  let some first := set.head? | return true
  let mut seen := [first]
  for _ in [:set.length] do
    seen := set.filter fun v => seen.contains v || seen.any fun w =>
      edges.contains (min v w,max v w)
  return seen.length==set.length

private def verifyBlocks (mask : Nat) := Id.run do
  let names := List.range 5
  let possible := names.flatMap fun a => (names.filter fun b => a<b).map fun b => (a,b)
  let edges := possible.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
  let graph : Formula := (edges.map (fun (a,b) => [(a,false),(b,true)])) ++
    names.map (fun v => [(v,true)])
  let connected := (subsets names).filter fun vs => vs.length≥2 && reachesWithin edges vs &&
    vs.all (fun v => reachesWithin edges (vs.erase v))
  let maximal := connected.filter fun vs => !connected.any (fun other =>
    vs.length<other.length && vs.all other.contains)
  let sets := (Boundary.blocks graph).map (fun bag => (bag.port::bag.privateNames).mergeSort)
  return sets.length==maximal.length && maximal.all (fun vs => sets.contains vs.mergeSort)

def checkBoundary (small triples : List Formula) : IO Unit := do
  check ((small++triples).all (fun f => Boundary.solve f == truthTable f))
    "boundary solver: 768 original formulas agree with direct truth at both endpoints"
  check ((List.range 1024).all verifyBlocks)
    "1024 labelled graphs: DFS blocks agree with all vertex deletion tests"
  let edges : Formula := [[(1,false),(10,true)],[(1,true),(10,false)],
    [(10,false),(2,true)],[(10,true),(2,false)],[(1,true),(2,true),(70,true)]]
  check ((Boundary.transfer? 4 edges [10]).any (fun rows =>
    (subsets [1,2,70]).all fun outer =>
      rows.all (evalClause outer.contains) == [false,true].any (fun b =>
        edges.all (evalClause (fun v => if v==10 then b else outer.contains v)))))
    "two shared names: every visible assignment agrees with the original extension query"
  for truth in [true,false] do
    let seed := WindowObstruction.steiner.take 139
    let source := if truth then seed.map (fun c => c.map (fun l => (l.1,true))) else seed
    let raw := CutEnergy.balancedImage source
    let f := if truth then raw else (CutEnergy.rename raw (fun v => 2^94 + 5*v)).reverse.map List.reverse
    let bags := Boundary.blocks f
    let remainder := Boundary.residual f
    check (bags.length==32 && (bags.countP (fun b => b.privateNames.length==14))==31 &&
      (bags.countP (fun b => b.privateNames.length==30))==1 &&
      Boundary.units? remainder == some truth && Boundary.solve f == truth)
      s!"1224 raw clauses: 31 private blocks and the 31-name core decide the original endpoint={truth}"
    let hard := Boundary.coupled source
    let locked := Boundary.blocks hard
    check (hard.length == 1255 && (variables hard).length == 465 && CutEnergy.pairPrivate hard &&
      locked.length == 1 && locked.head?.any (fun b => b.privateNames.length == 464) &&
      Boundary.budget hard < 464 && Boundary.residual hard == hard)
      s!"1255 raw clauses: a single biconnected block outlives the paid boundary algorithm, endpoint={truth}"
    let joined := if truth then hard else
      (CutEnergy.rename hard (fun v => 2^94+5*v)).reverse.map List.reverse
    let scopes := ScopedFixing.scopes joined
    let stripped := ScopedFixing.sweep scopes joined
    check (scopes.length==124 && (scopes.map List.length).eraseDups == [15,17] &&
      stripped.length == (if truth then 0 else 139) &&
      (variables stripped).length == (if truth then 0 else 31) &&
      ScopedFixing.finish? (Boundary.budget joined) (Boundary.residual stripped) == some truth)
      s!"1255 raw clauses: certified local fixings and the paid core give the original answer {truth}"

private def allFixings : List Nat → List CutEnergy.Fixing
  | [] => [⟨[],[]⟩]
  | v::rest => (allFixings rest).flatMap fun g =>
      [g,⟨v::g.names,g.ones⟩,⟨v::g.names,v::g.ones⟩]

def checkScoped (small triples : List Formula) : IO Unit := do
  let samples := small++triples
  check (samples.all fun f => ScopedFixing.solve f == truthTable f)
    "768 source formulas agree with the total scoped solver"
  check (samples.all fun f => (subsets (variables f)).all fun u =>
    let feasible := (allFixings u).filter (fun g => CutEnergy.accepted g f)
    let found := ScopedFixing.greatest f u
    CutEnergy.accepted found f && u.all (fun v => found.names.contains v ==
      feasible.any (fun g => g.names.contains v)))
    "all scopes of 768 formulas: greatest support agrees with independent ternary enumeration"
  let v := 2^91+13
  for f in ([[],[[]],[[(v,true)]],[[(v,true)],[(v,false)]]] : List Formula) do
    let g := FixingSupport.image f
    let names := FixingSupport.coordinates f
    let nonempty := (allFixings names).filter (fun a => !a.names.isEmpty && CutEnergy.accepted a g)
    check (((!nonempty.isEmpty)==truthTable f) && nonempty.all (fun a => a.names.length==names.length))
      s!"finite certificates on {names.length} physical names recover the unmodified source, answer {truthTable f}"
  for truth in [true,false] do
    let positive : Formula := (List.range 24).map (fun v => [(v,true)])
    let source := if truth then positive else [(0,false)]::positive
    let locked := FixingSupport.image source
    let n := (variables locked).length
    let bags := Boundary.blocks locked
    check (n==72 && bags.length==1 && bags.head?.any (fun b => b.privateNames.length+1==n) &&
      Boundary.budget locked+1<n && ScopedFixing.residual locked==locked &&
      (ScopedFixing.decide? locked).isNone)
      s!"72 physical names: the joined locked source survives the entire paid front end, endpoint={truth}"

def checkImplications (small triples : List Formula) : IO Unit := do
  let samples := small++triples
  check (samples.all fun f =>
    let c := ImplicationQuotient.chart f
    (subsets (variables f)).all fun ones =>
      let x := ones.contains
      let lifted := fun v => ImplicationQuotient.read x (ImplicationQuotient.replacement c v)
      let fixed := (variables f).all fun v => lifted v==x v
      let reduced := (ImplicationQuotient.substitute c f).all (evalClause x)
      reduced == f.all (evalClause lifted) && f.all (evalClause x) == (fixed && reduced))
    "all assignments of 768 formulas preserve and lift the signed substitutions"
  check (samples.all fun f => ImplicationQuotient.solve (FixingSupport.image f) == truthTable f)
    "signed quotient solver recovers both endpoints on all 768 images"
  for truth in [true,false] do
    let seed := CutEnergy.rename (WindowObstruction.steiner.take 139) (fun v => v-1)
    let source := if truth then seed.map (fun c => c.map (fun l => (l.1,true))) else seed
    let raw := FixingSupport.image source
    let f := (CutEnergy.rename raw (fun v => 2^103+103*(100-v))).reverse.map List.reverse
    let first := ImplicationQuotient.stage (ImplicationQuotient.clean f)
    let second := ImplicationQuotient.stage first
    check (raw.length==383 && (variables f).length==93 && (variables first).length==62 &&
      (variables second).length==31 && second.length==139 && ImplicationQuotient.reduce f == second &&
      ImplicationQuotient.decide? f == some truth)
      s!"383 raw clauses: two signed quotients recover 139 clauses on 31 names and the paid verdict {truth}"

def checkTranslations (small triples : List Formula) : IO Unit := do
  let samples := small++triples
  check (samples.all fun f =>
    let c := TranslationQuotient.canonical f
    let ns := (variables c).mergeSort
    let gens := (TranslationQuotient.generators ns c).map Prod.snd
    let span := (subsets gens).map (List.foldl Nat.xor 0)
    (List.range (2^ns.length)).all (fun d =>
      span.contains d == TranslationQuotient.verifies (TranslationQuotient.toggle ns d) c))
    "768 formulas: Gaussian generators span exactly the verified translations"
  check (samples.all fun f =>
    let x := PrivateResolution.contract f
    truthTable x == truthTable f && TranslationQuotient.solve f == truthTable f &&
      (variables f).all fun v =>
        (PrivateResolution.step? v f).all fun g =>
          (subsets (variables f)).all fun ones =>
            g.all (evalClause ones.contains) == [false,true].any (fun b =>
              f.all (evalClause (PrivateResolution.pin ones.contains v b))))
    "all external assignments of 768 formulas recover the private resolution query and the final verdict"
  let clause : Clause := [(1004,false),(13,true),(6,true)]
  let allRows := [false,true].flatMap (fun a => [false,true].flatMap (fun b =>
    [false,true].map (fun c => [(1004,a),(13,b),(6,c)])))
  for truth in [true,false] do
    let src := if truth then [clause] else allRows
    let raw := ParityShares.encoded src
    let table := (variables raw).mergeSort
    let n := table.length
    let ren (v : Nat) := 2^105+101*(n-table.idxOf v)
    let f := (CutEnergy.rename raw ren).reverse.map List.reverse
    let wide := PrivateResolution.contract f
    let g := TranslationQuotient.quotient wide
    check (raw.length==448*src.length && (variables f).length==9+384*src.length &&
      f.all (fun row => row.length==3 && (row.map Prod.fst).eraseDups.length==3) &&
      wide.length==64*src.length && wide.all (fun row => row.length==9) &&
      (variables wide).length==9 && g.length==1 && (variables g).length==(if truth then 3 else 0) &&
      ScopedFixing.finish? (Boundary.budget f) g == some truth)
      s!"private chains and translations: {raw.length} sparse ternary clauses reduce to one row, paid verdict {truth}"
  for truth in [true,false] do
    let base := WindowObstruction.steiner.take 139
    let src := if truth then base.map (fun c => c.map (fun l => (l.1,true))) else base
    let raw := RigidParity.image src
    let canonical := TranslationQuotient.canonical raw
    let ns := (variables canonical).mergeSort
    let blocks := Boundary.blocks canonical
    check (raw.length==418 && ns.length==124 && (TranslationQuotient.generators ns canonical).isEmpty &&
      ImplicationQuotient.reduce raw == raw && PrivateResolution.contract raw == raw &&
      blocks.length==1 && TranslationQuotient.residual raw == canonical &&
      (TranslationQuotient.decide? raw).isNone)
      s!"418 raw clauses: all 124 names survive the combined paid program, source answer {truth}"

def checkAffineFibres (small ternary : List Formula) : IO Unit := do
  let tests := small++ternary
  check (tests.all fun f => AffineTransversal.decide? f == some (truthTable f))
    "768 raw signed formulas: certified affine sections and the paid original decision both agree"
  let constrained : AffineFibre.Mixed := ⟨[([0,1],false)],[[(0,true)],[(1,false)]]⟩
  check ((AffineFibre.cut? constrained [(0,true)]).isNone)
    "pin proposal rejected: fixing a correlated bit would erase an external affine fibre"
  for cyclic in [false,true] do
    for truth in [false,true] do
      let src := if truth then WindowObstruction.steiner.take 138 ++ [[(13,false),(23,false),(26,false)]]
        else WindowObstruction.steiner.take 139
      let source := CutEnergy.rename src RigidParity.dataBit
      let raw := if cyclic then source ++ (List.range 31).flatMap (fun j =>
        let v := j+1
        let w := (j+1)%31+1
        RigidParity.packet (RigidParity.dataBit v) (RigidParity.rBit v) (RigidParity.sBit v) ++
        RigidParity.packet (RigidParity.sBit v) (RigidParity.rBit w) (RigidParity.tBit v) ++
        [[(RigidParity.rBit v,true),(RigidParity.rBit w,false),(RigidParity.dataBit v,true)]])
        else RigidParity.image src
      let name := fun j => 2^117+349*j
      let twist := fun c : Clause => c.reverse.map (fun (v,s) => (name v,s ^^ (v%7<3)))
      let f := raw.reverse.map twist
      let expected := TranslationQuotient.canonical (source.map twist)
      let some view := AffineTransversal.view? f | throw (IO.userError "affine section rejected")
      check (view.linear.isEmpty && view.clauses.length==139 && (variables view.clauses).length==31 &&
        view.clauses.all expected.contains && view.finish? (Boundary.budget f)==some truth)
        s!"418 raw rows: signed transversal recovers the 139 original rows, cyclic={cyclic}, verdict={truth}"
  let depth := 48
  let steps := (List.range depth).flatMap (fun i => [[0,1],[2^(2*i+1)]])
  let parity := 2^(2*depth+1)-2
  for off in [false,true] do
    let t := if off then parity+1 else parity
    check (AffineCascade.decide 1 [(1,true)] steps [t] == off)
      s!"96 triangular stages with 2^48 reachable points: signed affine pullback gives {off}"
  let deferred := tests.filter (fun f => (BooleanPullback.paid? f).isNone)
  let negUnits : Formula := [[(0,false)],[(1,false)]]
  check (tests.all (fun f => BooleanPullback.solve f==truthTable f &&
    !(BooleanPullback.paid? f).any (· != truthTable f)) &&
    deferred==[negUnits,[]::negUnits] && deferred.all (fun f => BooleanPullback.combined? f==some (truthTable f)))
    "768 actual CNFs: joint polynomial pullback agrees, 766 direct budget answers and two verified deferrals"
  let branches : List BooleanPullback.Stage := [(1,[[],[0]]),(2,[[],[2]])]
  check (!BooleanPullback.decide branches [[[4]],[[0,2]]] &&
    BooleanPullback.decide branches [[[4]],[[2]]])
    "two joint terminal clauses: the missing reachable point is excluded"
  let independentPairs := (List.range 4).map (fun i => [(2*i,true),(2*i+1,true)])
  check ((BooleanPullback.products (BooleanPullback.rawRows independentPairs)).length==16 &&
    (BooleanPullback.paid? independentPairs).isNone && AffineTransversal.decide? independentPairs==some true)
    "four disjoint terminal pairs: 16 independent products exceed the raw cap and matching decides the source"
  let guarded := fun n => (List.range n).flatMap (fun i => [1,2].map
    (fun d => [(0,true),(i+1,true),((i+d)%n+1,false)]))
  let smallRing := guarded 5
  let bigRing := guarded 48
  check ((BooleanPullback.products (BooleanPullback.rawRows smallRing)).length==34 &&
    (BooleanPullback.paid? smallRing).isNone && (AffineTransversal.decide? bigRing).isNone &&
    WitnessSpan.decide? bigRing==some true)
    "connected guard: rank 34 on six names, a single certified cut handles the 49-name source"

def chartGate (n : Nat) (odd : Bool) : Formula := Id.run do
  let x := fun i => 3+3*i
  let mut laws := (List.range n).flatMap (fun i =>
    xorScope (x i) (x i+1) 1 false ++ xorScope (x i) (x i+2) 2 false)
  let mut acc := x 0
  for i in [:n-2] do
    let aux := 3+3*n+i
    laws := laws ++ xorScope acc (x (i+1)) aux false
    acc := aux
  let last := x (n-1)
  laws := laws ++ (if odd then [[(acc,true),(last,true)],[(acc,false),(last,false)]]
    else [[(acc,true),(last,false)],[(acc,false),(last,true)]])
  return laws ++ [true,false].flatMap (fun g => [true,false].flatMap (fun h =>
    (List.range n).map (fun i => Id.run do
      let b := g && h
      return [(x i,!b),(x i+1,!(b ^^ g)),(x i+2,!(b ^^ h))])))

def checkSix (examples : List Formula) : IO Unit := do
  let tags : List SixTypes.Kind := [.one,.two,.threeA,.threeB,.fourA,.fourB]
  for f in examples do
    let truth := truthTable f
    for d in [none,some truth] do
      let typ := SixTypes.rawKind f d
      checkSilent (tags.filter (SixTypes.target f d) == [typ] && typ.accepts == truth)
  IO.println s!"{examples.length} small CNFs: scalar boundary fields pick exactly one of six original types"
  for odd in [false,true] do
    let f := chartGate 16 odd
    let old := WitnessSpan.decide? f
    check (old.isNone && (SixTypes.front f (fun _ => old)).isNone)
      s!"frozen method genuinely defers the 64-name parity source, odd={odd}"
    let c := AffineCount.compile f
    let faces := FibreDirections.sourceFaces f
    let dirs := FibreDirections.chart? c.names.length c.linear faces 2 []
    check ((FibreDirections.chart? c.names.length c.linear faces 1 []).isNone &&
       dirs.any (fun vs => vs.length==2) && FibreDirections.decide? 2 f==some (!odd) &&
       FibreDirections.repair? 2 (fun _ => old) f==some (if odd then .fourB else .threeB))
      s!"rank-two chart on a genuine residual input, odd={odd}"

def checkMedian : IO Unit := do
  let f : Formula := [[(17,true),(19,true)]]
  let keep : MedianFrame.Move := ⟨[1,2], [[(1,false),(2,false)]], [[(1,false),(2,false)]]⟩
  let lost : MedianFrame.Move := {keep with after := []}
  check (MedianFrame.check? f ⟨[[keep]],some [19]⟩ == some true &&
         (MedianFrame.check? f ⟨[[lost]],some [19]⟩).isNone &&
         (MedianFrame.check? f ⟨[[keep]],some []⟩).isNone)
    "affine replay: original model accepted, dropped face and false witness rejected"
  check (MedianFrame.check? [[]] ⟨[],none⟩ == some false &&
         MedianFrame.refutes [[(13,true)],[(13,false)]] &&
         MedianResidual.fanoOpen true true true false false false false &&
         !MedianResidual.fanoOpen true false true false false false false)
    "signed Fano port and contradictory implication endpoints checked"

end SatReadbackExample

open SatReadbackExample

def main : IO Unit := do
  let signs := [false, true]
  let units := [0, 1].flatMap (fun i => signs.map (fun s => [(i,s)]))
  let pairs := signs.flatMap (fun s => signs.map (fun t => [(0,s), (1,t)]))
  let small := subsets ([[]] ++ units ++ pairs)
  check (small.length == 512 && small.all compare) "512 two-variable CNFs agree with direct witnesses"
  let allThree := signs.flatMap (fun s => signs.flatMap (fun t => signs.map
    (fun u => [(0,s), (1,t), (2,u)])))
  let tests := subsets allThree
  check (tests.length == 256 && tests.all compare) "256 signed ternary clause families agree"
  check (compare [[(103, false), (103, true)], [(7, true), (7, true)]] &&
    compare [[(103,false), (103,true)], []] &&
    !(decideCNF [[(7,true), (8,true), (9,true), (10,true)]])) "tautology, empty clause, sparse names, invalid arity"
  let q := clique 16
  check ((exchangeBlocks q).map List.length == [16] &&
    profileCount [16] == 7 && decideCNF q) "16-variable clique: one exchange block and seven representatives"
  for n in [6, 8] do
    let f := clique n ++ triples n
    check ((prefixTable n).length == 2^n && frontierWidth f == n &&
      (exchangeBlocks f).length == n && profileCount ((exchangeBlocks f).map List.length) == 2^n &&
      hasClash f && !truthTable f && !decideCNF f)
      s!"{n}-variable negative family: {2^n} coefficients and profiles bypassed by a cross-clause refutation"
  let holes := threeHoles 4
  check (!hasClash holes && frontierWidth holes == 12 && (exchangeBlocks holes).length == 12 &&
    profileCount ((exchangeBlocks holes).map List.length) == 4096 && !truthTable holes &&
    Capacity.read? holes == some false && !decideCNF holes)
    "four choices in three columns: capacity cut bypasses 4096 profiles"
  for r in [1,2,3,4,5,12] do
    let f := threeHoles r
    check (Capacity.read? f == some (decide (r ≤ 3)) && decideCNF f == decide (r ≤ 3))
      s!"{r} rows, 3 columns: replayed capacity verdict"
  let options := subsets [0,1,2]
  let boards := options.flatMap (fun a => options.flatMap (fun b => options.map (fun c => [a,b,c])))
  check (boards.length == 512 && boards.all fun rows =>
    Capacity.read? (incidenceFormula rows) == some (distinctChoices rows []))
    "512 incidence boards agree with independent distinct choices, including empty rows"
  let localDeficit := incidenceFormula [[0,1],[0,1],[0,1],[2,3]]
  let strictCut := match Capacity.propose localDeficit with
    | some (.deficit cut) =>
      cut.rows.length == 3 && cut.cols.length == 2 && Capacity.validCut localDeficit cut
    | _ => false
  let rerouted := match Capacity.matchRows [[0,1],[0]] with
    | .full pairs => pairs.contains (0,1) && pairs.contains (1,0)
    | _ => false
  check (strictCut && rerouted) "proper three-row Hall cut and an augmenting reroute"
  check (!(Capacity.validCut [[(0,true)]] ⟨[[0],[0]],[[0]]⟩) &&
    !(Capacity.validCut [[(0,true)],[(1,true)]] ⟨[[0],[1]],[[0,1]]⟩) &&
    Capacity.read? [[(0,true)],[(0,false),(1,true)]] == none)
    "overlapping demands, unsupported capacity, and a spurious positive witness rejected"
  for t in [5,6] do
    let f := shadowCycle t
    let n := 3*(2*t+1)+1
    check (!hasClash f && (Capacity.read? f).isNone && frontierWidth f ≥ n-1 &&
      (exchangeBlocks f).length == n && !(clockCandidate 1 f))
      s!"cycle {t}: no capacity verdict, {n} singleton blocks, clock default false"
  let t := 6
  let ones := ((List.range (2*t)).map (fun i => 3*i + (i%t)%2)) ++ [3*(2*t)+2, 3*(2*t+1)]
  check ((shadowCycle t).all (evalClause ones.contains))
    "even shadow cycle: explicit satisfying assignment contradicts the candidate default"
  let sources : List Formula := [[], [[]], [[(0,true)],[(0,false)]],
    [[(17,false),(17,true)]], [[(1,true),(2,false)],[(3,true),(3,true)]]]
  check (sources.all fun f =>
    let image := Lift.intoResidual 0 f
    residualRegion 0 image && !clockCandidate 0 image && decideCNF image == truthTable f)
    "five arbitrary-source lifts: exact yes/no readback, residual membership and clock default"
  let source : Formula := [[(1048576,true),(1,false)]]
  let lifted := Lift.intoResidual 1 source
  let extended := Lift.extend (source.length+1) (fun v => v == 1048576)
  check (residualRegion 1 lifted && !clockCandidate 1 lifted && lifted.all (evalClause extended))
    "nonzero clock and sparse binary name: lifted satisfying witness lies in the residual"
  checkEikonal
  checkSignatures
  checkAffineJoin small tests
  checkGateRepair small tests
  checkWitnessClock small tests
  checkDirections small tests
  checkAffineCounts small tests
  checkMomentCycles
  checkWindowHulls small tests
  checkSyndromes small tests
  checkParityFrames small tests
  checkCutParents small tests
  checkBoundary small tests
  checkScoped small tests
  checkImplications small tests
  checkTranslations small tests
  checkAffineFibres small tests
  checkSix (small++tests)
  checkMedian
  let two : Formula := [[(31,true),(7,true)],[(31,false)],[(7,false)]]
  let close : PortMoments.Step := ⟨[0,1,2],[]⟩
  check (PortMoments.check? two none [close] == some false &&
         (PortMoments.check? two none [⟨[0,1],[]⟩]).isNone &&
         PortMoments.radiusNorm * 4 == 31 * (4:Int)^12)
    "pair moments: radius-six arithmetic, local consequence and missing-parent rejection"
  let clash : Formula := [[(71,false)],[(71,true)]]
  let both : List AffinePorts.Law := [([71],false),([71],true)]
  check (AffinePorts.check? clash none [] both == some false &&
         (AffinePorts.check? clash none [] both.tail).isNone &&
         (AffinePorts.check? [[(71,true)]] none [] both).isNone &&
         AffinePorts.check? [[(71,true)]] (some [71]) [] [] == some true)
    "affine ports: contradictory parity, omitted law, missing parent and original model"
  let fix : CutEnergy.Fixing := ⟨[2,3],[]⟩
  let rows : Formula := [[(1,true),(2,true),(3,false)],[(1,false),(2,false),(3,true)],[(1,true)]]
  check (CutEnergy.accepted fix rows && CutEnergy.outside fix rows == [[(1,true)]] &&
         [false,true].all fun b =>
           rows.all (evalClause (CutEnergy.restore fix (fun _ => b))) == b)
    "separator blocks: private padding preserves each of the two original boundary bits"
  let tail : SeparatorBlocks.Reductions (CutEnergy.outside fix rows) (CutEnergy.outside fix rows) :=
    .done _
  let path : SeparatorBlocks.Reductions rows (CutEnergy.outside fix rows) := .step fix (by decide) tail
  check ([false,true].all fun b =>
    rows.all (evalClause (SeparatorBlocks.liftWord path (fun _ => b))) == b)
    "recomputed boundary: recorded lifts restore the original two readouts"
  let edges : List BalancedCuts.Edge := [(2,3),(3,4),(2,4)]
  check (BalancedCuts.walk edges (2,3) 3 2 [4,3] &&
      !(BalancedCuts.walk edges (2,3) 3 2 [3]) &&
      BalancedCuts.pairs [2,3,4] == [(2,3),(2,4),(3,4)])
    "balanced cuts: pair multiplicities and a path avoiding the specified edge"
  check (SpinFolds.accepts 0 [(2,2),(0,1)] && !SpinFolds.accepts 0 [(2,2),(0,3)] &&
      MajorityCells.mixed true true false && !MajorityCells.mixed false false false)
    "spin folds and majority cells: exact joint field endpoints and two ternary readouts"
  let s : ExteriorFields.State := ⟨[-2,1],3⟩
  check ((ExteriorFields.advance [4] true s == ⟨[5],1⟩) &&
      IsolatedWord.link (true,false,false) == 2 &&
      IsolatedWord.link (true,true,true) == 0)
    "exterior fields: exact signed transition and inconsistent replica charges"
  let t := CubicPhase.advance (fun k => [(k,1),(k,-1),(k+1,2)]) [(1,3),(1,-1)]
  check (CubicPhase.three true true true == 0 && CubicPhase.three true false true == 4 &&
      CubicPhase.path true [true,false] true == false && CubicPhase.vote t (fun k => k) == 8)
    "cubic phase: signed clause, cyclic copy and cancellation in the exterior table"
  check (QuadraticFibre.gate true true false true && !QuadraticFibre.gate true true true true &&
      QuadraticFibre.kernel [false,false,false] == 8 && QuadraticFibre.kernel [false,true] == 0 &&
      QuadraticFibre.good true false && !QuadraticFibre.good true true)
    "quadratic fibres: source gate, orthogonality and trace mask at both endpoints"
  check (PolarAlgebra.xorCube 2 (PolarAlgebra.monomial [true,true]) &&
      !(PolarAlgebra.xorCube 2 (PolarAlgebra.monomial [false,true])) &&
      PolarAlgebra.cell true true false true true false &&
      !PolarAlgebra.cell true true false true true true &&
      PolarAlgebra.firstChoices false true true == [false,true,false])
    "polar algebra: top coefficient, two locked fibres and unique first literal"
  check (IntegerBox.slack true false true == 2 && decide (IntegerBox.gate 2 2 1 1 0 0) &&
      decide (IntegerBox.gate 1 1 1 0 (-1) 1) && !decide (IntegerBox.gate 1 1 0 1 0 0))
    "integer box: exact clause slack, half-integral lift and single bound defect"
  check (ChoiceProjection.energy [0,1,-1] == 2 &&
      (ChoiceProjection.values 5 [2,3]).contains 0 &&
      ChoiceProjection.proofCheck [[(1,true)],[(1,false)]] [([], [0,1])] &&
      !ChoiceProjection.proofCheck [[(1,true)]] [([], [0,0])])
    "private choices: joint box energy, cyclic transfer, accepted and altered raw unit traces"
  check (RoofCuts.triangle false false false false false false == -1 &&
      RoofCuts.triangle true false true false true false == 2 && RoofCuts.cycles.length == 30)
    "complementary cuts: integral diagonal, fractional lower bound and thirty oriented flows"
