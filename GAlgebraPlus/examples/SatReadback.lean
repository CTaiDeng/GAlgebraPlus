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
