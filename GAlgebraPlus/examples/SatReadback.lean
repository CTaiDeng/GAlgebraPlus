import GAlgebra.SatLift
import GAlgebra.SatEikonalCut
import GAlgebra.SatGuard
import GAlgebra.SatPatch
import GAlgebra.SatAffineJoin
import GAlgebra.SatGateRepair
import GAlgebra.SatWitnessClock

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
