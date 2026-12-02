import GAlgebra.SatReadback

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

def check (ok : Bool) (what : String) : IO Unit :=
  if ok then IO.println what else throw (IO.userError what)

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
    !decideCNF holes) "four choices in three columns: 4096 profiles, no pair refutation, original verdict false"
