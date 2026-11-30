import GAlgebra.Plus
import GAlgebra.PrimePoisson

set_option autoImplicit false
namespace GAlgebra.Plus

abbrev Vec := List Rat

structure Column where
  name : String
  vector : Vec
  basic : Bool
  strict : Bool := false
  deriving Repr, Inhabited

structure Guard where
  name : String
  margin : Rat
  strict : Bool
  deriving Repr, Inhabited

structure Chart where
  target : Vec
  columns : List Column
  guards : List Guard
  claim : String
  premises : List String
  source : String
  deriving Repr, Inhabited

def Chart.endpoint (c : Chart) : PlusChart :=
  ⟨(List.range c.target.length).map (fun j => c.columns.map (fun col => col.vector[j]!)),
   c.target, c.columns.map (·.strict), c.guards.map (fun g => (g.margin,g.strict))⟩

inductive MomentInput where
  | moments (m : Vec)
  | atoms (measure : List (Rat × Rat))
  | xiStage (stage : Nat)
  deriving Repr

inductive PrimeRelation where
  | goldbach (n : Nat)
  | square (m : Nat)
  | twins (lo hi : Nat)
  | offsets (lo hi : Nat) (offsets : List Int)
  deriving Repr

structure PeriodInput where
  p : Rat
  perp : Rat
  beta : Rat
  k : Rat
  v : Rat
  delta : Rat
  tail : Rat
  c2 : Rat
  ch : Rat
  eps : Rat
  lo : Rat
  center : Rat
  hi : Rat
  left : Rat
  right : Rat
  deriving Repr

inductive Equation where
  | periodicNS | boltzmann
  deriving BEq, Repr

inductive Task where
  | spectral (rank : Nat) (fiber : String) (degree : Option Nat) (data : MomentInput)
  | packets (s bound : Rat) (bits : Nat) (scales : List Nat)
  | prime (relation : PrimeRelation)
  | period (input : PeriodInput)
  | poloidal (left right : Rat)
  | kinetic (bg kin : Rat × Rat) (left right kappa : Rat)
  | restart (eqn : Equation) (start finish life cap : Rat) (majorant : Vec)
  deriving Repr

def Task.family : Task → PlusFamily
  | .spectral .. | .packets .. | .prime .. => .number
  | _ => .dynamics

def Task.kind : Task → String
  | .spectral .. => "spectral"
  | .packets .. => "mobius-window"
  | .prime .. => "prime"
  | .period .. => "period"
  | .poloidal .. => "poloidal"
  | .kinetic .. => "kinetic"
  | .restart .. => "continuation"

def require (condition : Bool) (message : String) : Except String Unit :=
  unless condition do throw message

def unitVector (size i : Nat) : Vec :=
  (List.range size).map fun j => if i == j then 1 else 0

def binom (n k : Nat) : Nat :=
  if k > n then 0 else (List.range (min k (n-k))).foldl (fun a j => a * (n-j) / (j+1)) 1

def bernsteinColumn (n i : Nat) : Vec :=
  (List.range (n+1)).map fun k =>
    if i ≤ k then (binom n i * binom (n-i) (k-i) : Nat) * (-1 : Rat)^(k-i) else 0

def intervalCoefficients (p : Vec) (left right : Rat) : Vec :=
  (List.range p.length).map fun k =>
    ((List.range' k (p.length-k)).map fun j =>
      p[j]! * (binom j k : Rat) * left^(j-k) * (right-left)^k).sum

private def bernColumns (name : String) (n : Nat) (strict : Bool) : List Column :=
  (List.range (n+1)).map fun i =>
    ⟨s!"{name}-{i}", bernsteinColumn n i, i == 0 || i == n, strict⟩

private def insertAtom (a : Rat × Rat) : List (Rat × Rat) → List (Rat × Rat)
  | [] => [a]
  | p :: ps =>
    if a.1 == p.1 then (p.1,p.2+a.2) :: ps
    else if a.1 < p.1 then a :: p :: ps
    else p :: insertAtom a ps

def mergeAtoms (atoms : List (Rat × Rat)) : List (Rat × Rat) :=
  atoms.foldl (fun merged a => insertAtom a merged) []

def atomicGuards (atoms : List (Rat × Rat)) : List Guard :=
  (mergeAtoms atoms).flatMap fun (x,w) =>
    [⟨s!"lower@{x}", x*w, false⟩, ⟨s!"upper@{x}", (4/9-x)*w, false⟩]

def hasFiberName (fiber : String) : Bool :=
  fiber.toList.any fun c =>
    let n := c.toNat
    !(c.isWhitespace || (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || (0x2000 ≤ n && n ≤ 0x200a) ||
      [0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains n)

def momentChart (rank : Nat) (fiber : String) (degree : Option Nat) (data : MomentInput) :
    Except String Chart := do
  require (rank > 0 && hasFiberName fiber) "a positive rank and a fixed fiber are required"
  let some d := degree | do
    let .atoms atoms := data | throw "all degrees require the complete finite atomic measure"
    return ⟨[],[],atomicGuards atoms,
      "Both localized moment inequalities hold for every real polynomial on the entire supplied atomic measure.",
      [],"prop:plus-moments"⟩
  let n := d+1
  let (m, premises) ← match data with
    | .moments values => pure (values, ["identification of supplied moments with the named analytic fiber"])
    | .atoms atoms => pure ((List.range (2*n)).map (fun k =>
        (atoms.map fun (x,w) => w * x^k).sum), ["finite rational measure specified in the input"])
    | .xiStage stage => do
      require (rank == 1 && fiber == "trivial-Q") "xi_stage requires the rank-one trivial fiber"
      pure ((List.range (2*n)).map (fun j => XiArithmetic.classicalMoment stage [(j, (1 : Rat))]),
        ["finite Euler–Gamma stage; passage to the actual coefficient limit is separate"])
  require (m.length == 2*n) "degree d requires exactly 2d+2 moments"
  let pairs := (List.range n).flatMap fun i => (List.range' i (n-i)).map (i, ·)
  let zeros := List.replicate pairs.length (0 : Rat)
  let mut target : Vec := []
  let mut columns : List Column := []
  let mut guards : List Guard := []
  for block in [0:2] do
    let mut matrix := (List.range n).map fun i => (List.range n).map fun j =>
      if block == 0 then m[i+j+1]! else 4/9*m[i+j]! - m[i+j+1]!
    target := target ++ pairs.map (fun (i,j) => matrix[i]![j]!)
    for k in [0:n] do
      let pivot := matrix[k]![k]!
      if pivot == 0 then
        guards := guards ++ [⟨s!"zero-row-{block}-{k}", -(matrix[k]!.map Rat.abs).sum, false⟩]
      else
        guards := guards ++ [⟨s!"pivot-{block}-{k}",pivot,false⟩]
        let v := matrix.map (fun row => row[k]! / pivot)
        let atom := pairs.map (fun (i,j) => v[i]! * v[j]!)
        let vector := if block == 0 then atom ++ zeros else zeros ++ atom
        columns := columns ++ [⟨s!"gram-{block}-{k}",vector,(v.filter (· != 0)).length == 1,false⟩]
        matrix := matrix.zipIdx.map fun (row,i) => row.zipIdx.map fun (x,j) => x - pivot*v[i]!*v[j]!
  return ⟨target,columns,guards,
    s!"Both localized forms are nonnegative for every real polynomial of degree <= {d} on the supplied moments.",
    premises,"thm:grh-localized-moments"⟩

def mobiusSign (n : Nat) : Int := Id.run do
  let mut rest := n
  let mut sign : Int := 1
  for d in [2:n.sqrt+1] do
    if d*d > rest then break
    if rest % d == 0 then
      rest := rest/d
      if rest % d == 0 then return 0
      sign := -sign
  return if rest > 1 then -sign else sign

/-- Integer bisection gives the two adjacent dyadic endpoints, or the same exact endpoint. -/
def powerBox (n : Nat) (exponent : Rat) (bits : Nat) : Rat × Rat := Id.run do
  let scale := 2^bits
  let rhs := scale^exponent.den
  let factor := n^exponent.num.natAbs
  let mut lo := 0
  let mut hi := scale+1
  for _ in [0:bits+1] do
    if hi-lo ≤ 1 then break
    let mid := (lo+hi)/2
    if mid^exponent.den * factor ≤ rhs then lo := mid else hi := mid
  return (mkRat lo scale, mkRat (if lo^exponent.den * factor == rhs then lo else hi) scale)

def packetChart (s bound : Rat) (bits : Nat) (scales : List Nat) : Except String Chart := do
  require (0 < s && s < 1/2 && 0 ≤ bound && bits > 0 && !scales.isEmpty && scales.Nodup)
    "invalid signed dyadic packet"
  let mut target : Vec := []
  let mut columns : List Column := []
  for (j,i) in scales.zipIdx do
    let mut lo : Rat := 0
    let mut hi : Rat := 0
    for n in [2^j:2^(j+1)] do
      let sign := mobiusSign n
      if sign != 0 then
        let (a,b) := powerBox n (s+1/2) bits
        lo := lo + (if sign > 0 then a else -b)
        hi := hi + (if sign > 0 then b else -a)
    target := target ++ [bound+lo,bound-hi]
    for side in [0:2] do
      columns := columns ++ [⟨s!"packet-{j}-{side}",unitVector (2*scales.length) (2*i+side),side == 0,false⟩]
  return ⟨target,columns,[],
    "The actual zeroth signed Mobius readout in each named dyadic block has absolute value at most the bound.",
    [],"thm:xi-packet-gram-compression"⟩

def primeChart (relation : PrimeRelation) : Except String Chart := do
  let (name,lo,hi,test) : String × Nat × Nat × (Nat → Bool) ← match relation with
    | .goldbach n => do
      require (n ≥ 4 && n%2 == 0) "Goldbach requires an even target of at least four"
      pure ("goldbach",2,n-2,fun p => trialPrime p && trialPrime (n-p))
    | .square m => do
      require (m > 0) "the square index must be positive"
      pure ("square",m*m+1,(m+1)^2-1,trialPrime)
    | .twins a b => do
      require (0 < a && a ≤ b) "invalid twin-prime window"
      pure ("twins",a,b,fun p => trialPrime p && trialPrime (p+2))
    | .offsets a b offsets => do
      require (0 < a && a ≤ b && offsets.head? == some 0 && offsets.Nodup) "invalid window or offset tuple"
      pure ("offsets",a,b,fun p => offsets.all (fun h => trialPrime ((p : Int)+h).toNat))
  let support := (List.range' lo (hi+1-lo)).filter test
  let counts := (List.range 4).map fun r => ((support.filter (fun p => p%4 == r)).length : Rat)
  let cols := (List.range 4).map fun i => (⟨s!"residue-{i}",unitVector 4 i,i < 2,false⟩ : Column)
  return ⟨counts,cols,[⟨"positive-support",counts.sum,true⟩],
    s!"Positive prime support and exact ordered residue counts in the specified {name} fiber.",
    [],"prop:prime-additive-readback"⟩

def periodChart (p : PeriodInput) : Except String Chart := do
  require ([p.p,p.perp,p.k,p.delta,p.tail,p.c2,p.ch,p.eps].all (· ≥ 0) &&
    [p.beta,p.v,p.lo,p.left].all (· > 0) && p.lo ≤ p.center && p.center ≤ p.hi && p.left < p.right)
    "illegal period chart, bound or radius interval"
  let cl := p.p*p.beta + p.perp*(1+2*p.p*p.k*p.v*p.beta)
  let slack := 1 - cl*max (2*p.delta*p.v) p.tail
  let poly := [-cl*p.eps,0,0,slack,-cl*p.ch*p.v,0,-cl*max p.k p.c2]
  return ⟨intervalCoefficients poly p.left p.right,bernColumns "bernstein" 6 true,
    [⟨"invertible",cl,true⟩,⟨"tail",slack,true⟩,⟨"nonzero",p.v-p.right^3,true⟩,
     ⟨"lower-window",p.center-p.lo-p.right^3,false⟩,⟨"upper-window",p.hi-p.center-p.right^3,false⟩],
    "The strict nonzero-radius inequalities hold for every r=u^3 in the specified interval.",
    ["the stated projection, inverse, center residual and common analytic bounds for the actual period chart"],
    "thm:flow-period-local-certificate"⟩

def curlChart (left right : Rat) : Except String Chart := do
  require (0 < left && left < right) "expected a positive radial interval"
  -- Coefficients of the reduced polynomial certified in cubic_poloidal_residual_polynomial.
  return ⟨intervalCoefficients [0,64,-8] left right,bernColumns "curl" 2 true,[],
    "The Gaussian fourth-degree poloidal profile has a strictly positive reduced curl factor on this radial interval.",
    [],"prop:flow-cubic-poloidal-gate"⟩

def kineticChart (bg kin : Rat × Rat) (a b kappa : Rat) : Except String Chart := do
  require (0 < a && a < b && 0 < kappa && [bg,kin].all (fun (g,q) => g > 0 && q ≥ 0))
    "invalid joint scale interval or power majorant"
  let target := [bg,kin].flatMap fun (g,q) => [g-(1+q)*a,-(1+q)*(b-a)]
  let columns := (List.range 2).flatMap fun block => (List.range 2).map fun i =>
    let v := bernsteinColumn 1 i
    let vector := if block == 0 then v ++ [0,0] else [0,0] ++ v
    (⟨s!"power-{block}-{i}",vector,i == 0,true⟩ : Column)
  return ⟨target,columns,[⟨"preparation",1/2-b,true⟩],
    "Both amplified errors vanish uniformly in the specified closed power interval.",
    ["common time window and centered tail","the two supplied O(a^gamma delta^-q) estimates"],
    "thm:kinetic-joint-budget"⟩

def restartChart (eqn : Equation) (start finish life cap : Rat) (majorant : Vec) : Except String Chart := do
  require (0 ≤ start && start < finish && life > 0 && cap ≥ 0) "invalid restart interval or norm cap"
  let value :: tail := majorant | throw "the majorant must have a constant term"
  let name := if eqn == .periodicNS then "periodic-NS" else "Boltzmann"
  return ⟨intervalCoefficients ((cap-value) :: tail.map (- ·)) start finish,
    bernColumns "restart" tail.length false,[⟨"past-endpoint",start+life-finish,true⟩],
    s!"The certified norm cap and positive restart interval cross the specified endpoint for {name}.",
    ["the supplied polynomial bounds the actual continuation norm on the common window",
     "local existence, uniqueness, legal restart and the stated lower lifespan at this cap"],"sec:kinetic-limit"⟩

def Task.chart : Task → Except String Chart
  | .spectral r f d m => momentChart r f d m
  | .packets s b k js => packetChart s b k js
  | .prime rel => primeChart rel
  | .period p => periodChart p
  | .poloidal a b => curlChart a b
  | .kinetic bg kin a b k => kineticChart bg kin a b k
  | .restart e a b l c p => restartChart e a b l c p

end GAlgebra.Plus
