import GAlgebra.SatAffineFibre

namespace GAlgebra.SatReadback.AffineTransversal

open Eikonal CutEnergy AffineJoin AffineFibre

structure Choice where
  literal : Literal
  mask : Nat
  deriving Inhabited, BEq

abbrev Board := Array (List Choice)
abbrev Matching := Array (Option Choice)

/-- Each mask is the restriction of an original coordinate to the null space.
The affine offset does not affect independence. Signs stay on the original literals. -/
def board (g : Mixed) : Nat × Board := Id.run do
  let ns := (eqNames g.equations ++ variables g.clauses).eraseDups
  let basis := (eliminate ns.length (g.equations.map (pack ns))).1
  let coeff := ns.mapIdx (fun i v => (v,(reduce basis (2^i,false)).1))
  return (ns.length,(g.clauses.map (fun c =>
    c.map (fun l => ⟨l,(coeff.lookup l.1).getD 0⟩))).toArray)

/-- Breadth-first exchange. The Gaussian companion mask gives every member of
the fundamental circuit. Parent entries retain the literal for replay. -/
def augment (width : Nat) (b : Board) (chosen : Matching) : Sum Matching (Array Bool) := Id.run do
  let mut rows := []
  let mut queue := #[]
  let mut seen := Array.replicate b.size false
  let mut parent : Array (Option (Nat × Choice)) := Array.replicate b.size none
  for i in [:b.size] do
    if let some c := chosen[i]! then
      rows := (c.mask,2^i)::rows
    else
      queue := queue.push i
      seen := seen.set! i true
  let pivots := (eliminateWith Nat.xor width rows).1
  for atQueue in [:b.size] do
    let some i := queue[atQueue]? | break
    for c in b[i]! do
      let (remainder,deps) := pivots.foldl (fun acc (j,p) => clearWith Nat.xor j p acc) (c.mask,0)
      if remainder != 0 then
        let mut updated := chosen.set! i (some c)
        let mut here := i
        for _ in [:b.size] do
          let some (previous,move) := parent[here]! | break
          updated := updated.set! previous (some move)
          here := previous
        return .inl updated
      for j in [:b.size] do
        if deps.testBit j && !seen[j]! then
          queue := queue.push j
          seen := seen.set! j true
          parent := parent.set! j (some (i,c))
  return .inr seen

def matching (width : Nat) (b : Board) : Matching × Array Bool := Id.run do
  let mut chosen := Array.replicate b.size none
  for _ in [:b.size+1] do
    match augment width b chosen with
    | .inl next => chosen := next
    | .inr core => return (chosen,core)
  return (chosen,Array.replicate b.size true)

def pins (g : Mixed) : List Literal := Id.run do
  let (width,b) := board g
  let (chosen,core) := matching width b
  let mut result := []
  for i in [:b.size] do
    if !core[i]! then
      if let some c := chosen[i]! then result := c.literal::result
  return result

def view? (f : Formula) :=
  let g := compile f
  cut? g (pins g)

theorem view_readback (f : Formula) (v : View) (done : view? f=some v) :
    v.yes ↔ HasModel f := (cut_readback _ _ _ done).trans (exists_congr (compile_readback f))

def decide? (f : Formula) : Option Bool := do
  let v ← view? f
  v.finish? (Boundary.budget f)

theorem decide_sound (f : Formula) {b : Bool} (done : decide? f=some b) :
    b=true ↔ HasModel f := by
  cases h : view? f with
  | none => simp [decide?,h] at done
  | some v =>
    have k : v.finish? (Boundary.budget f)=some b := by simpa [decide?,h] using done
    exact (View.finish_sound _ _ k).trans (view_readback f v h)

def solve (f : Formula) : Bool :=
  match decide? f with
  | some b => b
  | none => TranslationQuotient.solve f

theorem solve_readback (f : Formula) : solve f=true ↔ HasModel f := by
  unfold solve
  cases h : decide? f with
  | some b => exact decide_sound f h
  | none => exact TranslationQuotient.solve_readback f

end GAlgebra.SatReadback.AffineTransversal
