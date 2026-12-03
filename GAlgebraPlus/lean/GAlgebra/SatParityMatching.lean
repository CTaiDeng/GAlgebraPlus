import GAlgebra.SatParityFrame

namespace GAlgebra.SatReadback.ParityFrame

abbrev Graph := Array (Array Nat)

/-- The positions are vertices. Distinct copies of the same slot are distinct
vertices; a common label permits them to be paired. -/
def graph (rows : List (List Nat)) : Graph := Id.run do
  let sets := rows.toArray
  let mut g := Array.replicate sets.size #[]
  for i in [:sets.size] do
    for j in [:i] do
      if sets[i]!.any sets[j]!.contains then
        g := g.modify i (·.push j)
        g := g.modify j (·.push i)
  return g

private def ancestors (mate base parent : Array Nat) (v : Nat) : Array Bool := Id.run do
  let n := mate.size
  let mut seen := Array.replicate n false
  let mut u := v
  for _ in [:n] do
    u := base[u]!
    seen := seen.set! u true
    if mate[u]! == n then break
    u := parent[mate[u]!]!
  return seen

private def commonBase (mate base parent : Array Nat) (v w : Nat) : Nat := Id.run do
  let n := mate.size
  let seen := ancestors mate base parent v
  let mut u := w
  for _ in [:n] do
    u := base[u]!
    if seen[u]! then return u
    if mate[u]! == n then break
    u := parent[mate[u]!]!
  return n

private def traceBlossom (mate base : Array Nat) (v ancestor child : Nat)
    (parent : Array Nat) (inside : Array Bool) : Array Nat × Array Bool := Id.run do
  let mut p := parent
  let mut hit := inside
  let mut u := v
  let mut back := child
  for _ in [:mate.size] do
    if base[u]! == ancestor then break
    let partner := mate[u]!
    hit := (hit.set! base[u]! true).set! base[partner]! true
    p := p.set! u back
    back := partner
    u := p[partner]!
  return (p,hit)

private def flipPath (mate parent : Array Nat) (tip : Nat) : Array Nat := Id.run do
  let n := mate.size
  let mut m := mate
  let mut v := tip
  for _ in [:n] do
    if v == n then break
    let w := parent[v]!
    let next := m[w]!
    m := (m.set! v w).set! w v
    v := next
  return m

/-- Search from one free root. The base identifies each contracted odd
cycle, while the recorded predecessors lift a final augmenting path. -/
private def augment (g : Graph) (mate : Array Nat) (root : Nat) : Array Nat := Id.run do
  let n := g.size
  let mut base := (List.range n).toArray
  let mut p := Array.replicate n n
  let mut outer := (Array.replicate n false).set! root true
  let mut queue := #[root]
  for k in [:n] do
    if k >= queue.size then break
    let v := queue[k]!
    for w in g[v]! do
      if base[v]! == base[w]! || mate[v]! == w then continue
      if w == root || (mate[w]! != n && p[mate[w]!]! != n) then
        let b := commonBase mate base p v w
        if b == n then continue
        let (first,marks) := traceBlossom mate base v b w p (Array.replicate n false)
        let (second,marks) := traceBlossom mate base w b v first marks
        p := second
        for i in [:n] do
          if marks[base[i]!]! then
            base := base.set! i b
            if !outer[i]! then
              outer := outer.set! i true
              queue := queue.push i
      else if p[w]! == n then
        p := p.set! w v
        if mate[w]! == n then return flipPath mate p w
        let u := mate[w]!
        if !outer[u]! then
          outer := outer.set! u true
          queue := queue.push u
  return mate

def maximumMatching (g : Graph) : Array Nat := Id.run do
  let mut mate := Array.replicate g.size g.size
  for i in [:g.size] do
    if mate[i]! == g.size then mate := augment g mate i
  return mate

def hasPerfect (g : Graph) : Bool :=
  (maximumMatching g).all (· < g.size)

/-- Numeric input is in its original bit length. One vertex per slot, and
one forced vertex per odd label. -/
def matchingAt (rs : List Slot) (d p : Nat) : Bool :=
  let oddLabels := (List.range d).filter (fun j => p.testBit j)
  hasPerfect (graph (rs.map Slot.labels ++ oddLabels.map (fun j => [j])))

end GAlgebra.SatReadback.ParityFrame
