import GAlgebra.SatParitySpan

namespace GAlgebra.SatReadback.ParityFrame

open AffineJoin Syndrome

structure Chart where
  values : List Nat
  slots : List Slot
  deriving Repr

private def translate? (palette : List Nat) (row : List Nat) : Option Slot := do
  let first ← row.head?
  palette.findSome? fun v =>
    let t := first ^^^ v
    let shifted := row.map (· ^^^ t)
    if shifted.all palette.contains then
      some ⟨t,(shifted.map palette.idxOf).eraseDups⟩
    else none

/-- In the supplied syndrome coordinates this frame uses the zero vector and
the unit vectors as label values. Translations are checked on every slot. -/
def coordinateChart? (k : Nat) (rows : List (List Nat)) : Option Chart := do
  let palette := 0 :: (List.range k).map unitBit
  let slots ← rows.mapM (translate? palette)
  return ⟨palette,slots⟩

private def neutralSlot (palette : List Nat) (p : Nat × Nat) : Slot :=
  ⟨p.1 ^^^ p.2,([0,p.1,p.2].map palette.idxOf).eraseDups⟩

/-- Every column pair a,b has alternatives a,b,a+b. Translating by a+b
makes the zero contribution available alongside a and b. -/
def neutralChart (cs : List (Nat × Nat)) : Chart :=
  let palette := (0 :: cs.flatMap (fun (a,b) => [a,b])).eraseDups
  ⟨palette,cs.map (neutralSlot palette)⟩

def valueAt (vs : List Nat) (i : Nat) := vs[i]?.getD 0

private theorem indexed (vs : List Nat) (v : Nat) (h : v ∈ vs) :
    decode (valueAt vs) vs.length (unitBit (vs.idxOf v)) = v := by
  have lt := List.idxOf_lt_length_of_mem h
  simp [decode_unit,lt,valueAt,List.getElem_idxOf lt]

private theorem neutral_step (vs : List Nat) (a b x : Nat) (hz : 0 ∈ vs) (ha : a ∈ vs) (hb : b ∈ vs) :
    x ∈ alternatives (valueAt vs) vs.length (neutralSlot vs (a,b)) ↔ x ∈ [a,b,a ^^^ b] := by
  have first : (a ^^^ b) ^^^ a = b := by rw [Nat.xor_comm a b,Nat.xor_assoc]; simp
  have second : (a ^^^ b) ^^^ b = a := by simp [Nat.xor_assoc]
  have ids (j : Nat) : j ∈ (neutralSlot vs (a,b)).labels ↔
      j=vs.idxOf 0 ∨ j=vs.idxOf a ∨ j=vs.idxOf b := by simp [neutralSlot]
  simp only [alternatives,List.mem_map,ids,List.mem_cons,List.not_mem_nil,or_false]
  change (∃ j, _ ∧ (a ^^^ b) ^^^ decode (valueAt vs) vs.length (unitBit j) = x) ↔ _
  constructor
  · rintro ⟨_,(rfl|rfl|rfl),eq⟩
    · rw [indexed vs 0 hz,Nat.xor_zero] at eq; exact Or.inr (Or.inr eq.symm)
    · rw [indexed vs a ha,first] at eq; exact Or.inr (Or.inl eq.symm)
    · rw [indexed vs b hb,second] at eq; exact Or.inl eq.symm
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,Or.inr (Or.inr rfl),by rw [indexed vs b hb,second]⟩
    · exact ⟨_,Or.inr (Or.inl rfl),by rw [indexed vs a ha,first]⟩
    · exact ⟨_,Or.inl rfl,by rw [indexed vs 0 hz,Nat.xor_zero]⟩

private theorem neutral_table (vs : List Nat) (cs : List (Nat × Nat)) (hz : 0 ∈ vs)
    (covers : ∀ p ∈ cs, p.1 ∈ vs ∧ p.2 ∈ vs) (b : Nat) :
    Takes id (cs.map fun (a,v) => [a,v,a ^^^ v]) b ↔
      Takes id ((cs.map (neutralSlot vs)).map (alternatives (valueAt vs) vs.length)) b := by
  induction cs generalizing b with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,v⟩ := p
    have ⟨ha,hv⟩ := covers (a,v) (by simp)
    have tail := ih (fun p hp => covers p (by simp [hp]))
    simp only [List.map_cons,Takes]
    exact exists_congr fun j => and_congr (neutral_step vs a v j hz ha hv).symm (tail _)

/-- The universal frame is built from the actual raw formula. Both the
target mask and the matching are transported back to that very formula. -/
theorem raw_matching (f : Formula) (legal : Direction.Width3 f) :
    let data := rawChecks f
    let cs := (columns data.1 data.2).reverse
    let frame := neutralChart cs
    (∃ x, ModelCode.Model f x) ↔ ∃ js,
      decode (valueAt frame.values) frame.values.length (parity js) =
        (pack Prod.snd data.2 ^^^ offset frame.slots) ∧
      Pairable (frame.slots.map Slot.labels ++ js.map (fun j => [j])) := by
  dsimp only
  rw [← raw_choices f legal,← matching_fiber]
  let cols := (columns (rawChecks f).1 (rawChecks f).2).reverse
  let vs := (0 :: cols.flatMap (fun (a,b) => [a,b])).eraseDups
  apply neutral_table vs cols (by simp [vs])
  rintro ⟨a,b⟩ h
  constructor
  · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩))
  · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩))

/-- Connected components of the graph joining labels that occur in a
common slot; unused labels remain isolated. -/
def components (frame : Chart) : List (List Nat) :=
  frame.slots.foldl (fun parts slot =>
    let (touch,away) := parts.partition fun c => c.any slot.labels.contains
    if touch.isEmpty then away else touch.flatten :: away)
    ((List.range frame.values.length).map fun j => [j])

private def bitMask (bits : List Bool) : Nat :=
  bits.foldr (fun b tail => b.toNat + 2*tail) 0

private def xorBits (a b n : Nat) : Bool :=
  (List.range n).foldl (fun p j => p ^^ (a.testBit j && b.testBit j)) false

def frameEquations (k b : Nat) (frame : Chart) : List Row :=
  let rhs := b ^^^ offset frame.slots
  let syndrome := (List.range k).map fun j =>
    (bitMask (frame.values.map (fun v => v.testBit j)), rhs.testBit j)
  let blocks := (components frame).map fun block =>
    let terms := frame.slots.filter (fun r => r.labels.any block.contains)
    (bitMask ((List.range frame.values.length).map block.contains), terms.length % 2 == 1)
  syndrome ++ blocks

/-- Descending pivots from Gaussian elimination are filled in increasing
order. Only the free coordinates branch. -/
def completeMask (n : Nat) (pivots : List Pivot) (seed : Nat) :=
  pivots.foldr (fun (j,(mask,b)) x =>
    if xorBits mask x n == b then x else x ^^^ unitBit j) seed

private def visitFree (accept : Nat → Bool) : List Nat → Nat → Bool
  | [], x => accept x
  | j::js, x => visitFree accept js x || visitFree accept js (x ^^^ unitBit j)

structure Profile where
  dimension : Nat
  pivots : List Pivot
  free : List Nat
  consistent : Bool
  deriving Repr

def profile (k b : Nat) (frame : Chart) : Profile :=
  let n := frame.values.length
  let (pivots,rest) := eliminate n (frameEquations k b frame)
  let used := pivots.map Prod.fst
  let free := (List.range n).filter fun j => !used.contains j
  ⟨n,pivots,free,rest.all (fun r => !r.2)⟩

def readProfile (frame : Chart) (p : Profile) : Bool :=
  p.consistent && visitFree (fun x =>
    matchingAt frame.slots p.dimension (completeMask p.dimension p.pivots x)) p.free 0

def bestChart (k : Nat) (cs : List (Nat × Nat)) : Chart :=
  let rows := cs.map fun (a,b) => [a,b,a ^^^ b]
  (coordinateChart? k rows).getD (neutralChart cs)

def readSyndrome (q : Nat) (rs : List Row) : Bool :=
  let cs := columns q rs
  if spanningSupport rs.length cs then true
  else
    let frame := bestChart rs.length cs
    readProfile frame (profile rs.length (pack Prod.snd rs) frame)

end GAlgebra.SatReadback.ParityFrame
