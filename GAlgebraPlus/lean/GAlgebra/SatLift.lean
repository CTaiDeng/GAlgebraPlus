import GAlgebra.SatReadback

namespace GAlgebra.SatReadback.Lift

def original (v : Nat) : Nat := 4*v
def pad (i : Nat) : Nat := 2 + 4*i

/-- The clause index is the low digit in radix one plus the number of clauses.
A selector carries the original variable and its polarity. -/
def selector (radix row : Nat) (l : Literal) : Nat :=
  1 + 4*(row + radix*(2*l.1 + l.2.toNat))

def offer (radix row : Nat) (c : Clause) : Clause :=
  c.map (fun l => (selector radix row l, true))

def links (radix row : Nat) (c : Clause) : Formula :=
  c.map fun l => [(selector radix row l, false), (original l.1, l.2)]

def body (f : Formula) (r : Nat) : Formula :=
  let radix := f.length + 1
  (List.range r).map (fun i => [(pad i,false), (pad (i+1),true)]) ++
    (f.zipIdx.flatMap fun (c,i) => links radix i c) ++
    (f.zipIdx.map fun (c,i) => offer radix i c) ++
    (List.range r).map (fun i => [(pad i,true)])

def nonemptyContradiction : Formula := [[(0,true)], [(0,false)]]

/-- Replace an explicit empty clause by a contradictory pair of nonempty rows
before lifting, so the empty-clause shortcut also enters the residual domain. -/
def formula (f : Formula) (r : Nat) : Formula :=
  body (if f.contains [] then nonemptyContradiction else f) r

def extend (radix : Nat) (x : Nat → Bool) (name : Nat) : Bool :=
  if name % 4 = 0 then x (name / 4)
  else if name % 4 = 1 then
    let signed := (name / 4) / radix
    x (signed / 2) == decide (signed % 2 = 1)
  else true

private theorem extend_original (radix : Nat) (x : Nat → Bool) (v : Nat) :
    extend radix x (original v) = x v := by simp [extend, original]

private theorem extend_pad (radix : Nat) (x : Nat → Bool) (i : Nat) :
    extend radix x (pad i) = true := by simp [extend, pad, Nat.add_mul_mod_self_left]

private theorem extend_selector (radix i : Nat) (hi : i < radix) (x : Nat → Bool) (l : Literal) :
    extend radix x (selector radix i l) = (x l.1 == l.2) := by
  have pos : 0 < radix := by omega
  rcases l with ⟨v,s⟩
  cases s <;> simp [extend, selector, Nat.add_mul_mod_self_left, Nat.add_mul_div_left,
    pos, Nat.div_eq_of_lt hi]
  exact congrArg x (by omega)

private theorem implication (x : Nat → Bool) (u v : Nat) (s : Bool) :
    evalClause x [(u,false),(v,s)] = true ↔ (x u = true → x v = s) := by
  cases hu : x u <;> cases hv : x v <;> cases s <;> simp [evalClause, hu, hv]

private theorem offer_iff (radix i : Nat) (c : Clause) (x : Nat → Bool) :
    evalClause x (offer radix i c) = true ↔ ∃ l ∈ c, x (selector radix i l) = true := by
  simp [evalClause, offer, List.any_eq_true]

theorem body_readback (f : Formula) (r : Nat) :
    (∃ y : Nat → Bool, (body f r).all (evalClause y) = true) ↔
      ∃ x : Nat → Bool, f.all (evalClause x) = true := by
  constructor
  · rintro ⟨y, hy⟩
    simp only [body, List.all_append, Bool.and_eq_true] at hy
    obtain ⟨⟨⟨_, constraints⟩, choices⟩, _⟩ := hy
    refine ⟨fun v => y (original v), List.all_eq_true.mpr ?_⟩
    intro c hc
    have inTagged : c ∈ f.zipIdx.map Prod.fst := by simpa only [List.zipIdx_map_fst] using hc
    obtain ⟨⟨_,i⟩, hi, rfl⟩ := List.mem_map.mp inTagged
    obtain ⟨l, hl, selected⟩ := (offer_iff _ _ _ _).mp
      (List.all_eq_true.mp choices _ (List.mem_map.mpr ⟨_, hi, rfl⟩))
    have link := List.all_eq_true.mp constraints _ (List.mem_flatMap.mpr
      ⟨_, hi, List.mem_map.mpr ⟨l,hl,rfl⟩⟩)
    exact List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr ((implication _ _ _ _).mp link selected)⟩
  · rintro ⟨x,hx⟩
    let radix := f.length + 1
    let y := extend radix x
    refine ⟨y, ?_⟩
    simp only [body, List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩, List.all_eq_true.mpr ?_⟩,
      List.all_eq_true.mpr ?_⟩
    · intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      exact (implication _ _ _ _).mpr (fun _ => extend_pad _ _ _)
    · intro c hc
      obtain ⟨⟨row,i⟩, hi, sub⟩ := List.mem_flatMap.mp hc
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp sub
      have small : i < radix := Nat.lt_succ_of_lt (List.mem_zipIdx' hi).1
      apply (implication _ _ _ _).mpr
      intro sel
      change extend radix x (selector radix i l) = true at sel
      rw [extend_selector _ _ small] at sel
      exact (extend_original _ _ _).trans (beq_iff_eq.mp sel)
    · intro c hc
      obtain ⟨⟨row,i⟩, hi, rfl⟩ := List.mem_map.mp hc
      have hrow : row ∈ f := by
        rw [← List.zipIdx_map_fst 0 f]
        exact List.mem_map.mpr ⟨_,hi,rfl⟩
      obtain ⟨l, hl, good⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx _ hrow)
      apply (offer_iff _ _ _ _).mpr
      exact ⟨l, hl, (extend_selector radix i (Nat.lt_succ_of_lt (List.mem_zipIdx' hi).1) x l).trans good⟩
    · intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      simp [evalClause, y, extend_pad]

theorem formula_readback (f : Formula) (r : Nat) :
    (∃ y : Nat → Bool, (formula f r).all (evalClause y) = true) ↔
      ∃ x : Nat → Bool, f.all (evalClause x) = true := by
  unfold formula
  rw [body_readback]
  by_cases h : [] ∈ f
  · have noSource (x : Nat → Bool) : f.all (evalClause x) ≠ true := fun hx => by
      have impossible := List.all_eq_true.mp hx [] h
      contradiction
    have noPair (x : Nat → Bool) : nonemptyContradiction.all (evalClause x) ≠ true := by
      cases hx : x 0 <;> simp [nonemptyContradiction, evalClause, hx]
    simp [h, noPair, noSource]
  · simp [h]

/-- For fixed e this path length grows logarithmically in the encoded source length. -/
def padding (e : Nat) (f : Formula) : Nat :=
  let u := encodedLength f + e + 16
  max 3 (1 + e * (13 + 6*(1 + u.log2)))

def intoResidual (e : Nat) (f : Formula) : Formula := formula f (padding e f)

private theorem body_arity (f : Formula) (r : Nat) (h : ∀ c ∈ f, c.length ≤ 3) :
    ∀ d ∈ body f r, d.length ≤ 3 := by
  intro d hd
  simp only [body, List.mem_append] at hd
  rcases hd with ((hl | hl) | ho) | hp
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact (by decide : 2 ≤ 3)
  · obtain ⟨⟨c,i⟩, _, hm⟩ := List.mem_flatMap.mp hl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hm
    exact (by decide : 2 ≤ 3)
  · obtain ⟨⟨c,i⟩, hi, rfl⟩ := List.mem_map.mp ho
    have hc : c ∈ f := by
      rw [← List.zipIdx_map_fst 0 f]
      exact List.mem_map.mpr ⟨_,hi,rfl⟩
    simpa [offer] using h c hc
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (by decide : 1 ≤ 3)

theorem reduction_arity (e : Nat) (f : Formula) (h : ∀ c ∈ f, c.length ≤ 3) :
    ∀ d ∈ intoResidual e f, d.length ≤ 3 := by
  unfold intoResidual formula
  apply body_arity
  split
  · simp [nonemptyContradiction]
  · exact h

theorem reduction_readback (e : Nat) (f : Formula) :
    (∃ y : Nat → Bool, (intoResidual e f).all (evalClause y) = true) ↔
      ∃ x : Nat → Bool, f.all (evalClause x) = true := formula_readback f (padding e f)

end GAlgebra.SatReadback.Lift
