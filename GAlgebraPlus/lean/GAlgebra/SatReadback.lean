import GAlgebra.SatCapacity

namespace GAlgebra.SatReadback

/-- The numbers of distinct ones and zeros needed to falsify a clause in one block. -/
structure Demand where
  ones : Nat
  zeros : Nat
  deriving Repr, DecidableEq

def levels (n : Nat) : List Nat :=
  ([0, 1, 2, 3, n - 2, n - 1, n].filter (· ≤ n)).eraseDups

def representative (n k : Nat) : Nat :=
  if k < 3 ∨ n - k < 3 then k else 3

theorem representative_mem {n k : Nat} (hk : k ≤ n) :
    representative n k ∈ levels n := by
  simp [levels, representative, List.mem_filter]
  split <;> omega

theorem level_le {n k : Nat} (hk : k ∈ levels n) : k ≤ n := by
  simp [levels, List.mem_filter] at hk
  omega

def fitsBlock (n k : Nat) (d : Demand) : Bool :=
  decide (d.ones ≤ k ∧ d.zeros ≤ n - k)

theorem fitsBlock_representative {n k : Nat} (hk : k ≤ n) (d : Demand)
    (ho : d.ones ≤ 3) (hz : d.zeros ≤ 3) :
    fitsBlock n (representative n k) d = fitsBlock n k d := by
  unfold fitsBlock representative
  split
  · rfl
  · simp only [decide_eq_decide]
    omega

def legal : List Nat → List Nat → Prop
  | [], [] => True
  | n :: ns, k :: ks => k ≤ n ∧ legal ns ks
  | _, _ => False

def fits : List Nat → List Nat → List Demand → Bool
  | [], [], [] => true
  | n :: ns, k :: ks, d :: ds => fitsBlock n k d && fits ns ks ds
  | _, _, _ => false

def profiles : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns =>
    let tails := profiles ns
    (levels n).flatMap fun k => tails.map (k :: ·)

def representatives (ns ks : List Nat) : List Nat := List.zipWith representative ns ks

def profileCount : List Nat → Nat
  | [] => 1
  | n :: ns => (levels n).length * profileCount ns

theorem profiles_length (ns : List Nat) : (profiles ns).length = profileCount ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [profiles, profileCount, List.length_flatMap, ih, List.map_const', List.sum_replicate_nat]

theorem representatives_mem (ns ks : List Nat) (h : legal ns ks) :
    representatives ns ks ∈ profiles ns := by
  induction ns generalizing ks with
  | nil => cases ks <;> simp_all [legal, representatives, profiles]
  | cons n ns ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      obtain ⟨hk, ht⟩ := h
      exact List.mem_flatMap.mpr ⟨_, representative_mem hk, List.mem_map.mpr ⟨_, ih ks ht, rfl⟩⟩

theorem profile_legal (ns ks : List Nat) (h : ks ∈ profiles ns) : legal ns ks := by
  induction ns generalizing ks with
  | nil =>
    have hks : ks = [] := by simpa [profiles] using h
    subst ks
    trivial
  | cons n ns ih =>
    obtain ⟨k, hk, tail⟩ := List.mem_flatMap.mp h
    obtain ⟨ts, ht, rfl⟩ := List.mem_map.mp tail
    exact ⟨level_le hk, ih ts ht⟩

theorem fits_representatives (ns ks : List Nat) (r : List Demand) (h : legal ns ks)
    (small : ∀ d ∈ r, d.ones ≤ 3 ∧ d.zeros ≤ 3) :
    fits ns (representatives ns ks) r = fits ns ks r := by
  induction ns generalizing ks r with
  | nil => cases ks <;> simp_all [legal, representatives]
  | cons n ns ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      cases r with
      | nil => rfl
      | cons d ds =>
        obtain ⟨hk, ht⟩ := h
        obtain ⟨ho, hz⟩ := small d (by simp)
        change (fitsBlock n (representative n k) d && fits ns (representatives ns ks) ds) = _
        rw [fitsBlock_representative hk d ho hz, ih ks ds ht (fun e he => small e (by simp [he]))]
        rfl

def accepts (ns ks : List Nat) (rows : List (List Demand)) : Bool :=
  rows.all fun r => !(fits ns ks r)

def decideProfiles (ns : List Nat) (rows : List (List Demand)) : Bool :=
  (profiles ns).any fun ks => accepts ns ks rows

theorem profile_readback (ns : List Nat) (rows : List (List Demand))
    (small : ∀ r ∈ rows, ∀ d ∈ r, d.ones ≤ 3 ∧ d.zeros ≤ 3) :
    decideProfiles ns rows = true ↔ ∃ ks, legal ns ks ∧ accepts ns ks rows = true := by
  change (profiles ns).any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨ks, hk, ha⟩
    exact ⟨ks, profile_legal ns ks hk, ha⟩
  · rintro ⟨ks, hk, ha⟩
    refine ⟨_, representatives_mem ns ks hk, List.all_eq_true.mpr ?_⟩
    intro r hr
    rw [fits_representatives ns ks r hk (small r hr)]
    exact List.all_eq_true.mp ha r hr

def counts (blocks : List (List Bool)) : List Nat := blocks.map (List.count true)

theorem raw_counts_legal (blocks : List (List Bool)) :
    legal (blocks.map List.length) (counts blocks) := by
  induction blocks with
  | nil => trivial
  | cons b bs ih => exact ⟨List.count_le_length, ih⟩

theorem counts_realized (ns ks : List Nat) (h : legal ns ks) :
    ∃ bs : List (List Bool), bs.map List.length = ns ∧ counts bs = ks := by
  induction ns generalizing ks with
  | nil =>
    cases ks with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => exact False.elim h
  | cons n ns ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      obtain ⟨hk, ht⟩ := h
      obtain ⟨bs, hs, hc⟩ := ih ks ht
      refine ⟨(List.replicate k true ++ List.replicate (n-k) false) :: bs, ?_, ?_⟩
      · simp [hs, Nat.add_sub_of_le hk]
      · simpa [counts, List.count_replicate] using hc

theorem block_assignment_readback (ns : List Nat) (rows : List (List Demand))
    (small : ∀ r ∈ rows, ∀ d ∈ r, d.ones ≤ 3 ∧ d.zeros ≤ 3) :
    decideProfiles ns rows = true ↔
      ∃ bs : List (List Bool), bs.map List.length = ns ∧ accepts ns (counts bs) rows = true := by
  rw [profile_readback ns rows small]
  constructor
  · rintro ⟨ks, hk, ha⟩
    obtain ⟨bs, hs, hc⟩ := counts_realized ns ks hk
    exact ⟨bs, hs, hc ▸ ha⟩
  · rintro ⟨bs, rfl, ha⟩
    exact ⟨_, raw_counts_legal bs, ha⟩

def normalize (f : Formula) : Formula :=
  (f.map List.eraseDups).filter fun c => !c.any (fun (v, sign) => c.contains (v, !sign))

private theorem dedup_clause (x : Nat → Bool) (c : Clause) :
    evalClause x c.eraseDups = evalClause x c := by
  apply Bool.eq_iff_iff.mpr
  simp [evalClause, List.any_eq_true]

private theorem tautology_true (x : Nat → Bool) (c : Clause)
    (hit : c.any (fun (v, s) => c.contains (v, !s)) = true) : evalClause x c = true := by
  obtain ⟨⟨v, s⟩, hv, hn⟩ := List.any_eq_true.mp hit
  apply List.any_eq_true.mpr
  by_cases hs : x v = s
  · exact ⟨(v, s), hv, by simp [hs]⟩
  · have opposite : x v = !s := by cases hx : x v <;> cases s <;> simp_all
    exact ⟨(v, !s), List.contains_iff_mem.mp hn, by simp [opposite]⟩

theorem normalize_models (f : Formula) (x : Nat → Bool) :
    (normalize f).all (evalClause x) = f.all (evalClause x) := by
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h <;> apply List.all_eq_true.mpr
  · intro c hc
    rw [← dedup_clause x c]
    by_cases ht : c.eraseDups.any (fun (v, s) => c.eraseDups.contains (v, !s)) = true
    · exact tautology_true x c.eraseDups ht
    · exact List.all_eq_true.mp h _ (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, Bool.not_eq.mpr ht⟩)
  · intro c hc
    obtain ⟨mem, _⟩ := List.mem_filter.mp hc
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp mem
    rw [dedup_clause]
    exact List.all_eq_true.mp h _ ho

theorem capacity_original_readback (f : Formula) (b : Bool) (h : Capacity.read? (normalize f) = some b) :
    b = true ↔ ∃ x : Nat → Bool, f.all (evalClause x) = true := by
  simpa only [normalize_models] using Capacity.read_sound (normalize f) b h

def swapName (a b v : Nat) : Nat :=
  if v = a then b else if v = b then a else v

def sameClause (c d : Clause) : Bool :=
  c.all d.contains && d.all c.contains

/-- Two required choices whose every cross pair is excluded by an original binary clause. -/
def hasClash (f : Formula) : Bool :=
  f.any fun c => c.all Prod.snd && f.any fun d =>
    d.all Prod.snd && c.all fun u => d.all fun v => negativePair f u.1 v.1

theorem clash_refutes (f : Formula) (hit : hasClash f = true) (x : Nat → Bool) :
    ¬ f.all (evalClause x) = true := by
  intro hm
  obtain ⟨c, hc, ht⟩ := List.any_eq_true.mp hit
  obtain ⟨cp, hd⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨d, hd, ht⟩ := List.any_eq_true.mp hd
  obtain ⟨dp, cross⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨a, ha, hax⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm c hc)
  obtain ⟨b, hb, hbx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm d hd)
  have apos := List.all_eq_true.mp cp a ha
  have bpos := List.all_eq_true.mp dp b hb
  have ax : x a.1 = true := by simpa [apos] using hax
  have bx : x b.1 = true := by simpa [bpos] using hbx
  have pair := List.all_eq_true.mp (List.all_eq_true.mp cross a ha) b hb
  rcases of_decide_eq_true pair with h | h
  all_goals
    have bad := List.all_eq_true.mp hm _ h
    simp [evalClause, ax, bx] at bad

def interchangeable (f : Formula) (a b : Nat) : Bool :=
  f.all fun c =>
    let image := c.map fun (v, sign) => (swapName a b v, sign)
    f.any (sameClause image)

def exchangeBlocks (f : Formula) : List (List Nat) :=
  let vars := (f.flatMap (fun c => c.map Prod.fst)).eraseDups
  (vars.map (fun a => vars.filter (interchangeable f a))).eraseDups

def demand (block : List Nat) (c : Clause) : Demand :=
  let within := c.filter (fun lit => block.contains lit.1)
  ⟨(within.filter (fun lit => !lit.2)).length, (within.filter Prod.snd).length⟩

/-- The input contract is CNF with at most three literal occurrences per clause.
An empty clause supplies an all-zero demand and rejects every profile. -/
def decideByOrbits (f : Formula) (blocks : List (List Nat)) : Bool :=
  decideProfiles (blocks.map List.length) (f.map fun c => blocks.map (demand · c))

/-- A Walsh character evaluated on a parity bit. -/
def sign (bit : Bool) : Int := if bit then -1 else 1

theorem character_mul (u v : Bool) : sign (u ^^ v) = sign u * sign v := by
  cases u <;> cases v <;> decide

theorem character_sum_out (rest active : Bool) :
    sign rest + sign (rest ^^ active) = (if active then 0 else 2 * sign rest) := by
  cases rest <;> cases active <;> decide

/-- Finite-cube summation specifies the readout independently of its sparse implementation. -/
def cubeSum : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n + 1, f => cubeSum n (fun xs => f (false :: xs)) + cubeSum n (fun xs => f (true :: xs))

theorem marginal_continuation (n : Nat) (f : List Bool → Int) (a : Int) :
    cubeSum n (fun xs => f xs * a) = cubeSum n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [Int.add_mul]
    exact congr (congrArg Int.add (ih (fun xs => f (false :: xs)))) (ih (fun xs => f (true :: xs)))

def witnessCount (n : Nat) (f : List Bool → Bool) : Int :=
  cubeSum n (fun xs => if f xs then 1 else 0)

theorem witnessCount_nonneg (n : Nat) (f : List Bool → Bool) : 0 ≤ witnessCount n f := by
  induction n generalizing f with
  | zero => simp [witnessCount, cubeSum]; split <;> decide
  | succ n ih =>
    exact Int.add_nonneg (ih (fun xs => f (false :: xs))) (ih (fun xs => f (true :: xs)))

theorem positive_iff_witness (n : Nat) (f : List Bool → Bool) :
    0 < witnessCount n f ↔ ∃ xs, xs.length = n ∧ f xs = true := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [witnessCount, cubeSum, h]
  | succ n ih =>
    let f0 := fun xs => f (false :: xs)
    let f1 := fun xs => f (true :: xs)
    change 0 < witnessCount n f0 + witnessCount n f1 ↔ _
    have h0 := witnessCount_nonneg n f0
    have h1 := witnessCount_nonneg n f1
    constructor
    · intro h
      have hor : 0 < witnessCount n f0 ∨ 0 < witnessCount n f1 := by omega
      rcases hor with h | h
      · obtain ⟨xs, hl, hx⟩ := (ih f0).mp h
        exact ⟨false :: xs, by simp [hl], hx⟩
      · obtain ⟨xs, hl, hx⟩ := (ih f1).mp h
        exact ⟨true :: xs, by simp [hl], hx⟩
    · rintro ⟨xs, hl, hx⟩
      cases xs with
      | nil => simp at hl
      | cons b xs =>
        have len : xs.length = n := by simpa using hl
        cases b with
        | false => have := (ih f0).mpr ⟨xs, len, hx⟩; omega
        | true => have := (ih f1).mpr ⟨xs, len, hx⟩; omega

abbrev Mask := List Nat
abbrev Spectrum := List (Mask × Int)

def xorMask (a b : Mask) : Mask :=
  ((a.filter fun v => !b.contains v) ++ (b.filter fun v => !a.contains v)).mergeSort

def addTerm (mask : Mask) (value : Int) : Spectrum → Spectrum
  | [] => if value = 0 then [] else [(mask, value)]
  | (s, a) :: tail =>
    if mask = s then
      if a + value = 0 then tail else (s, a + value) :: tail
    else (s, a) :: addTerm mask value tail

/-- Integer numerator for the clause indicator in the Walsh basis, denominator 2^|c|. -/
def clauseSpectrum (c : Clause) : Spectrum :=
  let corner := c.foldl (fun (terms : Spectrum) (v, polarity) =>
    terms ++ terms.map (fun (s, a) => (xorMask s [v], if polarity then a else -a))) [([], 1)]
  corner.foldl (fun acc (s, a) => addTerm s (-a) acc) [([], (2 : Int) ^ c.length)]

def variables (f : Formula) : List Nat := (f.flatMap (fun c => c.map Prod.fst)).eraseDups

def projectProduct (left right : Spectrum) (live : List Nat) : Spectrum :=
  left.foldl (fun acc (s, a) =>
    right.foldl (fun next (t, b) =>
      let u := xorMask s t
      if u.all live.contains then addTerm u (a * b) next else next) acc) []

def walshEliminate : Formula → Spectrum → Spectrum
  | [], table => table
  | c :: cs, table =>
    walshEliminate cs (projectProduct table (clauseSpectrum c) (variables cs))

def decideByWalsh (f : Formula) : Bool :=
  (walshEliminate f [([], 1)]).any fun (s, a) => s.isEmpty && decide (0 < a)

def frontierWidth (f : Formula) : Nat := go [] f where
  go (seen : List Nat) : Formula → Nat
    | [] => 0
    | c :: cs =>
      let past := (seen ++ c.map Prod.fst).eraseDups
      let future := variables cs
      max (past.filter future.contains).length (go past cs)

/-- One continuation bit per list entry and terminator, one polarity bit per literal,
and the gamma code for its variable name plus one. -/
def encodedLength (f : Formula) : Nat :=
  1 + (f.map (fun c => 2 + (c.map (fun l => 3 + 2 * (l.1 + 1).log2)).sum)).sum

inductive Route where
  | certified (answer : Bool)
  | walsh
  | orbits (blocks : List (List Nat))
  | overLimit

/-- Select the representation without running either exponential fallback. -/
def selectRoute (limit : Option Nat) (f : Formula) : Route :=
  if hasClash f then .certified false else
    match Capacity.read? f with
    | some answer => .certified answer
    | none =>
      let blocks := exchangeBlocks f
      let profileWork := profileCount (blocks.map List.length)
      let walshWork := 4 ^ frontierWidth f
      if limit.any (fun bound => bound < min walshWork profileWork) then .overLimit
      else if walshWork ≤ profileWork then .walsh else .orbits blocks

def runWithLimit (limit : Option Nat) (input : Formula) : Bool :=
  if input.all (fun c => decide (c.length ≤ 3)) then
    let f := normalize input
    match selectRoute limit f with
    | .certified answer => answer
    | .walsh => decideByWalsh f
    | .orbits blocks => decideByOrbits f blocks
    | .overLimit => false
  else false

/-- Exact decision. Failure to obtain a capacity receipt invokes the previous exact solver. -/
def decideCNF (input : Formula) : Bool := runWithLimit none input

/-- A fixed exponent gives one total polynomial-time candidate. Its default decision
outside the budget has a residual, measured against the exact decision above. -/
def clockCandidate (exponent : Nat) (input : Formula) : Bool :=
  runWithLimit (some ((encodedLength input + 2) ^ exponent)) input

def residualRegion (e : Nat) (input : Formula) : Bool :=
  input.all (fun c => decide (c.length ≤ 3)) &&
    match selectRoute (some ((encodedLength input + 2) ^ e)) (normalize input) with
    | .overLimit => true
    | _ => false

theorem region_default (e : Nat) (f : Formula) (h : residualRegion e f = true) :
    clockCandidate e f = false := by
  obtain ⟨arity, route⟩ := Bool.and_eq_true_iff.mp h
  simp only [clockCandidate, runWithLimit, ite_eq_left arity]
  cases hr : selectRoute (some ((encodedLength f + 2) ^ e)) (normalize f) <;> simp_all

namespace Method

def residual {X : Type} (target method : X → Bool) (x : X) : Int :=
  if method x = target x then 0 else 1

def patch {X : Type} (part : X → Option Bool) (base : X → Bool) (x : X) : Bool :=
  match part x with
  | some result => result
  | none => base x

theorem patch_residual {X : Type} (part : X → Option Bool) (target base : X → Bool)
    (sound : ∀ x b, part x = some b → b = target x) (x : X) :
    residual target (patch part base) x =
      if (part x).isSome then 0 else residual target base x := by
  cases h : part x with
  | none => simp [patch, residual, h]
  | some b => simp [patch, residual, h, sound x b h]

theorem orthogonal_repairs {X : Type} (left right : X → Option Bool) (target base : X → Bool)
    (disjoint : ∀ x a b, left x = some a → right x = some b → False) (observations : List X) :
    (observations.map fun x =>
      (residual target (patch left base) x - residual target base x) *
      (residual target (patch right base) x - residual target base x)).sum = 0 := by
  induction observations with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_zero]
    cases ha : left x with
    | none => simp [patch, residual, ha]
    | some a =>
      cases hb : right x with
      | none => simp [patch, residual, hb]
      | some b => exact False.elim (disjoint x a b ha hb)

private theorem finite_counterexamples {D X : Type} (size : X → Nat) (good : D → X → Prop)
    (ds : List D) (bad : ∀ d ∈ ds, ¬ ∀ x, good d x) :
    ∃ n, ∀ d ∈ ds, ∃ x, size x ≤ n ∧ ¬ good d x := by
  classical
  induction ds with
  | nil => exact ⟨0, by simp⟩
  | cons d ds ih =>
    obtain ⟨x, hx⟩ := Classical.not_forall.mp (bad d (by simp))
    obtain ⟨n, hn⟩ := ih (fun e he => bad e (by simp [he]))
    refine ⟨max (size x) n, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨x, Nat.le_max_left _ _, hx⟩
    · obtain ⟨y, hy, hf⟩ := hn e h
      exact ⟨y, Nat.le_trans hy (Nat.le_max_right _ _), hf⟩

/-- The code list is fixed before the tested length bound. -/
theorem bounded_code_iff {D X : Type} (size : X → Nat) (good : D → X → Prop) (codes : List D) :
    (∀ n, ∃ d ∈ codes, ∀ x, size x ≤ n → good d x) ↔
      ∃ d ∈ codes, ∀ x, good d x := by
  classical
  constructor
  · intro lengths
    apply Classical.byContradiction
    intro none
    obtain ⟨n, hn⟩ := finite_counterexamples size good codes
      (fun d hd perfect => none ⟨d, hd, perfect⟩)
    obtain ⟨d, hd, works⟩ := lengths n
    obtain ⟨x, hx, fails⟩ := hn d hd
    exact fails (works x hx)
  · rintro ⟨d, hd, works⟩ n
    exact ⟨d, hd, fun x _ => works x⟩

/-- The third color is the apex color. Its neighbors use one of the other two. -/
theorem recolor_edge (a b : Option Bool) (ac bc : Bool) (ab : a ≠ b)
    (cb : some ac ≠ b) (ad : a ≠ some bc) : a.getD ac ≠ b.getD bc := by
  cases a <;> cases b <;> simp_all

private theorem two_color_step (a b c : Bool) (h : a ≠ b) (j : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem odd_shadow_cycle_refutes (k : Nat) (base : Nat → Option Bool) (shadow : Nat → Bool)
    (closed : base (2*k+1) = base 0) (copies : shadow (2*k+1) = shadow 0)
    (edges : ∀ i, i < 2*k+1 →
      base i ≠ base (i+1) ∧ some (shadow i) ≠ base (i+1) ∧ base i ≠ some (shadow (i+1))) : False := by
  let color := fun i => (base i).getD (shadow i)
  have step (i : Nat) (hi : i < 2*k+1) : color i ≠ color (i+1) := by
    obtain ⟨ab, cb, ad⟩ := edges i hi
    exact recolor_edge _ _ _ _ ab cb ad
  have even (j : Nat) (hj : j ≤ k) : color (2*j) = color 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have eq := two_color_step _ _ _ (step (2*j) (by omega)) (step (2*j+1) (by omega))
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      exact eq.symm.trans (ih (by omega))
  have wraps : color (2*k+1) = color 0 := by simp [color, closed, copies]
  exact step (2*k) (by omega) ((even k (Nat.le_refl _)).trans wraps.symm)

end Method

end GAlgebra.SatReadback
