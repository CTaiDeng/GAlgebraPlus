import GAlgebra.SatModelCode
import GAlgebra.Complexity

namespace GAlgebra.SatReadback.WitnessClock

open GAlgebra.Complexity (Tape Symbol Motion Machine Action)
abbrev Word := List Bool

/-- A serialized program describes an ordinary finite deterministic transition table.
The three entries in a row correspond to a blank, zero and one, respectively. -/
abbrev Instruction := Action Nat
abbrev Row := Instruction × Instruction × Instruction

private def unary : Nat → Word
  | 0 => [false]
  | n+1 => true :: unary n

private def takeNat : Word → Option (Nat × Word)
  | [] => none
  | false::w => some (0,w)
  | true::w => (takeNat w).map fun (n,s) => (n+1,s)

private theorem read_unary (n : Nat) (s : Word) :
    takeNat (unary n ++ s) = some (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,takeNat,ih]

private def symbol : Symbol → Word
  | none => [false]
  | some b => [true,b]

private def takeSymbol : Word → Option (Symbol × Word)
  | false::s => some (none,s)
  | true::b::s => some (some b,s)
  | _ => none

private def dirSymbol : Motion → Symbol
  | .left => none
  | .stay => some false
  | .right => some true

private def readDir : Symbol → Motion
  | none => .left
  | some false => .stay
  | some true => .right

private def putInstruction : Instruction → Word
  | .halt b => [false,b]
  | .move q s dir => true :: unary q ++ symbol s ++ symbol (dirSymbol dir)

private def takeInstruction : Word → Option (Instruction × Word)
  | false::b::w => some (.halt b,w)
  | true::w => do
    let (q,w) ← takeNat w
    let (s,w) ← takeSymbol w
    let (dir,w) ← takeSymbol w
    return (.move q s (readDir dir),w)
  | _ => none

private theorem read_instruction (op : Instruction) (tail : Word) :
    takeInstruction (putInstruction op ++ tail) = some (op,tail) := by
  cases op with
  | halt b => rfl
  | move q s dir =>
    simp only [putInstruction,List.cons_append,List.append_assoc,takeInstruction,read_unary]
    cases s with
    | none => cases dir <;> rfl
    | some b => cases dir <;> rfl

private def putRows : List Row → Word
  | [] => []
  | (u,v,w)::rs => putInstruction u ++ putInstruction v ++ putInstruction w ++ putRows rs

private def takeRows : Nat → Word → Option (List Row × Word)
  | 0, s => some ([],s)
  | n+1, s => do
    let (u,s) ← takeInstruction s
    let (v,s) ← takeInstruction s
    let (w,s) ← takeInstruction s
    let (rs,s) ← takeRows n s
    return ((u,v,w)::rs,s)

private theorem read_rows (rows : List Row) (tail : Word) :
    takeRows rows.length (putRows rows ++ tail) = some (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨u,v,w⟩ := r
    simp [putRows,List.append_assoc,takeRows,read_instruction,ih]

def machineCode (rows : List Row) (advice : Word) : Word :=
  unary rows.length ++ putRows rows ++ advice

def parseMachine (w : Word) : Option (List Row × Word) := do
  let (n,w) ← takeNat w
  takeRows n w

theorem machine_code_readback (rows : List Row) (advice : Word) :
    parseMachine (machineCode rows advice) = some (rows,advice) := by
  simp [machineCode,parseMachine,List.append_assoc,read_unary,read_rows]

private def select (row : Row) : Symbol → Instruction
  | none => row.1
  | some false => row.2.1
  | some true => row.2.2

def simulate (rows : List Row) : Nat → Nat → Tape → Option Bool
  | 0, _, _ => none
  | gas+1, q, t =>
    match rows[q]? with
    | none => none
    | some r =>
      match select r t.head with
      | .halt b => some b
      | .move v s dir => simulate rows gas v (t.writeMove s dir)

private def convert {n : Nat} : Action (Fin n) → Instruction
  | .halt b => .halt b
  | .move q s dir => .move q.val s dir

def table (m : Machine Unit) : List Row :=
  List.ofFn fun q : Fin (m.states+1) =>
    (convert (m.transition q none ()), convert (m.transition q (some false) ()),
      convert (m.transition q (some true) ()))

theorem simulate_table (m : Machine Unit) (gas : Nat) (q : Fin (m.states+1)) (t : Tape) :
    simulate (table m) gas q.val t =
      Complexity.run m (List.replicate gas ()) q t := by
  induction gas generalizing q t with
  | zero => rfl
  | succ gas ih =>
    have inside : q.val < (table m).length := by simp [table]
    rw [simulate,List.getElem?_eq_getElem inside,List.replicate_succ,Complexity.run]
    simp only [table,List.getElem_ofFn]
    cases h : t.head with
    | none =>
      simp only [select]
      cases act : m.transition q none () with
      | halt => rfl
      | move r s dir => exact ih r (t.writeMove s dir)
    | some b =>
      cases b <;> simp only [select] <;>
        (cases act : m.transition q _ () with
         | halt => rfl
         | move r s dir => exact ih r (t.writeMove s dir))

private theorem simulate_more (rows : List Row) (t k q : Nat) (tape : Tape) (b : Bool)
    (hit : simulate rows t q tape = some b) : simulate rows (t+k) q tape = some b := by
  induction t generalizing q tape with
  | zero => simp [simulate] at hit
  | succ t ih =>
    rw [Nat.succ_add,simulate]
    rw [simulate] at hit
    cases row : rows[q]? with
    | none => simp [row] at hit
    | some r =>
      simp only [row] at hit ⊢
      cases op : select r tape.head with
      | halt a => simpa only [op] using hit
      | move v s dir => exact ih v (tape.writeMove s dir) (by simpa only [op] using hit)

private def digits : Nat → Nat → Word
  | 0, _ => []
  | k+1, n => decide (n%2=1) :: digits k (n/2)

def bits (n : Nat) : Word := digits (n.log2+1) n
def value (w : Word) : Nat := w.foldr (fun b v => b.toNat+2*v) 0

private theorem value_digits (k n : Nat) (bound : n < 2^k) : value (digits k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at bound
    have : n=0 := by omega
    subst n
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at bound
    have h := ih (n/2) (by omega)
    change (decide (n%2=1)).toNat + 2*value (digits k (n/2)) = n
    rw [h]
    by_cases odd : n%2=1 <;> simp [odd] <;> omega

theorem bits_value (n : Nat) : value (bits n) = n := by
  apply value_digits
  exact Nat.lt_log2_self

private def field (w : Word) : Word := w.flatMap (fun b => [true,b]) ++ [false]

/-- A self-delimiting formula and queried binary variable name, followed by arbitrary advice. -/
def input (f : Formula) (v : Nat) (advice : Word) : Word :=
  (f.flatMap fun c => true :: ((c.flatMap fun (i,b) => true :: b :: field (bits i)) ++ [false])) ++
    [false] ++ field (bits v) ++ advice

def modelBits (rows : List Row) (advice : Word) (f : Formula) (gas : Nat) :
    List Nat → Option (List Nat)
  | [] => some []
  | v::vs => do
    let b ← simulate rows gas 0 (.input (input f v advice))
    let rest ← modelBits rows advice f gas vs
    return if b then v::rest else rest

private theorem bits_more (r : List Row) (a : Word) (f : Formula) (t k : Nat)
    (vs xs : List Nat) (hit : modelBits r a f t vs = some xs) :
    modelBits r a f (t+k) vs = some xs := by
  induction vs generalizing xs with
  | nil => exact hit
  | cons v vs ih =>
    simp only [modelBits] at hit ⊢
    cases step : simulate r t 0 (.input (input f v a)) with
    | none => simp [step] at hit
    | some b =>
      rw [simulate_more _ _ k _ _ _ step]
      cases tail : modelBits r a f t vs with
      | none => simp [step,tail] at hit
      | some ys => simpa only [ih ys tail] using (by simpa only [step,tail] using hit :
          (do let b ← some b; let rest ← some ys; pure (if b then v::rest else rest)) = some xs)

def direct (f : Formula) (data : Word) : Option (List Nat) :=
  let vs := variables f
  let p := ModelCode.primeFor vs.length
  let s := value data
  let order := ModelCode.order vs p (s%p) (s/p%p) (s/p/p%p) (s/p/p/p%p)
  ModelCode.candidate f order (s/p/p/p/p)

def radix (p a b c d rank : Nat) : Nat := a+p*(b+p*(c+p*(d+p*rank)))

theorem direct_readback (f : Formula) (a b c d j : Nat) (p : Nat)
    (chosen : ModelCode.primeFor (variables f).length = p)
    (ha : a<p) (hb : b<p) (hc : c<p) (hd : d<p) :
    direct f (bits (radix p a b c d j)) =
      ModelCode.candidate f (ModelCode.order (variables f) p a b c d) j := by
  have hp : 0<p := by omega
  simp [direct,chosen,bits_value,radix,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hd,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd]

def checked (f : Formula) (xs : List Nat) : Option (List Nat) :=
  if f.all (evalClause xs.contains) then some xs else none

def trial (f : Formula) (code : Word) (gas : Nat) : Option (List Nat) :=
  if gas=0 then none else
  let raw := match code with
    | [] => none
    | false::data => direct f data
    | true::data => do
      let (rows,advice) ← parseMachine data
      modelBits rows advice f gas (variables f)
  raw.bind (checked f)

theorem trial_sound (f : Formula) (code : Word) (t : Nat) (xs : List Nat)
    (hit : trial f code t = some xs) : ModelCode.Model f xs.contains := by
  unfold trial at hit
  split at hit
  · contradiction
  · obtain ⟨ys,_,ck⟩ := Option.bind_eq_some_iff.mp hit
    unfold checked at ck
    split at ck
    · rename_i yes; cases ck; exact yes
    · contradiction

theorem trial_mono (f : Formula) (code : Word) (t s : Nat) (le : t ≤ s) (xs : List Nat)
    (hit : trial f code t = some xs) : trial f code s = some xs := by
  by_cases zero : t=0
  · simp [trial,zero] at hit
  have pos : s ≠ 0 := by omega
  simp only [trial,zero,pos,ite_false] at hit ⊢
  cases code with
  | nil => exact hit
  | cons tag data =>
    cases tag with
    | false => exact hit
    | true =>
      cases parsed : parseMachine data with
      | none => simp [parsed] at hit
      | some pair =>
        obtain ⟨rows,advice⟩ := pair
        simp only [parsed] at hit ⊢
        change (modelBits rows advice f t (variables f)).bind (checked f) = some xs at hit
        change (modelBits rows advice f s (variables f)).bind (checked f) = some xs
        obtain ⟨ys,h,ok⟩ := Option.bind_eq_some_iff.mp hit
        apply Option.bind_eq_some_iff.mpr
        exact ⟨ys,by simpa [Nat.add_sub_of_le le] using bits_more _ _ _ t (s-t) _ _ h,ok⟩


/-- One node spends a local clock and passes half the credit down each edge. -/
def solve (f : Formula) (u : Word) (budget : Nat) : Option (List Nat) :=
  if budget=0 then none else
    (trial f u budget).orElse fun _ =>
      (solve f (u++[false]) (budget/2)).orElse fun _ => solve f (u++[true]) (budget/2)
termination_by budget
decreasing_by all_goals omega

def Equation (f : Formula) (field : Word → Nat → Option (List Nat)) : Prop :=
  ∀ u B, field u B = if B=0 then none else
    (trial f u B).orElse fun _ =>
      (field (u++[false]) (B/2)).orElse fun _ => field (u++[true]) (B/2)

theorem unique_solution (f : Formula) :
    Equation f (solve f) ∧ ∀ field, Equation f field → field = solve f := by
  refine ⟨fun u B => solve.eq_1 f u B,?_⟩
  intro field eq
  funext u B
  induction B using Nat.strongRecOn generalizing u with
  | ind B ih =>
    rw [eq, solve.eq_1]
    by_cases z : B=0
    · simp [z]
    · simp only [z,ite_false]
      have half : B/2 < B := by omega
      rw [ih _ half,ih _ half]

/-- A suffix pays for its length and for the halting time of its verified output. -/
def Hit (f : Formula) (u : Word) (B : Nat) : Prop :=
  ∃ (s : Word) (t : Nat) (xs : List Nat),
    0 < t ∧ 2^s.length*t ≤ B ∧ trial f (u++s) t = some xs

private theorem scaled (k t B : Nat) : 2^(k+1)*t ≤ B ↔ 2^k*t ≤ B/2 := by
  rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
  omega

private theorem split_hit (f : Formula) (u : Word) (B : Nat) (pos : 0 < B) :
    Hit f u B ↔ (trial f u B).isSome = true ∨
      Hit f (u++[false]) (B/2) ∨ Hit f (u++[true]) (B/2) := by
  constructor
  · rintro ⟨s,t,xs,ht,paid,run⟩
    cases s with
    | nil =>
      simp only [List.length_nil,Nat.pow_zero,Nat.one_mul] at paid
      simp only [List.append_nil] at run
      exact Or.inl (Option.isSome_iff_exists.mpr ⟨xs,trial_mono _ _ _ _ paid _ run⟩)
    | cons b s =>
      have small := (scaled s.length t B).mp paid
      have h : Hit f (u++[b]) (B/2) :=
        ⟨s,t,xs,ht,small,by simpa [List.append_assoc] using run⟩
      cases b
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro yes
    have lift (b : Bool) : Hit f (u++[b]) (B/2) → Hit f u B := by
      rintro ⟨s,t,xs,ht,paid,run⟩
      exact ⟨b::s,t,xs,ht,(scaled _ _ _).mpr paid,by simpa [List.append_assoc] using run⟩
    rcases yes with current | left | right
    · obtain ⟨xs,ok⟩ := Option.isSome_iff_exists.mp current
      exact ⟨[],B,xs,pos,by simp,by simpa using ok⟩
    · exact lift false left
    · exact lift true right

private theorem some_or (x : Option α) (next : Unit → Option α) :
    (x.orElse next).isSome = true ↔ x.isSome = true ∨ (next ()).isSome = true := by
  cases x <;> simp

theorem solution_hit (f : Formula) (u : Word) (B : Nat) :
    (solve f u B).isSome = true ↔ Hit f u B := by
  induction B using Nat.strongRecOn generalizing u with
  | ind B ih =>
    rw [solve.eq_1]
    by_cases z : B=0
    · subst B
      simp only [ite_true,Option.isSome_none,Bool.false_eq_true,false_iff]
      rintro ⟨s,t,xs,ht,paid,_⟩
      have p := Nat.two_pow_pos s.length
      have h := Nat.mul_pos p ht
      omega
    · have half : B/2 < B := by omega
      rw [split_hit _ _ _ (by omega)]
      simp only [z,ite_false,some_or,ih _ half]

theorem solution_sound (f : Formula) (u : Word) (B : Nat) (xs : List Nat)
    (found : solve f u B = some xs) : ModelCode.Model f xs.contains := by
  induction B using Nat.strongRecOn generalizing u with
  | ind B ih =>
    rw [solve.eq_1] at found
    by_cases z : B=0
    · simp [z] at found
    · simp only [z,ite_false] at found
      have half : B/2 < B := by omega
      cases node : trial f u B with
      | some v =>
        simp [node] at found; subst xs; exact trial_sound _ _ _ _ node
      | none =>
        simp only [node,Option.orElse_none] at found
        cases lo : solve f (u++[false]) (B/2) with
        | some v => simp [lo] at found; subst xs; exact ih _ half _ lo
        | none => exact ih _ half _ (by simpa [lo] using found)

/-- Number of positive-budget nodes in the complete search tree, including skipped alternatives. -/
def nodes (B : Nat) : Nat :=
  if B=0 then 0 else 1+2*nodes (B/2)
termination_by B
decreasing_by omega

theorem nodes_bound (B : Nat) : nodes B ≤ 2*B-1 := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    rw [nodes.eq_1]
    by_cases z : B=0
    · simp [z]
    · simp only [z,ite_false]
      have step := ih (B/2) (by omega)
      omega

def cap (d : Nat) (f : Formula) : Nat := (encodedLength f + 2)^d

theorem full_readback (d : Nat) :
    (∀ f : Formula, (∀ c ∈ f, c.length ≤ 3) → (∃ x, ModelCode.Model f x) → Hit f [] (cap d f)) ↔
    (∀ f : Formula, (∀ c ∈ f, c.length ≤ 3) →
       ((solve f [] (cap d f)).isSome = true ↔ ∃ x, ModelCode.Model f x)) := by
  constructor
  · intro cov f width
    constructor
    · intro yes
      obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp yes
      exact ⟨xs.contains,solution_sound _ _ _ _ found⟩
    · intro sat; exact (solution_hit ..).mpr (cov f width sat)
  · intro dec f width sat; exact (solution_hit ..).mp ((dec f width).mpr sat)

private def oneTable : List Row := [(.halt true,.halt true,.halt true)]

private theorem one_bit (t : Tape) : simulate oneTable 1 0 t = some true := by
  simp only [simulate,oneTable,List.getElem?_cons_zero]
  cases h : t.head with
  | none => rfl
  | some b => cases b <;> rfl

private theorem one_model (f : Formula) (vs : List Nat) : modelBits oneTable [] f 1 vs = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [modelBits,one_bit,ih]

/-- A single program with a one-transition clock works for every paired instance. -/
theorem paired_program : ∃ p : Word, ∀ m,
    trial (ModelCode.pairFamily m) p 1 = some (variables (ModelCode.pairFamily m)) := by
  refine ⟨true::machineCode oneTable [],fun m => ?_⟩
  let f := ModelCode.pairFamily m
  have ones : ModelCode.Model f (fun _ => true) :=
    (ModelCode.pairs_model _ _).mpr fun _ _ => ⟨rfl,rfl⟩
  have verify := ModelCode.model_transfer f _ (variables f).contains ones
    (fun v hv => (List.contains_iff_mem.mpr hv).symm)
  change trial f _ 1 = some (variables f)
  simp only [trial,Nat.reduceEqDiff,ite_false,machine_code_readback]
  change (modelBits oneTable [] f 1 (variables f)).bind (checked f) = _
  rw [one_model]
  change (if f.all (evalClause (variables f).contains) then some (variables f) else none) = _
  rw [show f.all (evalClause (variables f).contains) = true from verify]
  rfl

end GAlgebra.SatReadback.WitnessClock
