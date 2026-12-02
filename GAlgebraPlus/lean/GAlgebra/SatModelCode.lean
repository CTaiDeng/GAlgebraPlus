import GAlgebra.SatSignature

namespace GAlgebra.SatReadback.ModelCode

open Eikonal
abbrev Word := List Bool
abbrev Model (f : Formula) (x : Assignment) := f.all (evalClause x) = true

/-- A positive unit can be read from the original clause and the already fixed bits. -/
def forced (f : Formula) (past : List Literal) (v : Nat) : Bool :=
  f.any fun c => c.contains (v,true) &&
    c.all (fun l => l == (v,true) || past.contains (l.1,!l.2))

theorem forced_sound (f : Formula) (x : Assignment) (past : List Literal) (v : Nat)
    (model : Model f x) (fits : Signature.Fits x past) (yes : forced f past v = true) :
    x v = true := by
  obtain ⟨c,hc,cert⟩ := List.any_eq_true.mp yes
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 l hl
  rcases Bool.or_eq_true_iff.mp each with pivot | off
  · obtain rfl : l = (v,true) := beq_iff_eq.mp pivot
    exact beq_iff_eq.mp hit
  · have miss := fits (l.1,!l.2) (List.contains_iff_mem.mp off)
    have same : x l.1 = l.2 := beq_iff_eq.mp hit
    rw [same] at miss
    cases b : l.2 <;> simp [b] at miss

def Critical (f : Formula) (x : Assignment) (v : Nat) (c : Clause) : Prop :=
  c ∈ f ∧ (v,true) ∈ c ∧ ∀ l ∈ c, l ≠ (v,true) → l.1 ≠ v ∧ x l.1 ≠ l.2

private def lower (x : Assignment) (v : Nat) : Assignment :=
  fun i => if i=v then false else x i

theorem critical_clause (f : Formula) (x : Assignment) (v : Nat) (model : Model f x)
    (one : x v = true) (critical : ¬ Model f (lower x v)) : ∃ c, Critical f x v c := by
  have bad : ∃ c ∈ f, evalClause (lower x v) c = false := by
    simpa [Model,List.all_eq_true] using critical
  obtain ⟨c,hc,fails⟩ := bad
  have off (l : Literal) (hl : l ∈ c) : lower x v l.1 ≠ l.2 := by
    intro eq
    have yes : evalClause (lower x v) c = true :=
      List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr eq⟩
    simp_all
  have only (l : Literal) (hl : l ∈ c) (hit : x l.1 = l.2) : l = (v,true) := by
    by_cases same : l.1=v
    · exact Prod.ext same (hit.symm.trans (same ▸ one))
    · exact False.elim ((off l hl) (by simpa [lower,same] using hit))
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
  refine ⟨c,hc,only l hl (beq_iff_eq.mp hit) ▸ hl,fun t ht ne => ⟨?_,fun h => ne (only t ht h)⟩⟩
  intro same
  have other : false ≠ t.2 := by simpa [lower,same] using off t ht
  have pos : t.2 = true := by cases b : t.2 <;> simp_all
  exact ne (Prod.ext same pos)

theorem critical_forces (f : Formula) (x : Assignment) (v : Nat) (c : Clause)
    (crit : Critical f x v c) (past : List Literal)
    (seen : ∀ l ∈ c, l ≠ (v,true) → (l.1,x l.1) ∈ past) : forced f past v = true := by
  apply List.any_eq_true.mpr
  refine ⟨c,crit.1,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr crit.2.1,?_⟩⟩
  apply List.all_eq_true.mpr
  intro l hl
  by_cases same : l = (v,true)
  · simp [same]
  · have miss := (crit.2.2 l hl same).2
    have eq : x l.1 = !l.2 := by cases a : x l.1 <;> cases b : l.2 <;> simp_all
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (eq ▸ seen l hl same)))

def pinned (past : List Literal) (x : Assignment) : List Nat → List Literal
  | [] => past
  | v :: vs => pinned ((v,x v)::past) x vs

def pack (f : Formula) (x : Assignment) (past : List Literal) : List Nat → Word
  | [] => []
  | v :: vs =>
    let tail := pack f x ((v,x v)::past) vs
    if forced f past v then tail else x v :: tail

def unpack (f : Formula) (past : List Literal) : List Nat → Word → Option (List Literal)
  | [], bs => if bs.isEmpty then some past else none
  | v :: vs, bs =>
    if forced f past v then unpack f ((v,true)::past) vs bs
    else match bs with
    | [] => none
    | b::tail => unpack f ((v,b)::past) vs tail

theorem pack_roundtrip (f : Formula) (x : Assignment) (model : Model f x)
    (vs : List Nat) (past : List Literal) (fit : Signature.Fits x past) :
    unpack f past vs (pack f x past vs) = some (pinned past x vs) := by
  induction vs generalizing past with
  | nil => rfl
  | cons v vs ih =>
    have next := ih ((v,x v)::past) (Signature.fits_cons.mpr ⟨rfl,fit⟩)
    cases h : forced f past v with
    | false => simpa only [pack,unpack,pinned,h,ite_false,Bool.false_eq_true] using next
    | true =>
      have value := forced_sound _ _ _ _ model fit h
      simpa only [pack,unpack,pinned,h,ite_true,value] using next

def hits (f : Formula) (x : Assignment) (past : List Literal) : List Nat → Nat
  | [] => 0
  | v::vs => (forced f past v).toNat + hits f x ((v,x v)::past) vs

def price : Word → Nat
  | [] => 0
  | b :: bs => (if b then 3 else 2) + price bs

theorem price_identity (f : Formula) (x : Assignment) (model : Model f x)
    (vs : List Nat) (past : List Literal) (fit : Signature.Fits x past) :
    price (pack f x past vs) + 3 * hits f x past vs = 2 * vs.length + (vs.filter x).length := by
  induction vs generalizing past with
  | nil => rfl
  | cons v vs ih =>
    have tail := ih ((v,x v)::past) (Signature.fits_cons.mpr ⟨rfl,fit⟩)
    cases used : forced f past v with
    | false =>
      cases value : x v <;>
        simp only [hits,pack,used,ite_false,Bool.false_eq_true,value,price,ite_true,
          List.length_cons,List.filter_cons,Bool.toNat_false] at tail ⊢ <;> omega
    | true =>
      have value := forced_sound _ _ _ _ model fit used
      simp only [hits,pack,used,ite_true,value,List.length_cons,List.filter_cons,Bool.toNat_true] at tail ⊢
      omega

/-- Counts of binary words of cost at most k, k+1 and k+2, evaluated in linear
many additions of integers with O(k+1) bits. -/
private def counts : Nat → Nat × Nat × Nat
  | 0 => (1,1,2)
  | k+1 => let (a,b,c) := counts k; (b,c,1+b+a)

def count (k : Nat) : Nat := (counts k).1

theorem count_step (k : Nat) : count (k+3) = 1 + count (k+1) + count k := by
  simp only [count,counts]

def rank (k : Nat) : Word → Nat
  | [] => 0
  | false::bs => 1 + rank (k-2) bs
  | true::bs => 1 + count (k-2) + rank (k-3) bs

/-- Indices enumerate the empty word, then the zero branch, then the one branch. -/
def unrank (k j : Nat) : Option Word :=
  if j = 0 then some []
  else if k < 2 then none
  else if j ≤ count (k-2) then (unrank (k-2) (j-1)).map (false :: ·)
  else if k < 3 then none
  else (unrank (k-3) (j-1-count (k-2))).map (true :: ·)
termination_by k

private theorem count_pos (k : Nat) : 0 < count k := by
  match k with
  | 0 | 1 | 2 => decide
  | k+3 => rw [count_step]; omega

theorem rank_readback (bs : Word) (k : Nat) (fits : price bs ≤ k) :
    rank k bs < count k ∧ unrank k (rank k bs) = some bs := by
  induction bs generalizing k with
  | nil => exact ⟨count_pos k,by simp [rank,unrank]⟩
  | cons b bs ih =>
    cases b with
    | false =>
      have room : 2 + price bs ≤ k := fits
      have ⟨lo,eq⟩ := ih (k-2) (by omega)
      constructor
      · change 1 + rank (k-2) bs < count k
        match k with
        | 0 | 1 => omega
        | 2 => change 1 + rank 0 bs < 2; change rank 0 bs < 1 at lo; omega
        | k+3 =>
          rw [count_step]
          change rank (k+1) bs < count (k+1) at lo
          change 1 + rank (k+1) bs < 1 + count (k+1) + count k
          have := count_pos k
          omega
      · rw [rank,unrank]
        simp [show ¬ k < 2 by omega, show 1 + rank (k-2) bs ≤ count (k-2) by omega,
          show 1 + rank (k-2) bs - 1 = rank (k-2) bs by omega,eq]
    | true =>
      have room : 3 + price bs ≤ k := fits
      have ⟨lo,eq⟩ := ih (k-3) (by omega)
      constructor
      · change 1 + count (k-2) + rank (k-3) bs < count k
        obtain ⟨k',rfl⟩ : ∃ k', k = k'+3 := ⟨k-3,by omega⟩
        rw [count_step]; simpa using Nat.add_lt_add_left lo (1+count (k'+1))
      · rw [rank,unrank]
        simp [show ¬ k < 2 by omega,show ¬ k < 3 by omega,
          show ¬ (1 + count (k-2) + rank (k-3) bs ≤ count (k-2)) by omega,
          show 1 + count (k-2) + rank (k-3) bs - 1 - count (k-2) = rank (k-3) bs by omega,eq]

/-- A point at infinity is represented by p. Names are first replaced by their
dense positions; sparse original names are recovered after sorting. -/
private def key (p a b c d i : Nat) : Nat :=
  let den := (c*i+d)%p
  if den=0 then p else
    let inv := (List.range p).find? (fun u => (den*u)%p == 1)
    (((a*i+b)%p)*inv.getD 0)%p

private def prime (p : Nat) : Bool :=
  2 ≤ p && ((List.range (p-2)).all (fun j => p%(j+2) != 0))

def primeFor (n : Nat) : Nat :=
  let m := max 2 n
  ((List.range (m+1)).map (m+·) |>.find? prime).getD 2

def order (vs : List Nat) (p a b c d : Nat) : List Nat :=
  let items := vs.zipIdx.map fun (v,i) => (key p a b c d i,v)
  (items.mergeSort (fun l r => l.1 ≤ r.1)).map Prod.snd

theorem order_perm (vs : List Nat) (p a b c d : Nat) :
    (order vs p a b c d).Perm vs := by
  unfold order
  apply List.Perm.trans (List.Perm.map _ (List.mergeSort_perm ..))
  simp [List.map_map,Function.comp_def]

def readPins (p : List Literal) : Assignment := fun v => p.contains (v,true)

def candidate (f : Formula) (vs : List Nat) (j : Nat) : Option (List Nat) := do
  let bs ← unrank (2*vs.length) j
  let p ← unpack f [] vs bs
  let x := readPins p
  if f.all (evalClause x) then some ((variables f).filter x) else none

theorem model_transfer (f : Formula) (x y : Assignment) (model : Model f x)
    (eq : ∀ v ∈ variables f, x v = y v) : Model f y := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
  have mem : l.1 ∈ variables f := by
    simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    exact ⟨c,hc,l,hl,rfl⟩
  exact List.any_eq_true.mpr ⟨l,hl,by change (y l.1 == l.2) = true; rw [← eq _ mem]; exact hit⟩

private theorem pinned_list (vs : List Nat) (x : Assignment) (past : List Literal) :
    pinned past x vs = (vs.reverse.map (fun v => (v,x v))) ++ past := by
  induction vs generalizing past with
  | nil => rfl
  | cons v vs ih => simp [pinned,ih,List.append_assoc]

theorem candidate_of_hits (f : Formula) (vs : List Nat) (x : Assignment) (hx : Model f x)
    (covers : ∀ v ∈ variables f, v ∈ vs)
    (enough : (vs.filter x).length ≤ 3*hits f x [] vs) :
    ∃ j < count (2*vs.length), ∃ xs, candidate f vs j = some xs ∧ Model f xs.contains := by
  have emptyPins : Signature.Fits x [] := by simp [Signature.Fits]
  have havePrice := price_identity f x hx vs [] emptyPins
  have room : price (pack f x [] vs) ≤ 2*vs.length := by omega
  obtain ⟨size,reads⟩ := rank_readback _ _ room
  let y := readPins (pinned [] x vs)
  have eq (v : Nat) (hv : v ∈ variables f) : y v = x v := by
    have listed := covers v hv
    cases h : x v with
    | false =>
      simp [y,readPins,pinned_list]
      rintro a _ rfl
      exact h
    | true =>
      apply List.contains_iff_mem.mpr
      simp only [pinned_list,List.append_nil,List.mem_map,List.mem_reverse]
      exact ⟨v,listed,by simp [h]⟩
  have hy := model_transfer f x y hx (fun v hv => (eq v hv).symm)
  refine ⟨_,size,(variables f).filter y,?_,?_⟩
  · unfold candidate
    rw [reads]
    change (unpack f [] vs (pack f x [] vs)).bind _ = _
    rw [pack_roundtrip f x hx vs [] emptyPins]
    change (if f.all (evalClause y) then some ((variables f).filter y) else none) = _
    rw [show f.all (evalClause y) = true from hy]
    rfl
  · apply model_transfer f y _ hy
    intro v hv
    cases h : y v <;> simp [hv,h]

/-- Existence of a coordinatewise minimal positive model is a finite descent on
a given model, independent of the decoder or the program clock. -/
private theorem minimal_on (f : Formula) (s : List Nat) (model : Model f s.contains) :
    ∃ x, Model f x ∧ ∀ v, x v = true → ∃ c, Critical f x v c := by
  classical
  by_cases reducible : ∃ v ∈ s, Model f (lower s.contains v)
  · obtain ⟨v,hv,ok⟩ := reducible
    let t := s.filter (· != v)
    have same : t.contains = lower s.contains v := by
      funext i; by_cases eq : i=v <;> simp [t,lower,eq]
    have shorter : t.length < s.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simp⟩
    exact minimal_on f t (same ▸ ok)
  · refine ⟨s.contains,model,fun v h => critical_clause _ _ _ model h ?_⟩
    intro ok; exact reducible ⟨v,List.contains_iff_mem.mp h,ok⟩
termination_by s.length

theorem exists_critical_model (f : Formula) (sat : ∃ x, Model f x) :
    ∃ x, Model f x ∧ ∀ v, x v = true → ∃ c, Critical f x v c := by
  obtain ⟨x,hx⟩ := sat
  let s := (variables f).filter x
  apply minimal_on f s
  exact model_transfer f x _ hx fun v hv => by cases h : x v <;> simp [s,hv,h]

/-- Forcing at least one third of the true coordinates suffices for the global token budget. -/
theorem price_bound (f : Formula) (x : Assignment) (model : Model f x) (vs : List Nat)
    (coverage : (vs.filter x).length ≤ 3*hits f x [] vs) :
    price (pack f x [] vs) ≤ 2*vs.length := by
  have id := price_identity f x model vs [] (by simp [Signature.Fits])
  omega

/-- Each successful model is reconstructed on the actual input variables. -/
theorem candidate_sound (f : Formula) (vs : List Nat) (j : Nat) (xs : List Nat)
    (found : candidate f vs j = some xs) : Model f xs.contains := by
  unfold candidate at found
  cases h : unrank (2*vs.length) j with
  | none => simp [h] at found
  | some bs =>
    cases h' : unpack f [] vs bs with
    | none => simp [h,h'] at found
    | some pins =>
      simp [h,h'] at found
      obtain ⟨ok,eq⟩ := found
      subst xs
      apply model_transfer f _ _ (List.all_eq_true.mpr ok)
      intro v hv
      cases b : readPins pins v <;> simp [hv,b]

private def scan (g : Nat → Option α) : Nat → Option α
  | 0 => none
  | n+1 => match g n with
    | some x => some x
    | none => scan g n

private theorem scan_hit (g : Nat → Option α) (bound : Nat) :
    (scan g bound).isSome = true ↔ ∃ i < bound, (g i).isSome = true := by
  induction bound with
  | zero => simp [scan]
  | succ bound ih =>
    cases top : g bound with
    | some a => exact ⟨fun _ => ⟨bound,by omega,by simp [top]⟩,fun _ => by simp [scan,top]⟩
    | none =>
      simp only [scan,top,ih]
      constructor
      · rintro ⟨i,hi,yes⟩; exact ⟨i,by omega,yes⟩
      · rintro ⟨i,hi,yes⟩
        by_cases eq : i=bound
        · simp [eq,top] at yes
        · exact ⟨i,by omega,yes⟩

/-- Iterate in finite mixed radix with one current tuple and one weighted-word index. -/
def findModel (f : Formula) : Option (List Nat) :=
  let vs := variables f
  let p := primeFor vs.length
  let limit := count (2*vs.length)
  scan (fun a => scan (fun b => scan (fun c => scan (fun d =>
    scan (candidate f (order vs p a b c d)) limit) p) p) p) p

theorem findModel_hit (f : Formula) :
    (findModel f).isSome = true ↔
      let vs := variables f
      let p := primeFor vs.length
      ∃ a < p, ∃ b < p, ∃ c < p, ∃ d < p, ∃ j < count (2*vs.length),
        (candidate f (order vs p a b c d) j).isSome = true := by
  simp only [findModel,scan_hit]

def pairBlock (a b : Nat) : Formula :=
  [[(a,false),(b,true)],[(a,true),(b,false)],[(a,true),(b,true)]]

def pairFamily (m : Nat) : Formula := (List.range m).flatMap fun i => pairBlock (2*i) (2*i+1)

theorem pair_model (x : Assignment) (a b : Nat) :
    Model (pairBlock a b) x ↔ x a = true ∧ x b = true := by
  cases ha : x a <;> cases hb : x b <;> simp [Model,pairBlock,evalClause,ha,hb]

theorem pairs_model (x : Assignment) (m : Nat) :
    Model (pairFamily m) x ↔ ∀ i < m, x (2*i) = true ∧ x (2*i+1) = true := by
  simp only [Model,pairFamily,List.all_flatMap,List.all_eq_true,List.mem_range]
  exact forall_congr' fun i => forall_congr' fun _ => by
    simpa only [Model,List.all_eq_true] using pair_model x (2*i) (2*i+1)

theorem pairs_unforced (m v : Nat) : forced (pairFamily m) [] v = false := by
  simp only [pairFamily,forced,List.any_flatMap,List.any_eq_false,List.mem_range]
  intro i _
  by_cases a : v=2*i <;> by_cases b : v=2*i+1 <;>
    simp_all [pairBlock,Nat.add_comm]

theorem first_positive_rank (k j : Nat) (s : Word) (hit : unrank k j = some (true::s)) :
    count (k-2) < j := by
  rw [unrank] at hit
  split at hit
  · simp at hit
  split at hit
  · cases hit
  split at hit
  · cases u : unrank (k-2) (j-1) <;> simp [u] at hit
  · omega

private theorem preserves_unvisited (f : Formula) (vs : List Nat) (v : Nat) (fresh : v ∉ vs)
    (past pins : List Literal) (bs : Word) (read : unpack f past vs bs = some pins) :
    readPins pins v = readPins past v := by
  induction vs generalizing past bs with
  | nil =>
    simp [unpack] at read
    obtain ⟨_,rfl⟩ := read
    rfl
  | cons a vs ih =>
    have ne : v ≠ a := fun h => fresh (h ▸ List.mem_cons_self)
    have tail : v ∉ vs := fun h => fresh (List.mem_cons_of_mem _ h)
    have next (b : Bool) (s : Word) (ok : unpack f ((a,b)::past) vs s = some pins) :
        readPins pins v = readPins past v := by
      rw [ih tail _ s ok]
      simp [readPins,ne]
    cases unit : forced f past a with
    | true => exact next true bs (by simpa only [unpack,unit,ite_true] using read)
    | false =>
      cases bs with
      | nil => simp [unpack,unit] at read
      | cons b s => exact next b s (by simpa only [unpack,unit,Bool.false_eq_true,ite_false] using read)

/-- If the first variable is true in every model but is not syntactically a unit,
all verified ranks pass the entire zero branch of the bounded word dictionary. -/
theorem candidate_first_rank (f : Formula) (v : Nat) (vs : List Nat) (j : Nat)
    (all : ∀ x, Model f x → x v = true) (unforced : forced f [] v = false)
    (fresh : v ∉ vs) (found : (candidate f (v::vs) j).isSome = true) :
    count (2*(v::vs).length-2) < j := by
  let k := 2*(v::vs).length
  cases word : unrank k j with
  | none =>
    unfold candidate at found
    rw [show unrank (2*(v::vs).length) j = none from word] at found
    contradiction
  | some bs =>
    cases bs with
    | nil =>
      have no : candidate f (v::vs) j = none := by
        unfold candidate
        rw [show unrank (2*(v::vs).length) j = some [] from word]
        simp [unpack,unforced]
      simp [no] at found
    | cons b tail =>
      cases b with
      | true => exact first_positive_rank k j tail word
      | false =>
        unfold candidate at found
        rw [show unrank (2*(v::vs).length) j = some (false::tail) from word] at found
        cases p : unpack f [(v,false)] vs tail with
        | none => simp [unpack,unforced,p] at found
        | some pins =>
          have model : Model f (readPins pins) := by simpa [unpack,unforced,p,Model] using found
          have both := all _ model
          have neg := preserves_unvisited f vs v fresh [(v,false)] pins tail p
          rw [both] at neg
          simp [readPins] at neg

end GAlgebra.SatReadback.ModelCode
