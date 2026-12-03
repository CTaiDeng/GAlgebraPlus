import GAlgebra.SatWitnessClock

namespace GAlgebra.SatReadback.Hamming

open Eikonal
abbrev Word := List Bool
abbrev Model := ModelCode.Model

def words : Nat → List Word
  | 0 => [[]]
  | k+1 => let prev := words k; prev.map (false::·) ++ prev.map (true::·)

theorem words_spec (k : Nat) (s : Word) : s ∈ words k ↔ s.length = k := by
  induction k generalizing s with
  | zero => simp [words]
  | succ k ih =>
    cases s with
    | nil => simp [words]
    | cons b s => cases b <;> simp [words,ih]

theorem words_card (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

/-- The binary dot product gives the sign of one Walsh row on one address. -/
def rowBit : Word → Word → Bool
  | i::r, j::s => (i && j) ^^ rowBit r s
  | _, _ => false

private def signed (b : Bool) (z : Int) : Int := if b then -z else z

def total : Nat → (Word → Int) → Int
  | 0, x => x []
  | k+1, x => total k (fun c => x (false::c)) + total k (fun c => x (true::c))

def transform (x : Word → Int) : Word → Int
  | [] => x []
  | bit::r =>
    transform (fun a => x (false::a)) r + signed bit (transform (fun a => x (true::a)) r)

private theorem total_add (k : Nat) (f g : Word → Int) :
    total k (fun s => f s + g s) = total k f + total k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun s => f (false::s)) (fun s => g (false::s)),
        ih (fun s => f (true::s)) (fun s => g (true::s))]
    omega

private theorem total_neg (k : Nat) (f : Word → Int) :
    total k (fun s => -f s) = -total k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun s => f (false::s)),ih (fun s => f (true::s))]
    omega

private theorem total_double (k : Nat) (f : Word → Int) :
    total k (fun s => 2*f s) = 2*total k f := by
  simpa only [Int.two_mul] using total_add k f f

private theorem total_list (k : Nat) (f : Word → Int) :
    total k f = ((words k).map f).sum := by
  induction k generalizing f with
  | zero => simp [total,words]
  | succ k ih => simp [total,words,ih,List.map_map,Function.comp_def]

theorem transform_readback (r : Word) (x : Word → Int) :
    transform x r = total r.length (fun c => signed (rowBit r c) (x c)) := by
  induction r generalizing x with
  | nil => rfl
  | cons b r ih =>
    cases b with
    | false =>
      simp only [List.length_cons,total,transform,signed,Bool.false_eq_true,ite_false,
        rowBit,Bool.false_and,Bool.false_xor]
      rw [ih (fun c => x (false::c)),ih (fun c => x (true::c))]
      rfl
    | true =>
      have neg (a : Word) : signed (!rowBit r a) (x (true::a)) =
          -signed (rowBit r a) (x (true::a)) := by cases rowBit r a <;> simp [signed]
      simp only [List.length_cons,total,transform,rowBit,Bool.true_and,Bool.false_xor,Bool.true_xor,neg]
      rw [total_neg]
      rw [ih (fun c => x (false::c)),ih (fun c => x (true::c))]
      rfl

private theorem parallelogram (a b : Int) :
    (a+b)*(a+b) + (a-b)*(a-b) = 2*(a*a+b*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

theorem parseval (k : Nat) (f : Word → Int) :
    total k (fun r => transform f r * transform f r) = (2:Int)^k * total k (fun c => f c * f c) := by
  induction k generalizing f with
  | zero => simp [total,transform]
  | succ k ih =>
    let left := fun a => f (false::a)
    let right := fun a => f (true::a)
    change total k (fun r => (transform left r + transform right r)*(transform left r + transform right r)) +
      total k (fun r => (transform left r + -transform right r)*(transform left r + -transform right r)) = _
    rw [← total_add]
    simp only [← Int.sub_eq_add_neg,parallelogram,total_double,total_add]
    rw [ih left,ih right]
    simp only [total,left,right,Int.pow_succ,Int.mul_add,Int.mul_comm ((2:Int)^k) 2,Int.mul_assoc]

private theorem total_lt (k : Nat) (f : Word → Int) (bound : Int)
    (small : ∀ s ∈ words k, f s < bound) : total k f < (2:Int)^k * bound := by
  induction k generalizing f with
  | zero => simpa [total] using small [] (by simp [words])
  | succ k ih =>
    have l := ih (fun s => f (false::s)) (fun s hs => small (false::s) (by simp [words,hs]))
    have r := ih (fun s => f (true::s)) (fun s hs => small (true::s) (by simp [words,hs]))
    simp only [total,Int.pow_succ,Int.mul_comm ((2:Int)^k) 2,Int.mul_assoc]
    omega

theorem large_direction (k : Nat) (f : Word → Int) :
    ∃ r ∈ words k, total k (fun c => f c * f c) ≤ transform f r * transform f r := by
  classical
  apply Classical.byContradiction
  intro bad
  have small (r : Word) (hr : r ∈ words k) :
      transform f r * transform f r < total k (fun c => f c * f c) := by
    have h : ¬ total k (fun c => f c * f c) ≤ transform f r * transform f r := fun h => bad ⟨r,hr,h⟩
    omega
  have wrong := total_lt k _ _ small
  rw [parseval] at wrong
  exact (Int.lt_irrefl _) wrong

def centers (k : Nat) : List Word :=
  let points := words k
  points.flatMap fun r =>
    let row := points.map (rowBit r)
    [row,row.map (!·)]

def rowOf (vs : List Nat) (w : Word) : Assignment := fun v => w[vs.idxOf v]?.getD false

def dist (vs : List Nat) (x y : Assignment) : Nat :=
  (vs.filter fun v => x v != y v).length

private theorem drop_flip (vs : List Nat) (x y : Assignment) (v : Nat) (different : x v ≠ y v) :
    dist vs (Eikonal.flip v x) y + vs.count v = dist vs x y := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    by_cases eq : a=v
    · subst a
      cases hx : x v <;> cases hy : y v <;>
        simp_all [dist,Eikonal.flip] <;> omega
    · cases hx : x a <;> cases hy : y a <;>
        simp [dist,Eikonal.flip,eq,hx,hy] at ih ⊢ <;> omega

def ball (f : Formula) (scope : List Nat) : Nat → Assignment → Option (List Nat)
  | radius, x =>
    match f.find? (fun c => !evalClause x c) with
    | none => some (scope.filter x)
    | some c =>
      match radius with
      | 0 => none
      | k+1 => c.findSome? (fun l => ball f scope k (Eikonal.flip l.1 x))

private theorem var_in (f : Formula) (c : Clause) (l : Literal) (hc : c ∈ f) (hl : l ∈ c) :
    l.1 ∈ variables f := by
  simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
  exact ⟨c,hc,l,hl,rfl⟩

theorem ball_sound (f : Formula) (x : Assignment) (k : Nat) (xs : List Nat)
    (found : ball f (variables f) k x = some xs) : Model f xs.contains := by
  induction k generalizing x with
  | zero | succ _ _ =>
    rw [ball] at found
    split at found
    next no =>
      cases found
      have model : Model f x := by simpa [Model,List.find?_eq_none] using no
      exact ModelCode.model_transfer f x _ model (fun v hv => by cases h : x v <;> simp [hv,h])
    next c hc =>
      first | contradiction | (
        obtain ⟨l,_,hit⟩ := List.exists_of_findSome?_eq_some found
        exact ‹∀ z, ball f (variables f) _ z = some xs → Model f xs.contains› _ hit)

theorem ball_complete (f : Formula) (x y : Assignment) (k : Nat) (model : Model f y)
    (near : dist (variables f) x y ≤ k) : (ball f (variables f) k x).isSome = true := by
  induction k generalizing x with
  | zero | succ _ _ =>
    rw [ball]
    split
    next => rfl
    next c bad =>
      have hc := List.mem_of_find?_eq_some bad
      have off : evalClause x c = false := by simpa using List.find?_some bad
      obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
      have miss : x l.1 ≠ y l.1 := by
        intro eq
        have yes : evalClause x c = true :=
          List.any_eq_true.mpr ⟨l,hl,by change (x l.1 == l.2) = true; rw [eq]; exact good⟩
        simp_all
      have shorter := drop_flip (variables f) x y l.1 miss
      have positive := List.count_pos_iff.mpr (var_in f c l hc hl)
      first | omega | (
        change (c.findSome? (fun l => ball f (variables f) _ (Eikonal.flip l.1 x))).isSome = true
        rw [List.isSome_findSome?]
        apply List.any_eq_true.mpr
        refine ⟨l,hl,?_⟩
        exact ‹∀ z, dist (variables f) z y ≤ _ → (ball f (variables f) _ z).isSome = true› _ (by omega))

/-- Distance of equal-length bit strings; unused suffix bits also count on malformed input. -/
def wordDist : Word → Word → Nat
  | [], w => w.length
  | _::s, [] => s.length+1
  | a::s, b::t => (a != b).toNat + wordDist s t

private theorem word_self (w : Word) : wordDist w w = 0 := by
  induction w with
  | nil => rfl
  | cons b s ih => simp [wordDist,ih]

private theorem word_append (a b c d : Word) (length : a.length=b.length) :
    wordDist (a++c) (b++d) = wordDist a b + wordDist c d := by
  induction a generalizing b with
  | nil =>
    obtain rfl : b=[] := by simpa using length.symm
    simp [wordDist]
  | cons bit a ih =>
    cases b with
    | nil => simp at length
    | cons bit' b => simp [wordDist,ih b (by simpa using length),Nat.add_assoc]

private def lookup : List Nat → Word → Assignment
  | v::vs, b::bs => fun i => if i=v then b else lookup vs bs i
  | _, _ => fun _ => false

private theorem dist_congr (vs : List Nat) (x z y : Assignment) (same : ∀ v ∈ vs, x v=z v) :
    dist vs x y = dist vs z y := by
  unfold dist
  exact congrArg List.length (List.filter_congr fun v hv => by rw [same v hv])

private theorem lookup_distance (vs : List Nat) (w : Word) (y : Assignment)
    (len : w.length=vs.length) (uniq : vs.Nodup) :
    dist vs (lookup vs w) y = wordDist w (vs.map y) := by
  induction vs generalizing w with
  | nil => have emp : w=[] := by simpa using len
           subst w; rfl
  | cons v vs ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have nodup := List.nodup_cons.mp uniq
      have eq := dist_congr vs (lookup (v::vs) (b::w)) (lookup vs w) y fun a ha => by
        have ne : a ≠ v := fun h => nodup.1 (h ▸ ha)
        simp [lookup,ne]
      have tail := (ih w (by simpa using len) nodup.2).symm
      simp only [List.map_cons,wordDist,tail,← eq]
      cases hb : b <;> cases hv : y v <;> simp [dist,lookup,hv,Nat.add_comm]

private def best (pool : List Word) (score : Word → Nat) (first : Word) : Word :=
  pool.foldl (fun old w => if score old < score w then w else old) first

private def coverLoop (rad : Nat) (cube : List Word) : Nat → List Word → List Word
  | 0, remaining => remaining
  | _+1, [] => []
  | steps+1, x::xs =>
    let rest := x::xs
    let c := best cube (fun w => (rest.filter (fun v => wordDist w v ≤ rad)).length) x
    c :: coverLoop rad cube steps (rest.filter (fun v => rad < wordDist c v))

private theorem best_mem (pool : List Word) (score : Word → Nat) (x : Word) :
    best pool score x ∈ x::pool := by
  induction pool generalizing x with
  | nil => simp [best]
  | cons w ws ih =>
    change best ws score (if score x < score w then w else x) ∈ x::w::ws
    split <;> rename_i h
    · have := ih w; simp_all
    · rcases List.mem_cons.mp (ih x) with same | rest
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)

private theorem cover_preserves (cube : List Word) (r steps : Nat) (rest : List Word)
    (sub : ∀ w ∈ rest, w ∈ cube) :
    (∀ c ∈ coverLoop r cube steps rest, c ∈ cube) ∧
    (∀ x ∈ rest, ∃ c ∈ coverLoop r cube steps rest, wordDist c x ≤ r) := by
  induction steps generalizing rest with
  | zero => exact ⟨sub,fun x hx => ⟨x,hx,by simp [word_self]⟩⟩
  | succ steps ih =>
    cases rest with
    | nil => simp [coverLoop]
    | cons v vs =>
      let c := best cube (fun w => ((v::vs).filter (fun x => wordDist w x ≤ r)).length) v
      let remaining := (v::vs).filter (fun x => r < wordDist c x)
      have mem : c ∈ cube := by
        have loc : c ∈ v::cube := best_mem cube _ v
        rcases List.mem_cons.mp loc with first | ok
        · rw [first]; exact sub v List.mem_cons_self
        · exact ok
      have ⟨inside,cover⟩ := ih remaining (fun x h => sub x (List.mem_filter.mp h).1)
      change (∀ a ∈ c::coverLoop r cube steps remaining, a ∈ cube) ∧
        (∀ x ∈ v::vs, ∃ a ∈ c::coverLoop r cube steps remaining, wordDist a x ≤ r)
      constructor
      · intro a ha; rcases List.mem_cons.mp ha with rfl | tail
        · exact mem
        · exact inside a tail
      · intro x hx
        by_cases close : wordDist c x ≤ r
        · exact ⟨c,List.mem_cons_self,close⟩
        · obtain ⟨a,ha,small⟩ := cover x (List.mem_filter.mpr ⟨hx,by simpa using Nat.lt_of_not_ge close⟩)
          exact ⟨a,List.mem_cons_of_mem _ ha,small⟩

def blockTable (b : Nat) : List Word := let cube := words b; coverLoop (b/4) cube cube.length cube

theorem block_cover (b : Nat) (target : Word) (size : target.length=b) :
    ∃ w ∈ blockTable b, w.length=b ∧ wordDist w target ≤ b/4 := by
  have pair := cover_preserves (words b) (b/4) (words b).length (words b) (fun _ h => h)
  obtain ⟨w,hw,near⟩ := pair.2 target ((words_spec ..).mpr size)
  exact ⟨w,hw,(words_spec ..).mp (pair.1 w hw),near⟩

inductive Joined : List (List Word) → Word → Prop
  | nil : Joined [] []
  | cons {row rows s t} : s ∈ row → Joined rows t → Joined (row::rows) (s++t)

private def visit (g : Word → Option (List Nat)) : List (List Word) → Word → Option (List Nat)
  | [], p => g p
  | row::rows, p => row.findSome? (fun w => visit g rows (p++w))

private theorem visit_complete (g : Word → Option (List Nat)) (rows : List (List Word)) (p v : Word)
    (covered : Joined rows v) (hit : (g (p++v)).isSome = true) : (visit g rows p).isSome = true := by
  induction covered generalizing p with
  | nil => simpa [visit] using hit
  | @cons row rows s t hs _ ih =>
    simp only [visit,List.isSome_findSome?,List.any_eq_true]
    exact ⟨s,hs,ih (p++s) (by simpa [List.append_assoc] using hit)⟩

private theorem visit_sound {P : List Nat → Prop} (g : Word → Option (List Nat)) (ok : ∀ w xs, g w = some xs → P xs)
    (rows : List (List Word)) (p : Word) (xs : List Nat) (hit : visit g rows p = some xs) : P xs := by
  induction rows generalizing p with
  | nil => exact ok p xs hit
  | cons row rows ih =>
    obtain ⟨w,_,found⟩ := List.exists_of_findSome?_eq_some hit
    exact ih (p++w) found

private theorem blocks_near (b s h : Nat) (x : Word) (size : x.length=h*b+s) :
    ∃ w, Joined (List.replicate h (blockTable b) ++ [words s]) w ∧
         w.length=x.length ∧ wordDist w x ≤ h*(b/4) := by
  induction h generalizing x with
  | zero =>
    have len : x.length=s := by simpa using size
    refine ⟨x,?_,rfl,by simp [word_self]⟩
    simpa using (Joined.cons ((words_spec ..).mpr len) Joined.nil)
  | succ h ih =>
    have many : b ≤ x.length := by rw [size,Nat.succ_mul]; omega
    have len : (x.take b).length=b := by simp [List.length_take,Nat.min_eq_left many]
    obtain ⟨head,available,headLen,near⟩ := block_cover b (x.take b) len
    have tailLen : (x.drop b).length=h*b+s := by rw [List.length_drop,size,Nat.succ_mul]; omega
    obtain ⟨tail,joined,ts,small⟩ := ih (x.drop b) tailLen
    refine ⟨head++tail,by simpa [List.replicate_succ] using Joined.cons available joined,?_,?_⟩
    · simp [headLen,ts,List.length_drop]; omega
    · have split := word_append head (x.take b) tail (x.drop b) (headLen.trans len.symm)
      rw [List.take_append_drop] at split
      rw [split,Nat.succ_mul]; omega

/-- All original variables are in the search. The last incomplete block is enumerated exactly. -/
def solve (f : Formula) : Option (List Nat) :=
  let vs := variables f
  let b := max 1 (vs.length+1).log2
  let h := vs.length / b
  let groups := List.replicate h (blockTable b) ++ [words (vs.length % b)]
  visit (fun w => ball f vs (h*(b/4)) (lookup vs w)) groups []

private theorem dedup_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | v::tail =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp, dedup_nodup _⟩
termination_by xs.length
decreasing_by have := List.length_filter_le (fun b => !(b == v)) tail; simp; omega

theorem solve_readback (f : Formula) :
    ((solve f).isSome = true ↔ ∃ x, Model f x) ∧
    (∀ xs, solve f = some xs → Model f xs.contains) := by
  let vs := variables f
  let b := max 1 (vs.length+1).log2
  let h := vs.length/b
  let groups := List.replicate h (blockTable b) ++ [words (vs.length%b)]
  have sound (xs : List Nat) (found : solve f = some xs) : Model f xs.contains :=
    visit_sound _ (fun w ys => ball_sound f (lookup vs w) _ ys) groups [] xs found
  refine ⟨⟨?_,?_⟩,sound⟩
  · intro ok; obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨xs.contains,sound xs hit⟩
  · rintro ⟨y,hy⟩
    have size : (vs.map y).length=h*b+vs.length%b := by simp [h,Nat.div_add_mod']
    obtain ⟨w,joined,len,close⟩ := blocks_near b (vs.length%b) h (vs.map y) size
    have eq := lookup_distance vs w y (by simpa using len) (dedup_nodup _)
    have hit := ball_complete f (lookup vs w) y (h*(b/4)) hy (by change dist vs (lookup vs w) y ≤ _; rw [eq]; exact close)
    exact visit_complete _ groups [] w joined (by simpa using hit)


private theorem total_one (k : Nat) : total k (fun _ => 1) = (2:Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih,Int.pow_succ,Int.mul_comm ((2:Int)^k) 2,Int.two_mul]

private theorem transform_one (r : Word) :
    transform (fun _ => 1) r = if r.contains true then 0 else (2:Int)^r.length := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    cases b <;> by_cases h : true ∈ r <;>
      simp [transform,signed,ih,h,Int.pow_succ,Int.mul_comm ((2:Int)^r.length) 2,Int.two_mul] <;> omega

private theorem sign_count (w : Word) :
    (w.map (fun b => signed b 1)).sum = (w.length:Int)-2*(w.filter id).length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons]
    cases b <;> simp [signed] <;> omega

theorem row_balance (r : Word) (nonzero : r.contains true = true) :
    2*(((words r.length).map (rowBit r)).filter id).length = 2^r.length := by
  have eq := (transform_readback r (fun _ => 1)).symm.trans (transform_one r)
  rw [total_list] at eq
  have count := sign_count ((words r.length).map (rowBit r))
  simp [List.map_map,Function.comp_def,words_card] at count
  simp only [nonzero,ite_true] at eq
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_pow]
  change (2:Int)*_ = (2:Int)^r.length
  rw [eq] at count
  omega

def bias (k : Nat) (truth row : Word → Bool) : Int :=
  total k (fun a => if row a = truth a then 1 else -1)

theorem positive_direction (k : Nat) (truth : Word → Bool) :
    ∃ r ∈ words k, ∃ b : Bool, let z := bias k truth fun a => b ^^ rowBit r a
                              0 ≤ z ∧ (2:Int)^k ≤ z*z := by
  let f := fun a => signed (truth a) 1
  have sq : (fun a => f a*f a) = fun _ => (1:Int) := by
    funext a; cases b : truth a <;> simp [f,signed,b]
  obtain ⟨r,hr,big⟩ := large_direction k f
  rw [sq,total_one] at big
  have val : bias k truth (rowBit r) = transform f r := by
    rw [transform_readback,← (words_spec k r).mp hr]
    apply congrArg (total r.length)
    funext a; cases t : truth a <;> cases u : rowBit r a <;> simp [f,signed,t]
  have neg : bias k truth (fun a => !rowBit r a) = -bias k truth (rowBit r) := by
    unfold bias
    rw [← total_neg]
    apply congrArg (total k)
    funext a; cases t : truth a <;> cases u : rowBit r a <;> simp [u]
  refine ⟨r,hr,?_⟩
  by_cases pos : 0 ≤ transform f r
  · exact ⟨false,by simpa only [Bool.false_xor,val] using And.intro pos big⟩
  · refine ⟨true,?_⟩
    simp only [Bool.true_xor,neg,val,Int.neg_mul_neg]
    exact ⟨by omega,big⟩

end GAlgebra.SatReadback.Hamming
