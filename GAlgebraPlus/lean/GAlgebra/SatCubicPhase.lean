import GAlgebra.SatIsolatedWord

namespace GAlgebra.SatReadback.CubicPhase

open Eikonal

def sign (b : Bool) : Int := if b then -1 else 1
def sumBit (f : Bool → Int) : Int := f false + f true

theorem character_read (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem wire_read (a b d : Bool) :
    sumBit (fun t => sign (t && (a ^^ b ^^ d))) = if (a ^^ b) = d then 2 else 0 := by
  cases a <;> cases b <;> cases d <;> decide

def three (a b c : Bool) : Int :=
  sumBit fun h => sumBit fun p => sumBit fun q =>
    sign ((p && a && b) ^^ (q && h && c) ^^ (p && h))

theorem three_read (a b c : Bool) :
    three a b c = if a && b && c then 0 else 4 := by
  cases a <;> cases b <;> cases c <;> decide

def localWeight (x : Assignment) : Clause → Int
  | [] => 0
  | [u] => sumBit fun p => sign (p && !Guard.val x u)
  | [u,v] => sumBit fun p => sign (p && !Guard.val x u && !Guard.val x v)
  | [u,v,w] => three (!Guard.val x u) (!Guard.val x v) (!Guard.val x w)
  | _ => 0

def scale (r : Clause) : Int := if r.length = 3 then 4 else 2

theorem clause_read (x : Assignment) (r : Clause) (width : r.length ≤ 3) :
    localWeight x r = if evalClause x r then scale r else 0 := by
  cases r with
  | nil => rfl
  | cons u r =>
    cases r with
    | nil =>
      change sumBit (fun p => sign (p && !Guard.val x u)) =
        if (Guard.val x u || false) then 2 else 0
      cases Guard.val x u <;> decide
    | cons v r =>
      cases r with
      | nil =>
        change sumBit (fun p => sign (p && !Guard.val x u && !Guard.val x v)) =
          if (Guard.val x u || (Guard.val x v || false)) then 2 else 0
        cases Guard.val x u <;> cases Guard.val x v <;> decide
      | cons w r =>
        cases r with
        | nil =>
          change three (!Guard.val x u) (!Guard.val x v) (!Guard.val x w) =
            if (Guard.val x u || (Guard.val x v || (Guard.val x w || false))) then 4 else 0
          cases Guard.val x u <;> cases Guard.val x v <;> cases Guard.val x w <;> decide
        | cons t r => simp at width

theorem rows_read (x : Assignment) (F : Formula) (width : ∀ r ∈ F, r.length ≤ 3) :
    (F.map (localWeight x)).prod = if F.all (evalClause x) then (F.map scale).prod else 0 := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih fun c hc => width c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons,List.prod_cons,List.all_cons,clause_read x r (width r List.mem_cons_self),tail]
    cases evalClause x r <;> cases rs.all (evalClause x) <;> simp

theorem source_count (xs : List Assignment) (F : Formula) (width : ∀ r ∈ F, r.length ≤ 3) :
    (xs.map fun x => (F.map (localWeight x)).prod).sum =
      (F.map scale).prod * ((xs.countP fun x => F.all (evalClause x)):Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,rows_read x F width,ih,List.countP_cons]
    cases F.all (evalClause x) <;> simp [Int.mul_add,Int.add_comm]

def path (first : Bool) : List Bool → Bool → Bool
  | [], last => !first || last
  | x::xs, last => (!first || x) && path x xs last

private theorem path_true (xs : List Bool) (b : Bool) :
    path true xs b = (xs.all id && b) := by
  induction xs with
  | nil => simp [path]
  | cons x xs ih => cases x <;> simp [path,ih]

private theorem path_false (a : Bool) (xs : List Bool) :
    path a xs false = (!a && xs.all (!·)) := by
  induction xs generalizing a with
  | nil => simp [path]
  | cons x xs ih => cases a <;> cases x <;> simp [path,ih]

theorem cycle_read (a : Bool) (xs : List Bool) :
    path a xs a = xs.all (· == a) := by
  cases a
  · simpa using path_false false xs
  · have eq : (fun x : Bool => x == true) = (id : Bool → Bool) := by
      funext x
      cases x <;> rfl
    rw [eq,path_true,Bool.and_true]

def vote {K : Type} (t : List (K × Int)) (f : K → Int) : Int :=
  (t.map fun (k,w) => w*f k).sum

def put {K : Type} [DecidableEq K] (k : K) (w : Int) : List (K × Int) → List (K × Int)
  | [] => [(k,w)]
  | (j,v)::rs => if k=j then (j,w+v)::rs else (j,v)::put k w rs

theorem put_read {K : Type} [DecidableEq K] (k : K) (w : Int) (t : List (K × Int)) (f : K → Int) :
    vote (put k w t) f = w*f k + vote t f := by
  induction t with
  | nil => simp [put,vote]
  | cons p t ih =>
    rcases p with ⟨j,v⟩
    by_cases eq : k=j
    · subst j
      simp [put,vote,Int.add_mul,Int.add_assoc]
    · change vote (if k=j then (j,w+v)::t else (j,v)::put k w t) f = _
      simp only [eq, ↓reduceIte]
      change v*f j + vote (put k w t) f = w*f k + (v*f j + vote t f)
      rw [ih]
      omega

def collect {K : Type} [DecidableEq K] (t : List (K × Int)) :=
  t.foldr (fun p acc => put p.1 p.2 acc) []

theorem collect_read {K : Type} [DecidableEq K] (t : List (K × Int)) (f : K → Int) :
    vote (collect t) f = vote t f := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k,w⟩
    change vote (put k w (collect t)) f = w*f k + vote t f
    rw [put_read,ih]

private theorem weighted (t : List (Nat × Int)) (w : Int) (f : Nat → Int) :
    vote (t.map fun (j,v) => (j,w*v)) f = w * vote t f := by
  induction t with
  | nil => simp [vote]
  | cons p t ih =>
    rcases p with ⟨j,v⟩
    change (w*v)*f j + vote (t.map fun (l,z) => (l,w*z)) f = w*(v*f j + vote t f)
    rw [ih,Int.mul_add,Int.mul_assoc]

def advance (moves : Nat → List (Nat × Int)) (t : List (Nat × Int)) :=
  collect (t.flatMap fun (k,w) => (moves k).map fun (j,v) => (j,w*v))

theorem advance_read (moves : Nat → List (Nat × Int)) (t : List (Nat × Int)) (f : Nat → Int) :
    vote (advance moves t) f = vote t (fun k => vote (moves k) f) := by
  simp only [advance,collect_read]
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k,w⟩
    simp only [List.flatMap_cons]
    rw [show ∀ a b : List (Nat × Int), vote (a++b) f = vote a f + vote b f from
      fun a b => by simp [vote,List.map_append,List.sum_append]]
    rw [weighted,ih]
    rfl

def rot (p q : Bool × Bool) : Bool := (p.1 && q.2) ^^ (p.2 && q.1)

abbrev Triple := Bool × Bool × Bool
def add (p q : Triple) : Triple := (p.1 ^^ q.1, p.2.1 ^^ q.2.1, p.2.2 ^^ q.2.2)
def difference (f : Triple → Bool) (u : Triple) (x : Triple) := f (add x u) ^^ f x
def volume (x : Triple) := x.1 && x.2.1 && x.2.2
def determinant (a b c : Triple) :=
  (a.1 && rot b.2 c.2) ^^ (b.1 && rot a.2 c.2) ^^ (c.1 && rot a.2 b.2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem volume_symbol (a b c x : Triple) :
    difference (difference (difference volume a) b) c x = determinant a b c := by
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  rcases c with ⟨c₀,c₁,c₂⟩
  rcases x with ⟨x₀,x₁,x₂⟩
  revert a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ x₀ x₁ x₂
  decide

theorem pair_character (a b : Bool) :
    sumBit (fun t => sign ((a && t) ^^ (b && t))) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> decide

theorem dimension_read (ambient dim active radical : Nat)
    (isotropic : dim ≤ 2*active + radical) (size : ambient = 3*active + radical) :
    active ≤ ambient - dim := by omega

theorem writes_back (root : Int) (n : Nat) (positiveScale : 0 < n) (models : Nat)
    (exactRoot : root = (n:Int) * (models:Int)) : (0 < root ↔ 0 < models) := by
  subst root
  cases models with
  | zero => simp
  | succ m =>
    have a : (0:Int) < n := by omega
    have b : (0:Int) < (Nat.succ m:Int) := by omega
    exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => Int.mul_pos a b⟩

end GAlgebra.SatReadback.CubicPhase
