import GAlgebra.SatQuadraticFibre
import GAlgebra.SatParityMatching

namespace GAlgebra.SatReadback.PolarAlgebra

theorem centroid_exchange {V C : Type} (B : V → V → C) (s t : V → V) (a b : C → C)
    (left : ∀ x y, B (s x) y = a (B x y)) (right : ∀ x y, B x (t y) = b (B x y)) (x y : V) :
    a (b (B x y)) = b (a (B x y)) := by
  rw [← right,← left,right,left]

def xorCube : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => xorCube n (fun x => f (false::x)) ^^ xorCube n (fun x => f (true::x))

private theorem empty_cube (n : Nat) : xorCube n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorCube,ih]

def monomial : List Bool → List Bool → Bool
  | a::m, b::x => (!a || b) && monomial m x
  | [], _ => true
  | _, [] => false

theorem cube_coefficient (m : List Bool) : xorCube m.length (monomial m) = m.all id := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases a <;> simp [xorCube,monomial,ih,empty_cube]

theorem cube_add (n : Nat) (f g : List Bool → Bool) :
    xorCube n (fun x => f x ^^ g x) = (xorCube n f ^^ xorCube n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [xorCube,ih]
    generalize xorCube n (fun x => f (false::x)) = a
    generalize xorCube n (fun x => g (false::x)) = b
    generalize xorCube n (fun x => f (true::x)) = c
    generalize xorCube n (fun x => g (true::x)) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem odd_root (n : Nat) (f : List Bool → Bool) (odd : xorCube n f = true) :
    ∃ w, w.length=n ∧ f w=true := by
  induction n generalizing f with
  | zero => exact ⟨[],rfl,odd⟩
  | succ n ih =>
    change (xorCube n (fun w => f (false::w)) ^^ xorCube n (fun w => f (true::w))) = true at odd
    cases h : xorCube n (fun w => f (false::w)) with
    | true =>
      obtain ⟨w,hw,v⟩ := ih _ h
      exact ⟨false::w,by simp [hw],v⟩
    | false =>
      have t : xorCube n (fun w => f (true::w)) = true := by simpa [h] using odd
      obtain ⟨w,hw,v⟩ := ih _ t
      exact ⟨true::w,by simp [hw],v⟩

theorem fill_read {X Y : Type} (core : X → Prop) (rest : X → Y → Prop)
    (fill : ∀ x, ∃ y, rest x y) : (∃ x y, core x ∧ rest x y) ↔ ∃ x, core x := by
  constructor
  · rintro ⟨x,_,h,_⟩
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    obtain ⟨y,hy⟩ := fill x
    exact ⟨x,y,h,hy⟩

def pairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def derivative (a b p q : Bool) := (a && q) ^^ (b && p)

theorem radical_count (a b rhs : Bool) :
    pairs.countP (fun z => derivative a b z.1 z.2 == rhs) =
      (if a || b then 2 else if rhs then 0 else 4) := by
  cases a <;> cases b <;> cases rhs <;> decide

def cell (a b p q locked rhs : Bool) :=
  ((a && b) == locked) && (derivative (!a) (!b) p q == rhs)

theorem data_count (a b : Bool) :
    pairs.countP (fun z => cell a b z.1 z.2 false false) = if a && b then 0 else 2 := by
  cases a <;> cases b <;> decide

theorem lock_count (rhs : Bool) :
    (pairs.map fun ab => pairs.countP (fun z => cell ab.1 ab.2 z.1 z.2 true rhs)).sum =
      if rhs then 0 else 4 := by
  cases rhs <;> decide

def colors (a b : Bool) := [!a && !b,a,b]
theorem data_colors (a b : Bool) (valid : (a && b) = false) :
    (colors a b).countP id = 1 := by
  cases a <;> cases b <;> first | decide | contradiction

def firstChoices (a b c : Bool) := [a,(!a && b),(!a && !b && c)]
theorem first_extension (a b c : Bool) :
    (firstChoices a b c).countP id = if a || b || c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

theorem closure_read {A : Type} (le : A → A → Prop) (seed least model : A)
    (seedLe : le seed least) (trans : ∀ a b c, le a b → le b c → le a c)
    (minimal : le seed model → le least model) :
    (le seed model ↔ le least model) := by
  exact ⟨minimal,trans _ _ _ seedLe⟩

def coeffSum (coeff : Nat → Bool) (atPoint : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => coeffSum coeff atPoint n ^^ (coeff n && atPoint n)

private theorem coeffSum_false (a b : Nat → Bool) (n : Nat)
    (none : ∀ j<n, (a j && b j)=false) : coeffSum a b n=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coeffSum,ih (fun j hj => none j (by omega)),none n (by omega)]
    rfl

theorem first_coefficient (coeff row : Nat → Bool) (j n : Nat) (bound : j<n)
    (before : ∀ i<j, coeff i=false) (here : coeff j=true) (diag : row j=true)
    (afterRow : ∀ i, j<i → row i=false) : coeffSum coeff row n=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [coeffSum]
    by_cases h : j=n
    · subst n
      rw [coeffSum_false coeff row j (fun i hi => by simp [before i hi]),here,diag]
      rfl
    · rw [ih (by omega),afterRow n (by omega)]
      simp

theorem opposite_link (a b : Bool) :
    ([a,!b,false].countP id=1) ↔ a=b := by
  cases a <;> cases b <;> decide

theorem matched_ports (a b different : Bool) :
    (if different then ([!a,!b].countP id == 1) else ((!a) == (!b))) =
      (if different then (a != b) else (a == b)) := by
  cases a <;> cases b <;> cases different <;> decide

end GAlgebra.SatReadback.PolarAlgebra
