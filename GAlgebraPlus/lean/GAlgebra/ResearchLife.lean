import GAlgebra.Law

set_option autoImplicit false
namespace GAlgebra.Research.Life

inductive Walk {X : Type _} (legal : X → X → Prop) (energy : X → X → Int) :
    X → X → Int → Prop where
  | nil (x : X) : Walk legal energy x x 0
  | snoc {s x y w} : Walk legal energy s x w → legal x y → Walk legal energy s y (w + energy x y)

theorem walk_bound {X : Type _} {edge : X → X → Prop} {cost : X → X → Int}
    (v : X → Int) (localBound : ∀ x y, edge x y → v y - v x ≤ cost x y)
    {s t w} (walk : Walk edge cost s t w) : v t - v s ≤ w := by
  induction walk with
  | nil => omega
  | snoc _ h ih => have e := localBound _ _ h; omega

/-- For a reachable landscape with attained lower costs, tight endpoint
    potentials certify exactly the optimal paths, at any depth. -/
theorem landscape_duality {X : Type _} (edge : X → X → Prop) (cost : X → X → Int)
    (s t : X) (w : Int) (path : Walk edge cost s t w)
    (attained : ∀ x, ∃ d, Walk edge cost s x d ∧ ∀ u, Walk edge cost s x u → d ≤ u) :
    (∀ u, Walk edge cost s t u → w ≤ u) ↔
      ∃ v : X → Int, (∀ x y, edge x y → v y - v x ≤ cost x y) ∧ v t - v s = w := by
  constructor
  · intro optimal
    let v := fun x => Classical.choose (attained x)
    have spec (x) := Classical.choose_spec (attained x)
    have localBound (x y) (h : edge x y) : v y - v x ≤ cost x y := by
      have le : v y ≤ v x + cost x y := (spec y).2 _ (.snoc (spec x).1 h)
      omega
    have upper : v s ≤ 0 := (spec s).2 0 (.nil s)
    have lower : v s - v s ≤ v s := walk_bound v localBound (spec s).1
    have left : v t ≤ w := (spec t).2 _ path
    have right : w ≤ v t := optimal _ (spec t).1
    exact ⟨v,localBound,by omega⟩
  · rintro ⟨v,localBound,tight⟩ u hu
    exact tight ▸ walk_bound v localBound hu

def survivalSum (p : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => survivalSum p n + p n

theorem hitting_time_bound (p potential : Nat → Rat) (epsilon : Rat)
    (nonnegative : ∀ n, 0 ≤ potential n)
    (drift : ∀ n, potential (n+1) + epsilon * p n ≤ potential n) (n : Nat) :
    epsilon * survivalSum p n ≤ potential 0 := by
  have cumulative (k : Nat) : potential k + epsilon * survivalSum p k ≤ potential 0 := by
    induction k with
    | zero => simp [survivalSum]
    | succ k ih =>
      have step := drift k
      simp only [survivalSum]
      grind
  have h := cumulative n
  have pos := nonnegative n
  grind

def evolve {X : Type _} (kernel : (X → Rat) → X → Rat) (f : X → Rat) : Nat → X → Rat
  | 0 => f
  | n+1 => kernel (evolve kernel f n)

theorem lumping_iff {X Y : Type _} (q : X → Y) (onto : ∀ y, ∃ x, q x = y)
    (kernel : (X → Rat) → X → Rat) :
    (∀ f : Y → Rat, ∀ x y, q x = q y → kernel (f ∘ q) x = kernel (f ∘ q) y) ↔
    ∃ macroStep : (Y → Rat) → Y → Rat,
      (∀ f n x, evolve kernel (f ∘ q) n x = evolve macroStep f n (q x)) ∧
      ∀ other : (Y → Rat) → Y → Rat, (∀ f x, other f (q x) = kernel (f ∘ q) x) → other = macroStep := by
  constructor
  · intro fibers
    let rep := fun y => Classical.choose (onto y)
    let k := fun (f : Y → Rat) y => kernel (f ∘ q) (rep y)
    have step (f : Y → Rat) (x : X) : kernel (f ∘ q) x = k f (q x) :=
      fibers f _ _ (Classical.choose_spec (onto (q x))).symm
    refine ⟨k, ?_, ?_⟩
    · intro f n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        have eq : evolve kernel (f ∘ q) n = (evolve k f n) ∘ q := funext ih
        intro x
        simp only [evolve, eq]
        exact step _ _
    · intro other agrees
      funext f y
      obtain ⟨x,rfl⟩ := onto y
      exact (agrees f x).trans (step f x)
  · rintro ⟨k,h,_⟩ f x y eq
    exact (h f 1 x).trans ((congrArg (k f) eq).trans (h f 1 y).symm)

def countBits (x y : Bool) := x.toNat + y.toNat

theorem two_bit_transition (f : Nat → Rat) (x y : Bool) :
    f (countBits (!x) y) + f (countBits x (!y)) =
    (match countBits x y with | 0 => 2*f 1 | 1 => f 0 + f 2 | _ => 2*f 1) := by
  cases x <;> cases y <;> simp [countBits] <;> grind

end GAlgebra.Research.Life
