import GAlgebra.Law

set_option autoImplicit false

namespace GAlgebra.TransportBoundary

/-- For a scalar readout the diameter of an observation fibre gives a lower
bound on twice the uniform error of every decoder. -/
theorem scalar_pair_bound (lo hi estimate err : Int)
    (left : estimate-lo ≤ err) (right : hi-estimate ≤ err) : hi-lo ≤ 2*err := by
  omega

theorem scalar_midpoint (lo hi y : Int) (left : lo ≤ y) (right : y ≤ hi) :
    -(hi-lo) ≤ 2*y-(lo+hi) ∧ 2*y-(lo+hi) ≤ hi-lo := by omega

theorem collision_precludes {S O Y : Type _} (obs : S → O) (target : S → Y)
    (x y : S) (same : obs x = obs y) (diff : target x ≠ target y) :
    ¬ ∃ decode : O → Y, ∀ s, decode (obs s) = target s := by
  rintro ⟨decode,correct⟩
  exact diff ((correct x).symm.trans ((congrArg decode same).trans (correct y)))

universe u v w
variable {V : Type u} {E : V → V → Type v} {X : V → Type w}

/-- An oriented path carries the actual edges, including their order. -/
inductive Walk (E : V → V → Type v) (base : V) : V → Type (max u v) where
  | stay : Walk E base base
  | next {i j : V} (p : Walk E base i) (e : E i j) : Walk E base j

def move (step : ∀ i j, E i j → X i → X j) {r v : V} :
    Walk E r v → X r → X v
  | .stay, z => z
  | .next p e, z => step _ _ e (move step p z)

def Parallel (step : ∀ i j, E i j → X i → X j) (x : ∀ v, X v) : Prop :=
  ∀ (i j : V) (e : E i j), step _ _ e (x i) = x j

theorem along_path (step : ∀ i j, E i j → X i → X j) (x : ∀ v, X v)
    (law : Parallel step x) {r v : V} (p : Walk E r v) :
    move step p (x r) = x v := by
  induction p with
  | stay => rfl
  | next p e ih => exact (congrArg (step _ _ e) ih).trans (law _ _ e)

theorem section_from_root (step : ∀ i j, E i j → X i → X j)
    (r : V) (paths : ∀ v, Walk E r v) (legal : (∀ v, X v) → Prop) :
    (∃ x, Parallel step x ∧ legal x) ↔
      ∃ z : X r, (∀ i j (e : E i j), step _ _ e (move step (paths i) z) =
        move step (paths j) z) ∧ legal (fun v => move step (paths v) z) := by
  constructor
  · rintro ⟨x,h,hx⟩
    have eqn := funext (fun v => along_path step x h (paths v))
    refine ⟨x r, ?_, ?_⟩
    · intro i j e
      rw [along_path step x h (paths i), along_path step x h (paths j)]
      exact h i j e
    · rwa [eqn]
  · rintro ⟨z,h,hz⟩
    exact ⟨fun v => move step (paths v) z,h,hz⟩

theorem root_distinguishes (step : ∀ i j, E i j → X i → X j)
    (r : V) (paths : ∀ v, Walk E r v) (x y : ∀ v, X v)
    (hx : Parallel step x) (hy : Parallel step y) (same : x r = y r) : x = y := by
  funext v
  exact (along_path step x hx (paths v)).symm.trans
    ((congrArg (move step (paths v)) same).trans (along_path step y hy (paths v)))

theorem fixed_point_test {A B : Type _} (out : B → A) (back : A → B)
    (inv : ∀ y, back (out y) = y) (other : ∀ x, out (back x) = x)
    (f : B → A) (z : B) : back (f z) = z ↔ f z = out z := by
  constructor
  · intro h
    exact (other (f z)).symm.trans (congrArg out h)
  · intro h
    rw [h, inv]

def cycleValue : List Bool → Bool → Bool
  | [], x => x
  | b :: bs, x => cycleValue bs (x ^^ b)

theorem cycle_translation (bs : List Bool) (x : Bool) :
    cycleValue bs x = (x ^^ cycleValue bs false) := by
  induction bs generalizing x with
  | nil => cases x <;> rfl
  | cons b bs ih =>
    simp only [cycleValue, ih (x ^^ b), ih (false ^^ b)]
    cases x <;> cases b <;> cases cycleValue bs false <;> rfl

theorem cycle_sections (bs : List Bool) :
    (∃ x, cycleValue bs x = x) ↔ cycleValue bs false = false := by
  constructor
  · rintro ⟨x,h⟩
    rw [cycle_translation bs x] at h
    cases x <;> cases e : cycleValue bs false <;> simp_all
  · intro e
    exact ⟨false,e⟩

/-- The observable differences on an affine fibre, using the additive groups of
physical fields and of target readings. -/
theorem affine_image {A B R : Type _} [Abelian A] [Abelian B] [Abelian R]
    (law : AddMap A B) (target : AddMap A R) (base : A) (y : R) :
    (∃ x, law x = law base ∧ target x = y) ↔
      ∃ k, law k = 0 ∧ target base + target k = y := by
  constructor
  · rintro ⟨x,h,g⟩
    refine ⟨x + -base, ?_, ?_⟩
    · rw [law.map_add, law.map_neg, h, Abelian.add_neg]
    · rw [target.map_add, target.map_neg, Abelian.comm (target x) (-(target base)),
        ← Abelian.assoc, Abelian.add_neg, Abelian.zero_add, g]
  · rintro ⟨k,h,g⟩
    refine ⟨base+k, ?_, ?_⟩
    · rw [law.map_add,h,Abelian.add_zero]
    · rwa [target.map_add]

theorem kernel_readback {A B R : Type _} [Abelian A] [Abelian B] [Abelian R]
    (law : AddMap A B) (target : AddMap A R) (base : A) :
    (∀ x, law x = law base → target x = target base) ↔
      ∀ k, law k = 0 → target k = 0 := by
  constructor
  · intro h k hk
    have same := h (base+k) (by rw [law.map_add,hk,Abelian.add_zero])
    rw [target.map_add] at same
    exact Abelian.cancel_left (a := target base) (same.trans (Abelian.add_zero _).symm)
  · intro h x hx
    obtain ⟨k,hk,eqn⟩ := (affine_image law target base (target x)).1 ⟨x,hx,rfl⟩
    rwa [h k hk,Abelian.add_zero,eq_comm] at eqn

inductive Protocol (I A Y : Type _) where
  | finish (value : Y)
  | query (name : I) (branch : A → Protocol I A Y)

def output {I A Y X : Type _} (observe : I → X → A) (x : X) :
    Protocol I A Y → Y
  | .finish y => y
  | .query i branch => output observe x (branch (observe i x))

def visited {I A Y X : Type _} (observe : I → X → A) (x : X) :
    Protocol I A Y → List I
  | .finish _ => []
  | .query i branch => i :: visited observe x (branch (observe i x))

theorem same_transcript {I A Y X : Type _} (observe : I → X → A) (x z : X)
    (t : Protocol I A Y) (eqn : ∀ i ∈ visited observe z t, observe i x = observe i z) :
    output observe x t = output observe z t := by
  induction t with
  | finish y => rfl
  | query i branch ih =>
    have head := eqn i (by simp [visited])
    simp only [output,head]
    apply ih
    intro j hj
    exact eqn j (by simp [visited,hj])

theorem anchor_transcript {I A Y X : Type _} (observe : I → X → A) (target : X → Y)
    (t : Protocol I A Y) (admissible : X → Prop)
    (correct : ∀ x, admissible x → output observe x t = target x)
    (x z : X) (hx : admissible x) (hz : admissible z)
    (eqn : ∀ i ∈ visited observe z t, observe i x = observe i z) : target x = target z :=
  (correct x hx).symm.trans ((same_transcript observe x z t eqn).trans (correct z hz))

private theorem length_le_sum (ns : List Nat) (h : ∀ k ∈ ns, 0 < k) :
    ns.length ≤ ns.sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have pos := h n (by simp)
    have rest := ih (fun k hk => h k (by simp [hk]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem exact_cover_counts (ns : List Nat) (h : ∀ k ∈ ns, 0 < k)
    (cap : ns.sum ≤ ns.length) : ∀ k ∈ ns, k = 1 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have pos := h n (by simp)
    have more : ∀ k ∈ ns, 0 < k := fun k hk => h k (by simp [hk])
    have count := length_le_sum ns more
    simp only [List.length_cons,List.sum_cons] at cap
    have hn : n = 1 := by omega
    intro k hk
    rcases List.mem_cons.mp hk with hk | hk
    · exact hk.trans hn
    · exact ih more (by omega) k hk

end GAlgebra.TransportBoundary
