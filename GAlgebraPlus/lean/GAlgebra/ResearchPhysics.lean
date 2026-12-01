import GAlgebra.Law
import GAlgebra.ResearchFamilies

set_option autoImplicit false
namespace GAlgebra.Research.Physics

/-- Values on raw sector records descend to exactly one common law iff every
    supplied change of interface preserves the value. The value can be an
    entire function of future experiments. -/
theorem sector_gluing {X V : Type _} (overlap : X → X → Prop) (read : X → V) :
    (∀ x y, overlap x y → read x = read y) ↔
      ∃ law : Quot overlap → V, (∀ x, law (Quot.mk overlap x) = read x) ∧
        ∀ other : Quot overlap → V, (∀ x, other (Quot.mk overlap x) = read x) → other = law := by
  constructor
  · intro consistent
    refine ⟨Quot.lift read consistent, fun _ => rfl, ?_⟩
    intro other agrees
    funext q
    induction q using Quot.ind with
    | _ x => exact agrees x
  · rintro ⟨law, agrees, _⟩ x y edge
    exact (agrees x).symm.trans ((congrArg law (Quot.sound edge)).trans (agrees y))

theorem sector_dynamics_iff {X A V : Type _} (sys : Task X A V) (edge : X → X → Prop) :
    ((∀ x y, edge x y → sys.observe x = sys.observe y) ∧
      ∀ a x y, edge x y → Quot.mk edge (sys.act a x) = Quot.mk edge (sys.act a y)) ↔
    ∃ mother : Task (Quot edge) A V, sys.Exact mother (Quot.mk edge) ∧
      ∀ x w, sys.signature x w = mother.signature (Quot.mk edge x) w := by
  constructor
  · rintro ⟨reads, steps⟩
    let mother : Task (Quot edge) A V :=
      ⟨fun a => Quot.lift (fun x => Quot.mk edge (sys.act a x)) (steps a), Quot.lift sys.observe reads⟩
    have h : sys.Exact mother (Quot.mk edge) := ⟨fun _ _ => rfl, fun _ => rfl⟩
    exact ⟨mother, h, fun x w => h.signature w x⟩
  · rintro ⟨mother, h, _⟩
    constructor
    · intro x y e
      exact (h.read x).trans ((congrArg mother.observe (Quot.sound e)).trans (h.read y).symm)
    · intro a x y e
      exact (h.step a x).trans ((congrArg (mother.act a) (Quot.sound e)).trans (h.step a y).symm)

/-- On a four-link Z₂ plaquette the product around the boundary is invariant
    under independent gauge flips at all four vertices. -/
def flux (a b c d : Bool) : Bool := ((a ^^ b) ^^ c) ^^ d

theorem plaquette_gauge (a b c d u v w z : Bool) :
    flux (u ^^ a ^^ v) (v ^^ b ^^ w) (w ^^ c ^^ z) (z ^^ d ^^ u) = flux a b c d ∧
    ∃ u' v' w' z' : Bool, (u' ^^ a ^^ v', v' ^^ b ^^ w', w' ^^ c ^^ z', z' ^^ d ^^ u') =
      (false, false, false, flux a b c d) := by
  constructor
  · simp [flux, Bool.xor_left_comm, Bool.xor_comm]
  · exact ⟨false, a, a ^^ b, a ^^ b ^^ c, by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def fluxTransfer (p : Rat) (f : Rat × Rat) : Rat × Rat :=
  ((1-p)*f.1+p*f.2, p*f.1+(1-p)*f.2)

theorem plaquette_transfer (p c a : Rat) :
    fluxTransfer p (c,c) = (c,c) ∧
    fluxTransfer p (a,-a) = ((1-2*p)*a,-((1-2*p)*a)) ∧
    ((1:Rat)/8 ≤ p → p ≤ (1:Rat)/4 → (1:Rat)/4 ≤ 1-(1-2*p) ∧ 0 < 1-2*p) := by
  simp only [fluxTransfer, Prod.mk.injEq]
  grind

theorem no_uniform_plaquette_gap (delta : Rat) (pos : 0 < delta) :
    ∃ p : Rat, 0 < p ∧ p ≤ (1:Rat)/4 ∧ 2*p < delta := by
  by_cases h : delta ≤ 1
  · exact ⟨delta/8, by grind⟩
  · exact ⟨1/8, by grind⟩

section SpectralCuts
open Lean.Grind Std
variable {R : Type _} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Under convergence of each tested spectral mass, vanishing in the limit
    is equivalent to arbitrarily small readings arbitrarily far out for every
    test. The choice of scale may depend on the source and cut. -/
theorem spectral_cut_iff {T : Type _} (test : T → Prop) (mass : T → R)
    (lattice : Nat → T → R) (positive : ∀ t, test t → 0 ≤ mass t)
    (subdivide : ∀ x : R, 0 < x → ∃ e, 0 < e ∧ e+e < x)
    (converges : ∀ t, test t → ∀ e : R, 0 < e → ∃ k, ∀ n, k ≤ n →
      lattice n t < mass t + e ∧ mass t < lattice n t + e) :
    (∀ t, test t → mass t = 0) ↔
      ∀ t, test t → ∀ e : R, 0 < e → ∀ start : Nat, ∃ n, start ≤ n ∧ lattice n t < e := by
  constructor
  · intro zero t ht e he start
    obtain ⟨k, tail⟩ := converges t ht e he
    refine ⟨max start k, Nat.le_max_left .., ?_⟩
    have upper := (tail (max start k) (Nat.le_max_right start k)).1
    rw [zero t ht] at upper
    grind
  · intro small t ht
    have nonnegative := positive t ht
    apply Classical.byContradiction
    intro nonzero
    have pos : 0 < mass t := by grind
    obtain ⟨e, he, twice⟩ := subdivide _ pos
    obtain ⟨k, tail⟩ := converges t ht e he
    obtain ⟨n, hn, low⟩ := small t ht e he k
    have lower := (tail n hn).2
    grind

end SpectralCuts

/-- Time translations on raw positive-time tests descend through the null
    relation of the reflected form. The induced semigroup is uniquely fixed
    on every quotient class. -/
theorem transfer_semigroup_descends {X T : Type _} [Zero T] [Add T] (rel : Setoid X)
    (shift : T → X → X) (zero : ∀ x, shift 0 x = x)
    (add : ∀ s t x, shift (s+t) x = shift s (shift t x))
    (nullStable : ∀ t x y, rel.r x y → rel.r (shift t x) (shift t y)) :
    ∃ flow : T → Quotient rel → Quotient rel,
      (∀ t x, flow t (Quotient.mk rel x) = Quotient.mk rel (shift t x)) ∧
      (∀ q, flow 0 q = q) ∧ (∀ s t q, flow (s+t) q = flow s (flow t q)) ∧
      ∀ other : T → Quotient rel → Quotient rel,
        (∀ t x, other t (Quotient.mk rel x) = Quotient.mk rel (shift t x)) → other = flow := by
  let flow (t : T) := Quotient.lift (fun x => Quotient.mk rel (shift t x))
    (fun x y h => Quotient.sound (nullStable t x y h))
  refine ⟨flow, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro q
    induction q using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk rel) (zero x)
  · intro s t q
    induction q using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk rel) (add s t x)
  · intro other agrees
    funext t q
    induction q using Quotient.ind with
    | _ x => exact agrees t x

theorem diagonal_transfer_bound {I : Type _} (support : List I) (weight rate : I → Rat) (r : Rat)
    (positive : ∀ i ∈ support, 0 ≤ weight i) (bound : ∀ i ∈ support, rate i ≤ r) :
    (support.map (fun i => rate i * weight i)).sum ≤ r * (support.map weight).sum := by
  induction support with
  | nil => simp
  | cons i rest ih =>
    have here := Rat.mul_le_mul_of_nonneg_right (bound i (by simp)) (positive i (by simp))
    have tail := ih (fun j h => positive j (by simp [h])) (fun j h => bound j (by simp [h]))
    simp only [List.map_cons, List.sum_cons]
    grind

theorem vacuum_energy_bound {X R : Type _} [LE R] [LT R] [Std.IsPreorder R]
    (legal : X → Prop) (separation energy : X → R) (chi : R → R) (delta : R)
    (floor : ∀ x, legal x → delta ≤ separation x)
    (monotone : ∀ a b, a ≤ b → chi a ≤ chi b)
    (cost : ∀ x, legal x → chi (separation x) ≤ energy x) :
    ∀ x, legal x → chi delta ≤ energy x := by
  intro x hx
  exact Std.le_trans (monotone _ _ (floor x hx)) (cost x hx)

/-- Entries of a trace-one Hermitian two-level density matrix; re and im
    contain the off-diagonal entry. -/
structure Qubit (R : Type _) where
  pop : R
  re : R
  im : R
  deriving DecidableEq

def Qubit.dephase {R : Type _} [Zero R] (q : Qubit R) : Qubit R := ⟨q.pop,0,0⟩

def Qubit.hsDistSq {R : Type _} [Lean.Grind.CommRing R] (q r : Qubit R) : R :=
  2*((q.pop-r.pop)^2 + (q.re-r.re)^2 + (q.im-r.im)^2)

theorem luders_readback {R : Type _} [Lean.Grind.CommRing R] (q : Qubit R) :
    q.dephase.pop = q.pop ∧ q.dephase.dephase = q.dephase ∧
    q.hsDistSq q.dephase = 2*(q.re^2+q.im^2) ∧
    (q.dephase = q ↔ q.re = 0 ∧ q.im = 0) := by
  cases q with | mk p x y =>
    simp [Qubit.dephase, Qubit.hsDistSq, eq_comm]
    <;> grind

/-- The same preparation is compared with the measurement enabled and
    disabled. Opposite phases give identical Z records. -/
theorem phase_pair (p x : Rat) (nonzero : x ≠ 0) :
    (Qubit.mk p x 0).dephase = (Qubit.mk p (-x) 0).dephase ∧
    (Qubit.mk p x 0) ≠ (Qubit.mk p (-x) 0) := by
  refine ⟨rfl, ?_⟩
  intro equal
  have phase := congrArg Qubit.re equal
  change x = -x at phase
  grind

/-- Conditional geometric records g and g+h with their Born weights. -/
theorem geometry_pointer {R : Type _} [Lean.Grind.CommRing R] (q : Qubit R) (g h : R) :
    q.pop+(1-q.pop) = 1 ∧
    q.pop*g + (1-q.pop)*(g+h) = g + (1-q.pop)*h ∧
    q.dephase.pop*g + (1-q.dephase.pop)*(g+h) = q.pop*g + (1-q.pop)*(g+h) := by
  dsimp [Qubit.dephase]
  grind

/-- Coherent encoding |i⟩ ↦ |eᵢ⟩⊗|i⟩. The observer traces the inaccessible
    register. Spectator indices a,b permit an arbitrary reference. -/
def exterior {I E A R : Type _} [Lean.Grind.CommRing R] (basis : List E)
    (env : I → E → R) (conj : R → R) (rho : I → A → I → A → R)
    (i : I) (a : A) (j : I) (b : A) : R :=
  (basis.map (fun k => env i k * conj (env j k) * rho i a j b)).sum

def envGram {I E R : Type _} [Lean.Grind.CommRing R] (basis : List E)
    (env : I → E → R) (conj : R → R) (i j : I) : R :=
  (basis.map (fun k => env i k * conj (env j k))).sum

theorem exterior_gram {I E A R : Type _} [Lean.Grind.CommRing R] (basis : List E)
    (env : I → E → R) (conj : R → R) (rho : I → A → I → A → R) (i a j b) :
    exterior basis env conj rho i a j b = envGram basis env conj i j * rho i a j b := by
  induction basis with
  | nil => simp [exterior, envGram]; grind
  | cons h t ih =>
    change _ + exterior t env conj rho i a j b =
      (_ + envGram t env conj i j) * rho i a j b
    rw [ih]
    grind

theorem exterior_recovery_iff {I E A R : Type _} [Lean.Grind.CommRing R] (reference : A)
    (basis : List E) (env : I → E → R) (conj : R → R) :
    (∀ rho : I → A → I → A → R, ∀ i a j b, exterior basis env conj rho i a j b = rho i a j b) ↔
      ∀ i j, envGram basis env conj i j = 1 := by
  constructor
  · intro recovers i j
    have h := recovers (fun _ _ _ _ => 1) i reference j reference
    rw [exterior_gram] at h
    grind
  · intro gram rho i a j b
    rw [exterior_gram, gram i j]
    grind

theorem phase_corrected_recovery_iff {I E A R : Type _} [Lean.Grind.CommRing R] (reference : A)
    (basis : List E) (env : I → E → R) (conj : R → R) (u : I → R) :
    (∀ rho : I → A → I → A → R, ∀ i a j b,
      (u i * conj (u j)) * exterior basis env conj rho i a j b = rho i a j b) ↔
    ∀ i j, (u i * conj (u j)) * envGram basis env conj i j = 1 := by
  constructor
  · intro recovers i j
    have h := recovers (fun _ _ _ _ => 1) i reference j reference
    rw [exterior_gram] at h
    grind
  · intro gram rho i a j b
    rw [exterior_gram]
    have entry := gram i j
    grind

def basisBit (i k : Bool) : Rat := if i = k then 1 else 0

theorem radiation_examples :
    (∀ i j : Bool, envGram [false,true] (fun _ => basisBit false) id i j = 1) ∧
    (∀ i j : Bool, envGram [false,true] basisBit id i j = if i = j then 1 else 0) := by
  constructor <;> intro i j <;> cases i <;> cases j <;> simp [envGram, basisBit] <;> grind

structure Transfer (R : Type _) where
  a : R
  b : R
  c : R
  d : R

def Transfer.step {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) (v : R × R) : R × R :=
  (m.a*v.1+m.b*v.2, m.c*v.1+m.d*v.2)

def rowRead {R : Type _} [Lean.Grind.CommRing R] (l v : R × R) : R := l.1*v.1+l.2*v.2

def Transfer.system {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) (l : R × R) :
    Task (R × R) Unit R := ⟨fun _ => m.step, rowRead l⟩

def Transfer.recurrence {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) :
    Task (R × R) Unit R :=
  ⟨fun _ s => (s.2, (m.a+m.d)*s.2 - (m.a*m.d-m.b*m.c)*s.1), Prod.fst⟩

def Transfer.samples {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) (l v : R × R) :
    R × R := (rowRead l v, rowRead l (m.step v))

theorem recurrence_exact {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) (l : R × R) :
    (m.system l).Exact m.recurrence (m.samples l) := by
  refine ⟨?_, fun _ => rfl⟩
  intro _ v
  apply Prod.ext
  · rfl
  · dsimp [Transfer.system, Transfer.recurrence, Transfer.samples, rowRead, Transfer.step]
    grind

theorem two_samples_iff {R : Type _} [Lean.Grind.CommRing R] (m : Transfer R) (l v s : R × R) :
    (∀ w, (m.system l).signature v w = m.recurrence.signature s w) ↔ m.samples l v = s := by
  constructor
  · intro traces
    exact Prod.ext (traces []) (traces [()])
  · rintro rfl w
    exact (recurrence_exact m l).signature w v

def pairedSystem {X Y A O : Type _} (m : Task X A O) (p : Task Y A O) : Task (Sum X Y) A O :=
  ⟨fun a => Sum.map (m.act a) (p.act a), Sum.elim m.observe p.observe⟩

theorem common_prediction_iff {X Y A O : Type _} (m : Task X A O) (p : Task Y A O) (x : X) (y : Y) :
    (pairedSystem m p).encode (.inl x) = (pairedSystem m p).encode (.inr y) ↔
    ∀ w, m.signature x w = p.signature y w := by
  have left : m.Exact (pairedSystem m p) Sum.inl := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have right : p.Exact (pairedSystem m p) Sum.inr := ⟨fun _ _ => rfl, fun _ => rfl⟩
  rw [Task.encode_eq_iff]
  constructor
  · intro eq w
    exact (left.signature w x).trans ((eq w).trans (right.signature w y).symm)
  · intro eq w
    exact (left.signature w x).symm.trans ((eq w).trans (right.signature w y))

end GAlgebra.Research.Physics
