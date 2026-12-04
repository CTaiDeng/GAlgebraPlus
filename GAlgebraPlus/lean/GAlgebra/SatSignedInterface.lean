import GAlgebra.SatPaletteFibre

namespace GAlgebra.SatReadback.SignedInterface
open PaletteFibre Eikonal

abbrev mixed (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

def field (S : Prop) (a b c : Bool) : Prop := mixed a b c ∨ S

def binary (R : Bool → Bool → Bool → Prop) : Prop :=
  ∃ A B C : Bool → Bool → Prop, ∀ a b c, R a b c ↔ A a b ∧ B a c ∧ C b c

theorem switched {I W : Type} (row : W → I → Prop) (a b c : Bool) :
    (∃ (switch : Bool) (w : W),
      (switch = true → mixed a b c) ∧ (switch = false → ∀ i, row w i)) ↔
      (Nonempty W ∧ field (∃ w, ∀ i, row w i) a b c) := by
  constructor
  · rintro ⟨s,w,h,k⟩
    refine ⟨⟨w⟩,?_⟩
    cases s with
    | false => exact Or.inr ⟨w,k rfl⟩
    | true => exact Or.inl (h rfl)
  · rintro ⟨⟨w⟩,hm|⟨u,hu⟩⟩
    · exact ⟨true,w,fun _ => hm,by simp⟩
    · exact ⟨false,u,by simp,fun _ => hu⟩

theorem split_four (a b c d : Bool) :
    (a || b || c || d) = true ↔
      ∃ t : Bool, (a || b || t) = true ∧ ((!t) || c || d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem flip_mixed (a b c f : Bool) :
    mixed (a ^^ f) (b ^^ f) (c ^^ f) ↔ mixed a b c := by
  cases a <;> cases b <;> cases c <;> cases f <;> decide

theorem all_pairs (S : Prop) (x y : Bool) :
    (∃ z, field S x y z) ∧ (∃ z, field S x z y) ∧ ∃ z, field S z x y := by
  cases x <;> cases y <;> simp [field,mixed]

theorem uniform_read (S : Prop) (x : Bool) : field S x x x ↔ S := by
  simp [field,mixed]

theorem binary_hull (R : Bool → Bool → Bool → Prop) :
    binary R ↔ ∀ x y z, (∃ t, R x y t) → (∃ t, R x t z) → (∃ t, R t y z) → R x y z := by
  constructor
  · rintro ⟨A,B,C,h⟩ x y z ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    exact (h x y z).mpr ⟨((h x y a).mp ha).1,((h x b z).mp hb).2.1,((h c y z).mp hc).2.2⟩
  · intro h
    refine ⟨(fun x y => ∃ t, R x y t),(fun x z => ∃ t, R x t z),(fun y z => ∃ t, R t y z),?_⟩
    exact fun x y z => ⟨fun q => ⟨⟨z,q⟩,⟨y,q⟩,⟨x,q⟩⟩, fun ⟨u,v,w⟩ => h _ _ _ u v w⟩

theorem orbit (R : Bool → Bool → Bool → Prop)
    (flip : ∀ x y z, R x y z ↔ R (!x) (!y) (!z)) (x y z : Bool) :
    R x y z ↔ R false (x ^^ y) (x ^^ z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact flip _ _ _

def accepts (t : Fin 16) (x y z : Bool) : Bool :=
  t.val.testBit ((if x ^^ y then 2 else 0) + (if x ^^ z then 1 else 0))

theorem ternary_classification (t : Fin 16) :
    binary (fun x y z => accepts t x y z = true) ↔
    (List.range 4).countP t.val.testBit ≠ 3 := by
  rw [binary_hull]
  exact (by decide : ∀ k : Fin 16, (∀ x y z, (∃ b, accepts k x y b = true) →
    (∃ b, accepts k x b z = true) → (∃ b, accepts k b y z = true) → accepts k x y z = true) ↔
    (List.range 4).countP k.val.testBit ≠ 3) t

/-- Even when every binary projection is full, testing exact binary representability
of the three-terminal field on this promised family recovers the original existence bit. -/
theorem binary_iff (S : Prop) : binary (field S) ↔ S := by
  constructor
  · rintro ⟨A,B,C,same⟩
    have h₁ := (same false false true).mp (Or.inl (by decide))
    have h₂ := (same false true false).mp (Or.inl (by decide))
    have h₃ := (same true false false).mp (Or.inl (by decide))
    exact (uniform_read _ _).mp ((same false false false).mpr ⟨h₁.1,h₂.2.1,h₃.2.2⟩)
  · intro h
    exact ⟨fun _ _ => True,fun _ _ => True,fun _ _ => True,
      fun _ _ _ => ⟨fun _ => ⟨trivial,trivial,trivial⟩,fun _ => Or.inr h⟩⟩

private theorem edge_fixed (a b c : Bool) :
    (∃ u : Ends, realizes a b c u) ↔ mixed a b c := by
  change _ ↔ ¬ (a=b ∧ b=c)
  rw [← matching_nae]
  exact ⟨fun ⟨u,h⟩ => ⟨u.1,u.2,h⟩, fun ⟨x,y,h⟩ => ⟨(x,y),h⟩⟩

private theorem row_fixed (a b c f : Bool) :
    ((a ^^ f) || (b ^^ f) || (c ^^ f)) = true ↔
    ∃ (t : Bool) (u v : Ends), realizes a b t u ∧ realizes (!t) c f v := by
  have test : ((a ^^ f) || (b ^^ f) || (c ^^ f)) = true ↔
      ∃ t : Bool, mixed a b t ∧ mixed (!t) c f := by
    cases a <;> cases b <;> cases c <;> cases f <;> decide
  constructor
  · intro h
    obtain ⟨t,ht,hs⟩ := test.mp h
    obtain ⟨u,hu⟩ := (edge_fixed ..).mpr ht
    obtain ⟨v,hv⟩ := (edge_fixed ..).mpr hs
    exact ⟨t,u,v,hu,hv⟩
  · rintro ⟨t,u,v,h,k⟩
    exact test.mpr ⟨t,(edge_fixed ..).mp ⟨u,h⟩,(edge_fixed ..).mp ⟨v,k⟩⟩

/-- Both directions hold for the same prescribed word and either fixed reference colour. -/
theorem matching_fixed {I : Type} (l m r : I → Literal) (w : Assignment) (f : Bool) :
    (∀ i, ((literal w (l i) ^^ f) || (literal w (m i) ^^ f) || (literal w (r i) ^^ f)) = true) ↔
      ∃ (h : I → Bool) (u v : I → Ends), ∀ i,
        realizes (literal w (l i)) (literal w (m i)) (h i) (u i) ∧
        realizes (!(h i)) (literal w (r i)) f (v i) := by
  classical
  constructor
  · intro rows
    have each (i : I) := (row_fixed ..).mp (rows i)
    let h := fun i => Classical.choose (each i)
    have left (i : I) := Classical.choose_spec (each i)
    have right (i : I) := Classical.choose_spec (left i)
    exact ⟨h,(fun i => Classical.choose (left i)),(fun i => Classical.choose (right i)),
      fun i => Classical.choose_spec (right i)⟩
  · rintro ⟨h,u,v,rows⟩ i
    exact (row_fixed ..).mpr ⟨h i,u i,v i,rows i⟩

/-- A private Boolean spin has a simultaneous extension iff no pair of tails demands
opposite settings. Each tail is represented by the colour it forbids, when uniform. -/
theorem eliminate_spin {I : Type} (forbids : I → Bool → Prop) :
    (∃ b, ∀ i, ¬ forbids i b) ↔ ∀ i j, ¬ (forbids i false ∧ forbids j true) := by
  classical
  constructor
  · rintro ⟨b,good⟩ i j ⟨h,k⟩
    cases b with
    | false => exact good i h
    | true => exact good j k
  · intro pairs
    by_cases h : ∃ i, forbids i false
    · obtain ⟨i,hi⟩ := h
      exact ⟨true, fun j hj => pairs i j ⟨hi,hj⟩⟩
    · exact ⟨false, fun i hi => h ⟨i,hi⟩⟩

theorem joined_tail {I J : Type} (left : I → Bool) (right : J → Bool) :
    (¬ ∃ b, (∀ i, left i = b) ∧ ∀ j, !(right j) = b) ↔
      (¬ ((∀ i, left i = false) ∧ ∀ j, right j = true)) ∧
      ¬ ((∀ i, left i = true) ∧ ∀ j, right j = false) := by
  simp [Bool.exists_bool]

theorem four_gate (a b c d : Bool) :
    ((a ^^ b ^^ c ^^ d) = false) ↔ d = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem quotient_rows {X Y I : Type} (observe : X → Y) (forbid : I → Y) (x : X) :
    (∀ i, observe x ≠ forbid i) ↔ ¬ ∃ i, observe x = forbid i := by
  exact ⟨fun h ⟨i,hi⟩ => h i hi,fun h i hi => h ⟨i,hi⟩⟩

theorem half_obstruction {X : Type} (same : X → Bool) (flip : X → X)
    (toggle : ∀ x, same (flip x) = !(same x)) (allows : X → Prop) (b : Bool)
    (law : ∀ x, allows x → same x = b) (x : X) :
    ¬ (allows x ∧ allows (flip x)) := by
  rintro ⟨hx,hy⟩
  have h := law (flip x) hy
  rw [toggle,law x hx] at h
  cases b <;> contradiction

def parity : List Bool → Bool
  | [] => false
  | v :: rest => v ^^ parity rest

theorem parity_flip (head tail : List Bool) (x : Bool) :
    parity (head ++ (!x) :: tail) = !(parity (head ++ x :: tail)) := by
  induction head with
  | nil =>
    simp only [List.nil_append,parity]
    cases x <;> cases (parity tail) <;> rfl
  | cons a p ih =>
    simp only [List.cons_append,parity]
    rw [ih]
    cases a <;> cases (parity (p ++ x :: tail)) <;> rfl

theorem omit_port {I : Type} (x y : I → Bool) (observed : I → Prop)
    (same : ∀ i, observed i → x i = y i) (forbidden : I → Bool) (b : Bool) :
    (∀ i, observed i → x i = (forbidden i ^^ b)) ↔
      ∀ i, observed i → y i = (forbidden i ^^ b) := by
  exact ⟨fun h i hi => (same i hi).symm.trans (h i hi),
         fun h i hi => (same i hi).trans (h i hi)⟩

theorem clock_stall (m d pairs : Nat) (incidence : d ≤ m) (growth : d < pairs) :
    m < m - d + pairs := by omega

end GAlgebra.SatReadback.SignedInterface
