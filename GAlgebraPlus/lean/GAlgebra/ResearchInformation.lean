import GAlgebra.Law

set_option autoImplicit false
namespace GAlgebra.Research.Information

def packet {X P : Type _} (observe : X → P) (x : X) : {p : P // ∃ y, observe y = p} :=
  ⟨observe x,x,rfl⟩

/-- A chosen family of authenticated observations suffices precisely when it
    separates each pair of admissible worlds with different target readings. -/
theorem grounding_iff {X I O V : Type _} (probe : I → X → O) (target : X → V) :
    (∀ x y, target x ≠ target y → ∃ i, probe i x ≠ probe i y) ↔
    ∃ decode : {p : I → O // ∃ x, (fun i => probe i x) = p} → V,
      (∀ x, decode (packet (fun x i => probe i x) x) = target x) ∧
      ∀ other, (∀ x, other (packet (fun x i => probe i x) x) = target x) → other = decode := by
  let q := packet (fun x i => probe i x)
  constructor
  · intro separates
    apply Task.quotient_differential_sufficient q target
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    · intro x y eq
      apply Classical.byContradiction
      intro diff
      obtain ⟨i,hi⟩ := separates _ _ diff
      exact hi (congrFun (congrArg Subtype.val eq) i)
  · rintro ⟨d,hd,_⟩ x y diff
    apply Classical.byContradiction
    intro absent
    have eq : q x = q y := by
      apply Subtype.ext
      funext i
      exact Classical.byContradiction (fun hi => absent ⟨i,hi⟩)
    exact diff ((hd x).symm.trans ((congrArg d eq).trans (hd y)))

/-- Joint masses may be unnormalised. Null packets receive an explicit empty
    output, so totality does not presume that any such packet occurs. -/
theorem semantic_collision_iff {O V : Type _} (mass : O → V → Rat) (positive : ∀ o v, 0 ≤ mass o v) :
    (∀ o v w, v ≠ w → mass o v * mass o w = 0) ↔
    ∃ decode : O → Option V, (∀ o v, 0 < mass o v → decode o = some v) ∧
      ∀ o, (∀ v, mass o v = 0) → decode o = none := by
  classical
  constructor
  · intro orthogonal
    let d (o : O) : Option V := if h : ∃ v, 0 < mass o v then some (Classical.choose h) else none
    refine ⟨d,?_,?_⟩
    · intro o v hv
      have h : ∃ w, 0 < mass o w := ⟨v,hv⟩
      have eq : Classical.choose h = v := by
        apply Classical.byContradiction
        intro ne
        have z := orthogonal o _ _ ne
        have pos := Rat.mul_pos (Classical.choose_spec h) hv
        grind
      simp [d,h,eq]
    · intro o empty
      have no : ¬ ∃ v, 0 < mass o v := by rintro ⟨v,hv⟩; rw [empty v] at hv; grind
      simp [d,no]
  · rintro ⟨d,decode,_⟩ o v w ne
    by_cases hv : 0 < mass o v
    · by_cases hw : 0 < mass o w
      · exact False.elim (ne (Option.some.inj ((decode _ _ hv).symm.trans (decode _ _ hw))))
      · have lower := positive o w
        have zero : mass o w = 0 := by grind
        rw [zero]; grind
    · have lower := positive o v
      have zero : mass o v = 0 := by grind
      rw [zero]; grind

inductive Experiment (A O : Type _) where
  | finish
  | act (a : A) (rest : Experiment A O)
  | observe (branch : O → Experiment A O)

def Experiment.read {X A O : Type _} (m : Task X A O) : Experiment A O → X → O
  | .finish, x => m.observe x
  | .act a rest, x => rest.read m (m.act a x)
  | .observe branch, x => (branch (m.observe x)).read m x

def script {A O : Type _} : List A → Experiment A O
  | [] => .finish
  | a :: w => .act a (script w)

theorem script_read {X A O : Type _} (m : Task X A O) (w : List A) (x : X) :
    (script w).read m x = m.signature x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (m.act a x)

theorem adaptive_iff {X A O : Type _} (m : Task X A O) (x y : X) :
    (∀ e : Experiment A O, e.read m x = e.read m y) ↔ m.encode x = m.encode y := by
  rw [Task.encode_eq_iff]
  constructor
  · intro all w
    simpa only [script_read] using all (script w)
  · intro same e
    induction e generalizing x y with
    | finish => exact same []
    | act a rest ih => exact ih _ _ (m.behaviour_congruence a same)
    | observe branch ih =>
      have h : m.observe x = m.observe y := same []
      simp only [Experiment.read, h]
      exact ih _ _ _ same

def reportWorld : Task (Bool × Bool) Bool Bool :=
  ⟨fun a x => (a ^^ x.1,x.2), Prod.fst⟩

theorem hidden_report (o : Bool) :
    (∀ e : Experiment Bool Bool, e.read reportWorld (o,false) = e.read reportWorld (o,true)) ∧
      (o,false).2 ≠ (o,true).2 := by
  let visible : Task Bool Bool Bool := ⟨fun a x => a ^^ x,id⟩
  have proj : reportWorld.Exact visible Prod.fst := ⟨fun _ _ => rfl,fun _ => rfl⟩
  refine ⟨(adaptive_iff _ _ _).2 ((Task.encode_eq_iff ..).2 ?_), Bool.false_ne_true⟩
  intro w
  exact (proj.signature w (o,false)).trans (proj.signature w (o,true)).symm

end GAlgebra.Research.Information
