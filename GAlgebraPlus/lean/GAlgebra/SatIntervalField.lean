import GAlgebra.SatSpinGram

namespace GAlgebra.SatReadback.IntervalField

/-- The old receipt stays attached to the original six subtypes. -/
def knownBit : SixTypes.Kind → Option Bool
  | .one | .fourA => some false
  | .two | .threeA => some true
  | .threeB | .fourB => none

def frontBit (candidate excluded : Bool) (receipt : Option Bool) : Option Bool :=
  if !candidate then some false else if !excluded then some true else receipt

theorem fold_exact (a e s : Bool) (d : Option Bool) :
    knownBit (SixTypes.classify a e d s) = frontBit a e d := by
  cases a <;> cases e <;> cases s <;> cases d with
  | none => decide
  | some b => cases b <;> decide

theorem raw_front (f : Formula) (d : Formula → Option Bool) :
    (SixTypes.front f d).map SixTypes.Kind.accepts =
      frontBit (SixTypes.candidate f) (SixTypes.excluded f) (d f) := by
  cases a : SixTypes.candidate f <;> cases e : SixTypes.excluded f <;> cases hd : d f with
  | none => simp [SixTypes.front,frontBit,a,e,hd,SixTypes.Kind.accepts]
  | some b => cases b <;> simp [SixTypes.front,frontBit,a,e,hd,SixTypes.Kind.accepts]

theorem unresolved_gate (a e : Bool) (d : Option Bool) :
    frontBit a e d=none ↔ a=true ∧ e=true ∧ d=none := by
  cases a <;> cases e <;> simp [frontBit]

/-- Run the next chart on the unresolved input only. -/
def advance (old : Option Bool) (chart : Unit → Option Bool) : Option Bool :=
  match old with
  | some b => some b
  | none => chart ()

theorem advance_receipt (old : Option Bool) (chart : Unit → Option Bool) (b : Bool) :
    advance old chart=some b ↔ old=some b ∨ (old=none ∧ chart ()=some b) := by
  cases old <;> simp [advance]

theorem advance_unknown (old : Option Bool) (chart : Unit → Option Bool) :
    advance old chart=none ↔ old=none ∧ chart ()=none := by
  cases old <;> simp [advance]

def refine {X : Type} (x : X) : List (X → Option Bool) → Option Bool
  | [] => none
  | c :: cs => advance (c x) (fun _ => refine x cs)

theorem refine_unknown {X : Type} (x : X) (cs : List (X → Option Bool)) :
    refine x cs=none ↔ ∀ c ∈ cs, c x=none := by
  induction cs with
  | nil => simp [refine]
  | cons c cs ih => simp [refine,advance_unknown,ih]

theorem refine_sound {X : Type} (x : X) (cs : List (X → Option Bool)) (truth : Bool)
    (sound : ∀ c ∈ cs, ∀ b, c x=some b → b=truth) (b : Bool) (hit : refine x cs=some b) : b=truth := by
  induction cs with
  | nil => simp [refine] at hit
  | cons c cs ih =>
    rcases (advance_receipt ..).mp hit with h | ⟨_,h⟩
    · exact sound c (by simp) b h
    · exact ih (fun g hg => sound g (by simp [hg])) h

abbrev Between (h a b : Bool) : Prop := h = a ∨ h = b

theorem signed_row (h a b : Bool) : Between h a b ↔ MedianResidual.Mixed (!h) a b := by
  cases h <;> cases a <;> cases b <;> decide

theorem private_slack (h a b : Bool) :
    Between h a b ↔ ∃ w : Bool, h.toNat + w.toNat = a.toNat + b.toNat := by
  cases h <;> cases a <;> cases b <;> decide

/-- Pick an actual gap in a common integer-scaled field. Each side has one common bit. -/
theorem round_row (h a b lo hi r : Nat) (gap : lo+r < hi)
    (vh : h ≤ lo ∨ hi ≤ h) (va : a ≤ lo ∨ hi ≤ a) (vb : b ≤ lo ∨ hi ≤ b)
    (lower : a ≤ h+r ∨ b ≤ h+r) (upper : h ≤ a+r ∨ h ≤ b+r) :
    Between (decide (hi ≤ h)) (decide (hi ≤ a)) (decide (hi ≤ b)) := by
  by_cases x : hi ≤ h <;> by_cases y : hi ≤ a <;> by_cases z : hi ≤ b <;>
    simp_all [Between] <;> omega

private theorem sum_bound (xs : List Nat) (r : Nat) (h : ∀ k ∈ xs, k ≤ r) :
    xs.sum ≤ xs.length * r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun k hk => h k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem some_gap (gaps : List Nat) (r : Nat) (h : gaps.length * r < gaps.sum) :
    ∃ g ∈ gaps, r < g := by
  apply Classical.byContradiction
  intro missing
  have hg : ∀ k ∈ gaps, k ≤ r := by
    intro k hk
    by_cases le : k ≤ r
    · exact le
    · exact False.elim (missing ⟨k,hk,by omega⟩)
  have bound := sum_bound gaps r hg
  omega

/-- A directed selector path of k edges carries at most k units of scaled residual. -/
inductive Walk {V : Type} (edge : V → V → Prop) (s : V) : V → Nat → Prop where
  | nil : Walk edge s s 0
  | snoc {u v k} : Walk edge s u k → edge u v → Walk edge s v (k+1)

theorem path_cost {V : Type} {edge : V → V → Prop} (h : V → Nat) (r : Nat)
    (step : ∀ u v, edge u v → h v ≤ h u+r) {s t k} (path : Walk edge s t k) :
    h t ≤ h s+k*r := by
  induction path with
  | nil => simp
  | snoc pre e ih =>
    have bound := step _ _ e
    rw [Nat.add_mul]
    omega

theorem clipped_step (a b d : Nat) (h : b ≤ a+1) : min b d ≤ min a d + 1 := by omega

/-- States outside reachability may take the high bit. No directed edge exits the low set. -/
theorem unreachable_read {V : Type} (seen : V → Bool) (s t : V)
    (lo : seen s=true) (hi : seen t=false) (edge : V → V → Prop)
    (closed : ∀ u v, edge u v → seen u=true → seen v=true) :
    (!seen s)=false ∧ (!seen t)=true ∧
      ∀ u v, edge u v → ((!seen v).toNat ≤ (!seen u).toNat) := by
  refine ⟨by simp [lo], by simp [hi], ?_⟩
  intro u v huv
  have moves := closed u v huv
  cases a : seen u <;> cases b : seen v <;> simp_all

/-- Acyclic parent selection stops at a free vertex. -/
def terminal {V : Type} (rank : V → Nat) (next : V → Option V)
    (down : ∀ v p, next v=some p → rank p < rank v) (v : V) : V :=
  match _h : next v with
  | none => v
  | some p => terminal rank next down p
termination_by rank v
decreasing_by exact down v p _h

theorem terminal_step {V : Type} (rank : V → Nat) (next : V → Option V)
    (down : ∀ v p, next v=some p → rank p < rank v) (v p : V) (edge : next v=some p) :
    terminal rank next down v = terminal rank next down p := by
  rw [terminal]
  split <;> grind

theorem terminal_free {V : Type} (rank : V → Nat) (next : V → Option V)
    (down : ∀ v p, next v=some p → rank p < rank v) (v : V) (free : next v=none) :
    terminal rank next down v=v := by
  rw [terminal]
  split <;> grind

theorem same_terminal {V : Type} (rank : V → Nat) (next : V → Option V)
    (down : ∀ v p, next v=some p → rank p < rank v) {s t : V} {k : Nat}
    (path : Walk (fun u v => next u=some v) s t k) :
    terminal rank next down s=terminal rank next down t := by
  induction path with
  | nil => rfl
  | snoc pre e ih => exact ih.trans (terminal_step rank next down _ _ e)

theorem endpoint_separation {V : Type} (x y : V) : x≠y ↔ ∃ c : V → Bool, c x=false ∧ c y=true := by
  classical
  constructor
  · intro h
    exact ⟨fun v => decide (v=y),by simp [h],by simp⟩
  · rintro ⟨c,hx,hy⟩ rfl
    simp_all

/-- Every retained state has a retained parent in every demanded row. A rejected
single-row state either follows the protected path or has a wholly rejected row. -/
theorem viable_colour {V I : Type} (keep path : V → Prop) (row : V → I → Prop)
    (parent : V → I → V → Prop) (avoid : ∀ v, path v → ¬ keep v)
    (retained : ∀ v, keep v → ∀ i, row v i → ∃ p, parent v i p ∧ keep p)
    (protectedPath : ∀ v, path v → ∀ i, row v i → ∃ p, parent v i p ∧ path p)
    (nonempty : ∀ v i, row v i → ∃ p, parent v i p)
    (failed : ∀ v, ¬ keep v → ¬ path v → (∃ i, row v i) →
       ∃ j, row v j ∧ ∀ p, parent v j p → ¬ keep p)
    (single : ∀ v, ¬ keep v → ∀ i j, row v i → row v j → i=j) :
    ∀ v i, row v i → ∃ p, parent v i p ∧ (keep p ↔ keep v) := by
  intro v i hi
  by_cases inside : keep v
  · obtain ⟨p,hp,hk⟩ := retained v inside i hi
    exact ⟨p,hp,iff_of_true hk inside⟩
  by_cases onPath : path v
  · obtain ⟨p,hp,hk⟩ := protectedPath v onPath i hi
    exact ⟨p,hp,iff_of_false (avoid p hk) inside⟩
  obtain ⟨j,hj,f⟩ := failed v inside onPath ⟨i,hi⟩
  obtain rfl := single v inside i j hi hj
  obtain ⟨p,hp⟩ := nonempty v i hi
  exact ⟨p,hp,iff_of_false (f p hp) inside⟩

def Requires {V : Type} (s : V → Bool → Prop) (x : V → Bool) : Prop :=
  ∀ v b, s v b → x v=b

def demand {V : Type} (s : V → Bool → Prop) (v : V) (b : Bool) (w : V) (c : Bool) :=
  s w c ∨ (w=v ∧ c=b)

theorem demand_read {V : Type} (s : V → Bool → Prop) (x : V → Bool) (v : V) (b : Bool) :
    Requires (demand s v b) x ↔ Requires s x ∧ x v=b := by
  constructor
  · intro h
    exact ⟨fun u c hu => h u c (Or.inl hu), h v b (Or.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨h,k⟩ u c (hu|⟨rfl,rfl⟩)
    · exact h u c hu
    · exact k

theorem split_parent {V : Type} (s : V → Bool → Prop) (x : V → Bool) (a c : V) (b : Bool) :
    (Requires s x ∧ Between b (x a) (x c)) ↔
      Requires (demand s a b) x ∨ Requires (demand s c b) x := by
  simp only [demand_read, Between]
  grind

theorem absorb {V : Type} (s t : V → Bool → Prop) (x : V → Bool)
    (weaker : ∀ v b, s v b → t v b) : (Requires s x ∨ Requires t x) ↔ Requires s x :=
  ⟨fun h => h.elim id (fun ht v b hv => ht v b (weaker v b hv)), Or.inl⟩

theorem shared_head {I V : Type} (a c : I → V) (x : V → Bool) (b : Bool) :
    (∀ i, Between b (x (a i)) (x (c i))) ↔
      ∃ pick : I → Bool, ∀ i, x (if pick i then a i else c i)=b := by
  constructor
  · intro h
    refine ⟨fun i => decide (x (a i)=b),?_⟩
    intro i
    by_cases hit : x (a i)=b
    · simp [hit]
    · simpa [hit] using ((h i).resolve_left (fun e => hit e.symm)).symm
  · rintro ⟨pick,h⟩ i
    have ok := h i
    cases e : pick i <;> simp [e] at ok
    · exact Or.inr ok.symm
    · exact Or.inl ok.symm

theorem diamond (p n z : Bool) :
    (Between false p n ∧ Between p z true ∧ Between n z true ∧ Between true p n)
      ↔ (p=(!n) ∧ z=false) := by
  cases p <;> cases n <;> cases z <;> decide

theorem clause_join (a b c : Bool) :
    (∃ h, Between h a b ∧ Between true h c) ↔ (a || b || c)=true := by
  cases a <;> cases b <;> cases c <;> decide

theorem flatten_row (v a b : Bool) :
    Between v a b ↔ ∃ w, Between w a b ∧ Between w v v := by
  cases v <;> cases a <;> cases b <;> decide

theorem pin_sum (s t : Bool) : s.toNat + t.toNat = 1 ↔ s≠t := by
  cases s <;> cases t <;> decide

theorem half_embedding {V I : Type} (v a b : I → V) :
    let y : V → Int := fun _ => 1
    let slack : I → Int := fun _ => 1
    (∀ i, y (v i)+slack i=y (a i)+y (b i)) ∧
      (∀ x, 0 < y x ∧ y x < 2) ∧ (∀ i, 0 < slack i ∧ slack i < 2) ∧
      ∀ s t : V, (0:Int)+2=y s+y t := by
  simp

/-- Transport all six original predicates through one exact yes/no boundary bit. -/
theorem six_transport (f : Formula) (d : Option Bool) (b : Bool)
    (hinge : b=true ↔ CutEnergy.HasModel f) (k : SixTypes.Kind) :
    SixTypes.Original f d k ↔
      SixTypes.Signature (SixTypes.root f .candidate) (SixTypes.root f .excluded) b d k := by
  have h := Bool.eq_iff_iff.mpr (hinge.trans (SixTypes.survivor_read f).symm)
  rw [h]
  exact SixTypes.original_iff f d k

end GAlgebra.SatReadback.IntervalField
