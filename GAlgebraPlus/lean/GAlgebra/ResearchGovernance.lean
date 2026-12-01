import GAlgebra.ResearchFamilies

set_option autoImplicit false
namespace GAlgebra.Research.Governance

def reverseVotes {I : Type _} (p : I → Bool) (i : I) := !(p i)

/-- IIA makes each strict social comparison a function of its pair ballots.
    Three pair ballots (ab,bc,ac) are realised by individual strict orders
    exactly when agreeing ab and bc also agree with ac. Social ties are allowed. -/
structure ArrowRule (I A : Type _) where
  win : A → A → (I → Bool) → Prop
  pareto : ∀ a b, a ≠ b → win a b (fun _ => true)
  asymmetric : ∀ a b p, win a b p → ¬ win b a (reverseVotes p)
  transitive : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → ∀ ab bc ac : I → Bool,
    (∀ i, ab i = bc i → ac i = ab i) →
    win a b ab → ¬ win c b (reverseVotes bc) → win a c ac

private theorem chain {I A : Type _} (r : ArrowRule I A) {a b c : A}
    (different : a ≠ b ∧ b ≠ c ∧ a ≠ c) {ab bc ac : I → Bool}
    (profile : ∀ i, ab i = bc i → ac i = ab i) (left : r.win a b ab) (right : r.win b c bc) :
    r.win a c ac :=
  r.transitive a b c different.1 different.2.1 different.2.2 _ _ _ profile left
    (r.asymmetric _ _ _ right)

def Decisive {I A : Type _} (r : ArrowRule I A) (p : I → Bool) :=
  ∀ a b, a ≠ b → r.win a b p

theorem field_expansion {I A : Type _} (r : ArrowRule I A)
    (third : ∀ a b : A, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c)
    {a b : A} (ab : a ≠ b) {p : I → Bool} (first : r.win a b p) : Decisive r p := by
  have right {x y z : A} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (h : r.win x y p) :
      r.win x z p := chain r ⟨xy,yz,xz⟩ (fun _ _ => rfl) h (r.pareto y z yz)
  have left {x y z : A} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (h : r.win x y p) :
      r.win z y p := chain r ⟨Ne.symm xz,xy,Ne.symm yz⟩ (fun _ e => e.symm) (r.pareto z x (Ne.symm xz)) h
  obtain ⟨c,ac,bc⟩ := third a b ab
  have reverse := right bc (Ne.symm ab) (Ne.symm ac)
    (left ac ab (Ne.symm bc) (right ab ac bc first))
  intro x y xy
  by_cases xb : x = b
  · subst x
    by_cases ya : y = a
    · subst y; exact reverse
    · exact right (Ne.symm ab) xy (Ne.symm ya) reverse
  · have xbWins : r.win x b p := by
      by_cases xa : x = a
      · subst x; exact first
      · exact left ab (Ne.symm xa) (Ne.symm xb) first
    by_cases yb : y = b
    · subst y; exact xbWins
    · exact right xb xy (Ne.symm yb) xbWins

def support {I : Type _} [DecidableEq I] (voters : List I) (i : I) := decide (i ∈ voters)

theorem arrow_dictator {I A : Type _} [DecidableEq I] (r : ArrowRule I A)
    (third : ∀ a b : A, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c) (a b : A) (ab : a ≠ b)
    (voters : List I) (distinct : voters.Nodup) (all : ∀ i, i ∈ voters) :
    ∃ i ∈ voters, ∀ x y, x ≠ y → ∀ p : I → Bool, p i = true → r.win x y p := by
  obtain ⟨c,ac,bc⟩ := third a b ab
  have split (h : I) (t : List I) (disjoint : h ∉ t) (win : Decisive r (support (h::t))) :
      Decisive r (support [h]) ∨ Decisive r (support t) := by
    by_cases choice : r.win a c (support [h])
    · exact Or.inl (field_expansion r third ac choice)
    · apply Or.inr
      apply field_expansion r third (Ne.symm ab)
      apply r.transitive b c a bc (Ne.symm ac) (Ne.symm ab) (support (h::t))
        (reverseVotes (support [h])) (support t)
      · intro i
        by_cases ih : i = h <;> by_cases it : i ∈ t <;> simp_all [support,reverseVotes]
      · exact win b c bc
      · have inv : reverseVotes (reverseVotes (support [h])) = support [h] := by
          funext i
          simp [reverseVotes]
        rwa [inv]
  have singleton (s : List I) (nd : s.Nodup) (decisive : Decisive r (support s)) :
      ∃ i ∈ s, Decisive r (support [i]) := by
    induction s with
    | nil =>
      have bad := decisive a b ab
      have opp := r.asymmetric b a (fun _ => true) (r.pareto b a (Ne.symm ab))
      have empty : support ([] : List I) = reverseVotes (fun _ => true) := by
        funext i
        simp [support,reverseVotes]
      exact False.elim (opp (empty ▸ bad))
    | cons h t ih =>
      obtain ⟨disjoint,tail⟩ := List.nodup_cons.mp nd
      rcases split h t disjoint decisive with yes | yes
      · exact ⟨h,by simp,yes⟩
      · obtain ⟨j,hj,d⟩ := ih tail yes
        exact ⟨j,by simp [hj],d⟩
  have entire : support voters = fun _ => true := by funext i; simp [support,all i]
  obtain ⟨i,hi,d⟩ := singleton voters distinct (by rw [entire]; exact r.pareto)
  refine ⟨i,hi,?_⟩
  intro x y xy p vote
  obtain ⟨z,xz,yz⟩ := third x y xy
  apply chain r ⟨xz,Ne.symm yz,xy⟩ (ab := support [i]) (bc := fun _ => true)
  · intro j h
    have ji : j = i := by simpa [support] using h
    subst j
    simpa [support] using vote
  · exact d x z xz
  · exact r.pareto z y (Ne.symm yz)

def StepSafe {S A E : Type _} (allowed : S → A → Prop) (next : S → A → E → S)
    (v : S → Prop) (s : S) : Prop :=
  ∃ a, allowed s a ∧ ∀ e, v (next s a e)

/-- The union of all viable certificates is itself viable. One selector is
    good against every disturbance at every future reachable state. -/
def viable {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop) (next : S → A → E → S)
    (s : S) : Prop :=
  ∃ v : S → Prop, v s ∧ ∀ x, v x → hard x ∧ StepSafe allowed next v x

theorem viability_fixed {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop)
    (next : S → A → E → S) (s : S) :
    viable hard allowed next s ↔ hard s ∧ StepSafe allowed next (viable hard allowed next) s := by
  constructor
  · rintro ⟨v,hs,closed⟩
    obtain ⟨ok,a,legal,all⟩ := closed s hs
    exact ⟨ok,a,legal,fun e => ⟨v,all e,closed⟩⟩
  · rintro ⟨hs,a,legal,all⟩
    refine ⟨fun x => x = s ∨ viable hard allowed next x, Or.inl rfl, ?_⟩
    intro x hx
    rcases hx with rfl | ⟨v,hx,closed⟩
    · exact ⟨hs,a,legal,fun e => Or.inr (all e)⟩
    · obtain ⟨ok,b,hb,rest⟩ := closed _ hx
      exact ⟨ok,b,hb,fun e => Or.inr ⟨v,rest e,closed⟩⟩

theorem safe_selector {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop)
    (next : S → A → E → S) :
    ∃ choose : (x : {s // viable hard allowed next s}) → A, ∀ x,
      allowed x.val (choose x) ∧ ∀ e, viable hard allowed next (next x.val (choose x) e) := by
  have witness (x : {s // viable hard allowed next s}) :=
    ((viability_fixed _ _ _ _).mp x.property).2
  exact ⟨fun x => Classical.choose (witness x),fun x => Classical.choose_spec (witness x)⟩

def horizon {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop)
    (next : S → A → E → S) : Nat → S → Prop
  | 0 => hard
  | n+1 => fun s => hard s ∧ StepSafe allowed next (horizon hard allowed next n) s

theorem viable_at_horizon {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop)
    (next : S → A → E → S) (n : Nat) :
    ∀ s, viable hard allowed next s → horizon hard allowed next n s := by
  induction n with
  | zero => exact fun s h => ((viability_fixed _ _ _ s).mp h).1
  | succ n ih =>
    intro s h
    obtain ⟨hs,a,allowedA,rest⟩ := (viability_fixed _ _ _ s).mp h
    exact ⟨hs,a,allowedA,fun e => ih _ (rest e)⟩

theorem stable_horizon_iff {S A E : Type _} (hard : S → Prop) (allowed : S → A → Prop)
    (next : S → A → E → S) (n : Nat)
    (stable : ∀ s, horizon hard allowed next n s → horizon hard allowed next (n+1) s) (s : S) :
    viable hard allowed next s ↔ horizon hard allowed next n s :=
  ⟨viable_at_horizon _ _ _ n s, fun h => ⟨_,h,stable⟩⟩

def capacityStep (s : Fin 3) (_ : Unit) (shock : Bool) : Fin 3 :=
  if s = 1 ∧ shock = true then 2 else s

theorem capacity_example (s : Fin 3) :
    viable (· ≠ (2 : Fin 3)) (fun _ (_ : Unit) => True) capacityStep s ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨hard,a,_,all⟩ := (viability_fixed _ _ _ s).mp h
    have safe := ((viability_fixed _ _ _ _).mp (all true)).1
    have notOne : s ≠ 1 := by
      rintro rfl
      exact safe rfl
    omega
  · rintro rfl
    refine ⟨(· = 0),rfl,?_⟩
    rintro x rfl
    exact ⟨by decide,(),trivial,fun _ => rfl⟩

end GAlgebra.Research.Governance
