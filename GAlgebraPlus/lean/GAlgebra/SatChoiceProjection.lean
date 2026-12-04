import GAlgebra.SatIntegerBox

namespace GAlgebra.SatReadback.ChoiceProjection

open IntegerBox

theorem private_read (a b : Bool) :
    (∃ z : Bool, slack a b z=1) ↔ (a && b)=false := by
  cases a <;> cases b <;> decide

theorem three_terms {α : Type} (p : α → Prop) (a b c : List α) :
    (∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ c, p x ∨ p y ∨ p z) ↔
    (∀ x ∈ a, p x) ∨ (∀ y ∈ b, p y) ∨ (∀ z ∈ c, p z) := by
  classical
  constructor
  · intro h
    by_cases h₁ : ∀ x ∈ a, p x
    · exact Or.inl h₁
    by_cases h₂ : ∀ y ∈ b, p y
    · exact Or.inr (Or.inl h₂)
    have miss (l : List α) (no : ¬∀ v ∈ l, p v) : ∃ v ∈ l, ¬p v := by
      apply Classical.byContradiction
      intro none
      apply no
      intro v hv
      exact Classical.byContradiction (fun hn => none ⟨v,hv,hn⟩)
    obtain ⟨x,hx,nx⟩ := miss a h₁
    obtain ⟨y,hy,ny⟩ := miss b h₂
    exact Or.inr (Or.inr fun z hz => ((h x hx y hy z hz).resolve_left nx).resolve_left ny)
  · rintro (h | h | h) x hx y hy z hz
    · exact Or.inl (h x hx)
    · exact Or.inr (Or.inl (h y hy))
    · exact Or.inr (Or.inr (h z hz))

theorem block_read {X I : Type} (isRoot : X → Prop) (ok : X → I → Prop)
    (lifts : ∀ x, isRoot x ↔ ∃ i, ok x i) : (∃ x, isRoot x) ↔ ∃ x i, ok x i := by
  simp only [lifts]

def twiceExcess : Int → Nat
  | .ofNat 0 => 0
  | .ofNat (n+1) => n*(n+1)
  | .negSucc n => (n+1)*(n+2)

theorem excess_zero (v : Int) : twiceExcess v=0 ↔ v=0 ∨ v=1 := by
  cases v with
  | negSucc n => simp [twiceExcess]
  | ofNat n => cases n with
    | zero => decide
    | succ n => cases n <;> simp [twiceExcess] <;> omega

def energy (x : List Int) := (x.map twiceExcess).sum

theorem energy_zero (x : List Int) : energy x=0 ↔ ∀ v ∈ x, v=0 ∨ v=1 := by
  induction x with
  | nil => simp [energy]
  | cons v vs ih =>
    change twiceExcess v + energy vs = 0 ↔ _
    simp [excess_zero,ih]

theorem defect_unit : twiceExcess (-1)=2 ∧ twiceExcess 2=2 := by decide

theorem heat_threshold (num den models tail : Nat)
    (gap : 4*tail<den) (read : num=models*den+tail) : den<2*num ↔ 0<models := by
  cases models with
  | zero => simp at read; omega
  | succ n => rw [Nat.succ_mul] at read; omega

def values (m : Nat) : List Nat → List Nat
  | [] => [0%m]
  | w::ws => let vs := values m ws
             vs ++ vs.map (fun v => (v+w)%m)

def cost (m : Nat) : List (Nat × Bool) → Nat
  | [] => 0%m
  | (w,b)::ws => if b then (cost m ws+w)%m else cost m ws

theorem quotient_read (m : Nat) (weights : List Nat) (t : Nat) :
    t ∈ values m weights ↔ ∃ ws : List (Nat × Bool), ws.map Prod.fst=weights ∧ cost m ws=t := by
  induction weights generalizing t with
  | nil =>
    constructor
    · intro h
      have eq : t=0%m := by simpa [values] using h
      exact ⟨[],rfl,eq.symm⟩
    · rintro ⟨ws,h,k⟩
      have e : ws=[] := by simpa using h
      subst ws
      simpa [values,cost] using k.symm
  | cons w rest ih =>
    simp only [values,List.mem_append,List.mem_map]
    constructor
    · rintro (h|⟨v,h,hv⟩)
      · obtain ⟨ws,hw,hc⟩ := (ih _).mp h
        exact ⟨(w,false)::ws,by simp [hw],by simp [cost,hc]⟩
      · obtain ⟨ws,hw,hc⟩ := (ih _).mp h
        exact ⟨(w,true)::ws,by simp [hw],by simp [cost,hc,hv]⟩
    · rintro ⟨ws,hw,hc⟩
      cases ws with
      | nil => contradiction
      | cons a tail =>
        obtain ⟨v,b⟩ := a
        obtain ⟨rfl,ht⟩ : v=w ∧ tail.map Prod.fst=rest := by simpa using hw
        cases b with
        | false => exact Or.inl ((ih _).mpr ⟨tail,ht,by simpa [cost] using hc⟩)
        | true => exact Or.inr ⟨cost m tail,(ih _).mpr ⟨tail,ht,rfl⟩,by simpa [cost] using hc⟩

theorem separator_size {W H : Type} (words : List W) (group : List H) (label : W → H)
    (distinct : words.Nodup) (inside : ∀ v ∈ words, label v ∈ group)
    (separates : ∀ u ∈ words, ∀ v ∈ words, label u=label v → u=v) : words.length ≤ group.length := by
  have nd : (words.map label).Nodup := by
    induction words with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨y,hy,he⟩ := List.mem_map.mp h
        exact fresh ((separates y (by simp [hy]) x (by simp) he) ▸ hy)
      · exact ih rest (fun v hv => inside v (by simp [hv]))
          (fun u hu v hv => separates u (by simp [hu]) v (by simp [hv]))
  have sub : words.map label ⊆ group := by
    intro g hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
    exact inside w hw
  simpa using nd.length_le_of_subset sub

def opposite (l : Literal) : Literal := (l.1,!l.2)

private theorem opposite_hit (x : Nat → Bool) (l : Literal) : hit x (opposite l) = !hit x l := by
  rcases l with ⟨i,b⟩
  cases h : x i <;> cases b <;> simp [hit,opposite,h]

def trace (f : Formula) (known : List Literal) : List Nat → Bool
  | [] => false
  | i::indices =>
    match f[i]? with
    | none => false
    | some c =>
      match c.filter (fun l => !known.contains (opposite l)) with
      | [] => true
      | [l] => trace f (l::known) indices
      | _ => false

private theorem trace_read (f : Formula) (known : List Literal) (indices : List Nat) (x : Nat → Bool)
    (model : f.all (evalClause x)=true) (holds : ∀ l ∈ known, hit x l=true) :
    trace f known indices=false := by
  induction indices generalizing known with
  | nil => rfl
  | cons i indices ih =>
    cases h : f[i]? with
    | none => simp [trace,h]
    | some c =>
      obtain ⟨l,hl,hy⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c (List.mem_of_getElem? h))
      have pos : hit x l=true := hy
      have keep : opposite l ∉ known := by
        intro k
        simpa [opposite_hit,pos] using holds _ k
      have member : l ∈ c.filter (fun z => !known.contains (opposite z)) :=
        List.mem_filter.mpr ⟨hl,by simp [keep]⟩
      generalize e : c.filter (fun z => !known.contains (opposite z)) = ys at member ⊢
      cases ys with
      | nil => simp at member
      | cons q qs =>
        cases qs with
        | nil =>
          have eq : l=q := by simpa using member
          subst q
          simp only [trace,h,e]
          exact ih (l::known) (by simpa [pos] using holds)
        | cons q' qs' => simp only [trace,h,e]

theorem learned_read (f : Formula) (c : Clause) (path : List Nat) (x : Nat → Bool)
    (accept : trace f (c.map opposite) path=true) (model : f.all (evalClause x)=true) :
    evalClause x c=true := by
  cases hc : evalClause x c with
  | true => rfl
  | false =>
    have misses := List.any_eq_false.mp hc
    have holds : ∀ l ∈ c.map opposite, hit x l=true := by
      intro l h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have miss : hit x v=false := by simpa [hit] using misses v hv
      simp [opposite_hit,miss]
    rw [trace_read f _ path x model holds] at accept
    contradiction

def proofCheck (f : Formula) : List (Clause × List Nat) → Bool
  | [] => f.contains []
  | (c,path)::steps => trace f (c.map opposite) path && proofCheck (f++[c]) steps

theorem proof_read (f : Formula) (steps : List (Clause × List Nat)) (ok : proofCheck f steps=true) :
    ¬ CutEnergy.HasModel f := by
  induction steps generalizing f with
  | nil =>
    rintro ⟨x,hx⟩
    have mem : [] ∈ f := List.contains_iff_mem.mp ok
    exact Bool.false_ne_true (List.all_eq_true.mp hx [] mem)
  | cons s ss ih =>
    obtain ⟨c,path⟩ := s
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rintro ⟨x,hx⟩
    apply ih (f++[c]) b
    refine ⟨x,?_⟩
    change (f++[c]).all (evalClause x)=true
    have good : f.all (evalClause x)=true := hx
    simp [List.all_append,good,learned_read f c path x a good]

end GAlgebra.SatReadback.ChoiceProjection
