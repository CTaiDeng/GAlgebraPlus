import GAlgebra.SatCutEnergy

namespace GAlgebra.SatReadback.CutEnergy

open Eikonal

structure ArcFlow where
  tail : Nat
  head : Nat
  capacity : Nat
  sent : Nat
  deriving Repr, Inhabited

def crossing (x : Assignment) (a b : Nat) := x a && !x b

def cutValue (x : Assignment) : List ArcFlow → Int
  | [] => 0
  | e::es => (if crossing x e.tail e.head then (e.capacity:Int) else 0) + cutValue x es

def flux (x : Assignment) : List ArcFlow → Int
  | [] => 0
  | e::es => (bit (x e.tail) - bit (x e.head))*(e.sent:Int) + flux x es

def residualEdge (es : List ArcFlow) (i j : Nat) : Prop :=
  ∃ e ∈ es, (e.tail=i ∧ e.head=j ∧ e.sent<e.capacity) ∨
    (e.tail=j ∧ e.head=i ∧ 0<e.sent)

def Closed (edge : Nat → Nat → Prop) (x : Assignment) : Prop :=
  ∀ i j, edge i j → x i=true → x j=true

private theorem edge_bound (x : Assignment) (e : ArcFlow) (h : e.sent ≤ e.capacity) :
    (bit (x e.tail) - bit (x e.head))*(e.sent:Int) ≤
      (if crossing x e.tail e.head then (e.capacity:Int) else 0) := by
  cases a : x e.tail <;> cases b : x e.head <;> simp [bit,crossing,a,b] <;> omega

theorem weak_cut (x : Assignment) (es : List ArcFlow) (h : ∀ e ∈ es, e.sent ≤ e.capacity) :
    flux x es ≤ cutValue x es := by
  induction es with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    have a := edge_bound x e (h e (by simp))
    have b := ih (fun t ht => h t (by simp [ht]))
    simp only [flux,cutValue]; omega

private def saturated (x : Assignment) (e : ArcFlow) : Prop :=
  (x e.tail=true → x e.head=false → e.sent=e.capacity) ∧
  (x e.head=true → x e.tail=false → e.sent=0)

private theorem edge_tight (x : Assignment) (e : ArcFlow) :
    (bit (x e.tail) - bit (x e.head))*(e.sent:Int) =
      (if crossing x e.tail e.head then (e.capacity:Int) else 0) ↔ saturated x e := by
  cases a : x e.tail <;> cases b : x e.head <;> simp [bit,crossing,saturated,a,b] <;> omega

private theorem tight_edges (x : Assignment) (es : List ArcFlow) (h : ∀ e ∈ es, e.sent ≤ e.capacity) :
    flux x es = cutValue x es ↔ ∀ e ∈ es, saturated x e := by
  induction es with
  | nil => simp [flux,cutValue]
  | cons e es ih =>
    have b := fun t (ht : t∈es) => h t (by simp [ht])
    have he := edge_bound x e (h e (by simp))
    have hs := weak_cut x es b
    rw [List.forall_mem_cons,← ih b,← edge_tight]
    simp only [flux,cutValue]
    omega

theorem tight_iff_closed (x : Assignment) (es : List ArcFlow) (h : ∀ e ∈ es, e.sent ≤ e.capacity) :
    flux x es = cutValue x es ↔ Closed (residualEdge es) x := by
  rw [tight_edges x es h]
  constructor
  · intro sat i j edge yes
    obtain ⟨e,mem,(⟨rfl,rfl,space⟩ | ⟨rfl,rfl,used⟩)⟩ := edge
    · cases v : x e.head with
      | true => rfl
      | false => exact False.elim (Nat.ne_of_lt space ((sat e mem).1 yes v))
    · cases v : x e.tail with
      | true => rfl
      | false => exact False.elim (Nat.ne_of_gt used ((sat e mem).2 yes v))
  · intro closed e mem
    constructor
    · intro yes no
      by_cases full : e.sent=e.capacity
      · exact full
      · have gap : e.sent<e.capacity := by have := h e mem; omega
        have hit := closed _ _ ⟨e,mem,Or.inl ⟨rfl,rfl,gap⟩⟩ yes
        simp_all
    · intro yes no
      by_cases empty : e.sent=0
      · exact empty
      · have pos : 0<e.sent := by omega
        have hit := closed _ _ ⟨e,mem,Or.inr ⟨rfl,rfl,pos⟩⟩ yes
        simp_all

def imbalance (v : Nat) : List ArcFlow → Int
  | [] => 0
  | e::es => (if v=e.tail then (e.sent:Int) else 0) -
      (if v=e.head then (e.sent:Int) else 0) + imbalance v es

private def selectedSum (x : Assignment) (w : Nat → Int) : List Nat → Int
  | [] => 0
  | v::vs => (if x v then w v else 0) + selectedSum x w vs

private theorem sum_step (x : Assignment) (a b c : Nat → Int) (vs : List Nat) :
    selectedSum x (fun v => a v - b v + c v) vs =
      selectedSum x a vs - selectedSum x b vs + selectedSum x c vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases h : x v <;> simp [selectedSum,h,ih] <;> omega

private theorem sum_single (x : Assignment) (vs : List Nat) (nd : vs.Nodup) (i : Nat) (a : Int) :
    selectedSum x (fun v => if v=i then a else 0) vs =
      if i∈vs ∧ x i=true then a else 0 := by
  induction vs with
  | nil => simp [selectedSum]
  | cons v vs ih =>
    obtain ⟨notin,distinct⟩ := List.nodup_cons.mp nd
    by_cases eq : v=i
    · subst v
      cases h : x i <;> simp [selectedSum,ih distinct,notin,h]
    · have ne : i≠v := Ne.symm eq
      cases h : x v <;> simp [selectedSum,ih distinct,eq,ne,h]

theorem flux_balance (x : Assignment) (vs : List Nat) (nd : vs.Nodup) (es : List ArcFlow)
    (ends : ∀ e∈es, e.tail∈vs ∧ e.head∈vs) :
    selectedSum x (fun v => imbalance v es) vs = flux x es := by
  induction es with
  | nil =>
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have d := (List.nodup_cons.mp nd).2
      simp only [selectedSum,imbalance,ite_self,Int.zero_add,flux] at *
      exact ih d (by simp)
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := ends e (by simp)
    have rest := ih (fun t h => ends t (by simp [h]))
    simp only [imbalance,flux,sum_step,sum_single x vs nd,ha,hb,true_and,rest]
    cases x e.tail <;> cases x e.head <;> simp [bit]

theorem conserved_flux (x : Assignment) (n : Nat) (size : 1<n) (es : List ArcFlow)
    (ends : ∀ e∈es, e.tail<n ∧ e.head<n) (value : Int) (source : x 0=true) (sink : x 1=false)
    (conserve : ∀ v<n, imbalance v es = (if v=0 then value else 0) - (if v=1 then value else 0)) :
    flux x es = value := by
  let vs := List.range n
  have inside : ∀ e∈es, e.tail∈vs ∧ e.head∈vs := by simpa [vs] using ends
  rw [← flux_balance x vs List.nodup_range es inside]
  have same (ls : List Nat) (subset : ∀ v∈ls, v<n) :
      selectedSum x (fun v => imbalance v es) ls =
      selectedSum x (fun v => (if v=0 then value else 0)-(if v=1 then value else 0)+(0:Int)) ls := by
    induction ls with
    | nil => rfl
    | cons v ls ih =>
      simp only [selectedSum,conserve v (subset v (by simp)),Int.add_zero]
      rw [ih (fun j hj => subset j (by simp [hj]))]
      simp only [Int.add_zero]
  have empty (ls : List Nat) : selectedSum x (fun _ => 0) ls=0 := by
    induction ls with
    | nil => rfl
    | cons v ls ih => simp [selectedSum,ih]
  rw [same vs (by simp [vs]),sum_step,sum_single x vs List.nodup_range,sum_single x vs List.nodup_range,empty]
  have zero : 0<n := by omega
  simp [vs,zero,source,sink]

inductive Walk (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (i : Nat) : Walk edge i i
  | push {i j k : Nat} : Walk edge i j → edge j k → Walk edge i k

private theorem follow {edge} {x : Assignment} (closed : Closed edge x) {i j}
    (path : Walk edge i j) (start : x i=true) : x j=true := by
  induction path with
  | refl => exact start
  | push _ step ih => exact closed _ _ step ih

/-- Keep exactly the implications between visible nodes, including the two
terminals. Hidden nodes in a closed cut have an explicit least extension. -/
theorem projected_closure (edge : Nat → Nat → Prop) (visible : Nat → Prop) (y : Assignment) :
    (∃ x, Closed edge x ∧ ∀ i, visible i → x i=y i) ↔
      ∀ i, visible i → y i=true → ∀ j, visible j → Walk edge i j → y j=true := by
  constructor
  · rintro ⟨x,closed,agree⟩ i vi yi j vj path
    rw [← agree j vj]
    exact follow closed path ((agree i vi).trans yi)
  · intro pins
    classical
    let reachable (j : Nat) := ∃ i, visible i ∧ y i=true ∧ Walk edge i j
    let x (j : Nat) := decide (reachable j)
    refine ⟨x,?_,?_⟩
    · intro i j edgeStep yes
      obtain ⟨v,hv,yv,path⟩ := of_decide_eq_true yes
      exact decide_eq_true ⟨v,hv,yv,Walk.push path edgeStep⟩
    · intro j vj
      apply Bool.eq_iff_iff.mpr
      change decide (reachable j) = true ↔ _
      rw [decide_eq_true_eq]
      exact ⟨fun ⟨i,vi,hi,path⟩ => pins i vi hi j vj path,
        fun hj => ⟨j,vj,hj,Walk.refl j⟩⟩

theorem projected_minimum (es : List ArcFlow) (cap : ∀ e ∈ es, e.sent ≤ e.capacity)
    (visible : Nat → Prop) (y : Assignment) :
    (∃ x, flux x es = cutValue x es ∧ ∀ i, visible i → x i=y i) ↔
      ∀ i, visible i → y i=true → ∀ j, visible j → Walk (residualEdge es) i j → y j=true := by
  rw [← projected_closure]
  exact exists_congr fun x => and_congr (tight_iff_closed x es cap) Iff.rfl

end GAlgebra.SatReadback.CutEnergy
