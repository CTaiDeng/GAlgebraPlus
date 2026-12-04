import GAlgebra.SatPolarAlgebra

namespace GAlgebra.SatReadback.IntegerBox

def slack (a b c : Bool) : Nat := [a,b,c].countP id
theorem clause_slack (a b c : Bool) :
    (a || b || c) = true ↔ ∃ p q : Bool, slack a b c = 1+p.toNat+2*q.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem projected_pin {X : Type} (model : X → Prop) (value : X → Int)
    (base period : Int) (bit : ∀ x, model x → value x=0 ∨ value x=1)
    (image : ∀ x, model x → ∃ z, value x=base+period*z)
    (noZero : ∀ z, base+period*z ≠ 0) :
    ∀ x, model x → value x=1 := by
  intro x hx
  obtain ⟨z,hz⟩ := image x hx
  rcases bit x hx with h|h
  · exact False.elim (noZero z (hz.symm.trans h))
  · exact h

theorem threshold_read (num den bound : Nat) (limited : den ≤ bound)
    (strict : num * bound < den) : num = 0 := by
  by_cases zero : num = 0
  · exact zero
  have one : 1 ≤ num := by omega
  have low : bound ≤ num * bound := by simpa using Nat.mul_le_mul_right bound one
  omega

theorem face_read {X I : Type} (P : X → Prop) (key : X → I) (keys : List I)
    (covers : ∀ x, P x → key x ∈ keys) :
    (∃ x, P x) ↔ ∃ i ∈ keys, ∃ x, P x ∧ key x=i := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨key x,covers x h,x,h,rfl⟩
  · rintro ⟨_,_,x,h,_⟩
    exact ⟨x,h⟩

def gate (scale t u v s r : Int) : Prop :=
  u+v=t ∧ v-u=s ∧ t+s+r=scale
instance (scale t u v s r : Int) : Decidable (gate scale t u v s r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem gate_closed (t u v s r : Int) (g : gate 1 t u v s r)
    (hu : 0≤u) (hv : 0≤v) (hs : 0≤s) (hr : 0≤r) :
    t=0 ∧ u=0 ∧ v=0 ∧ s=0 ∧ r=1 := by
  obtain ⟨a,b,c⟩ := g
  omega

theorem half_gate : gate 2 2 1 1 0 0 := by decide
theorem near_gate : gate 1 1 1 0 (-1) 1 := by decide
theorem interior_gate : gate 8 4 1 3 2 2 := by decide

structure Site where
  a : Literal
  b : Literal
  c : Literal
  deriving DecidableEq, Repr

abbrev Bits3 := Bool × Bool × Bool
def all3 : List Bits3 :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
def slots (s : Site) := [s.a,s.b,s.c]
def hit (x : Nat → Bool) (l : Literal) := x l.1 == l.2
def lit (l : Literal) (b : Bool) : Literal := (l.1,if b then !l.2 else l.2)
def ban (s : Site) (v : Bits3) := [lit s.a v.1,lit s.b v.2.1,lit s.c v.2.2]
def supported (f : Formula) (s : Site) := all3.all fun v =>
  (slack v.1 v.2.1 v.2.2 == 1) || f.any (fun c => c.all (ban s v).contains)

private theorem misses (x : Nat → Bool) (l : Literal) : hit x (lit l (hit x l))=false := by
  rcases l with ⟨v,s⟩
  cases h : x v <;> cases s <;> simp [hit,lit,h]

theorem supported_read (f : Formula) (s : Site) (x : Nat → Bool)
    (hs : supported f s = true) (model : f.all (evalClause x)=true) :
    (slots s).countP (hit x)=1 := by
  let w : Bits3 := (hit x s.a,hit x s.b,hit x s.c)
  have mem (v : Bits3) : v∈all3 := by
    obtain ⟨i,j,k⟩ := v
    cases i <;> cases j <;> cases k <;> decide
  have keep := List.all_eq_true.mp hs w (mem w)
  have zero : evalClause x (ban s w)=false := by
    change (hit x (lit s.a (hit x s.a)) || (hit x (lit s.b (hit x s.b)) ||
      (hit x (lit s.c (hit x s.c)) || false))) = false
    simp [misses]
  have good : slack w.1 w.2.1 w.2.2=1 := by
    by_cases yes : slack w.1 w.2.1 w.2.2=1
    · exact yes
    · have sub : f.any (fun c => c.all (ban s w).contains)=true := by simpa [yes] using keep
      obtain ⟨c,hc,subc⟩ := List.any_eq_true.mp sub
      obtain ⟨l,hl,positive⟩ := List.any_eq_true.mp (List.all_eq_true.mp model c hc)
      have member : l ∈ ban s w := by simpa using List.all_eq_true.mp subc l hl
      have yes' : evalClause x (ban s w)=true := List.any_eq_true.mpr ⟨l,member,positive⟩
      simp [zero] at yes'
  cases ha : hit x s.a <;> cases hb : hit x s.b <;> cases hc : hit x s.c <;>
    simp [w,slack,ha,hb,hc,slots] at good ⊢

def order (a b : Literal) := decide (a.1<b.1 ∨ a.1=b.1 ∧ (a.2=false ∨ b.2=true))
def groups (keys : List Literal) := keys.flatMap fun l => [l,l,l]
def complements (pairs : List Nat) : List Literal := pairs.flatMap fun v => [(v,true),(v,false)]
def denies (f : Formula) (ss : List Site) (keys : List Literal) (pairs : List Nat) :=
  ss.all (supported f) && ((ss.flatMap slots).mergeSort order == (groups keys++complements pairs).mergeSort order) &&
    decide (ss.length%3 ≠ pairs.length%3)

private theorem count_perm {A : Type} (p : A → Bool) {a b : List A} (h : a.Perm b) :
    a.countP p=b.countP p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.countP_cons,ih]
  | swap => simp [List.countP_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem grouped_count (x : Nat → Bool) (keys : List Literal) :
    (groups keys).countP (hit x)=3*keys.countP (hit x) := by
  induction keys with
  | nil => rfl
  | cons l ls ih =>
    change ([l,l,l]++groups ls).countP (hit x)=_
    cases h : hit x l <;> simp [ih,h] <;> omega

private theorem complement_count (x : Nat → Bool) (pairs : List Nat) :
    (complements pairs).countP (hit x)=pairs.length := by
  induction pairs with
  | nil => rfl
  | cons v vs ih =>
    change ([(v,true),(v,false)]++complements vs).countP (hit x)=_
    cases h : x v <;> simp [hit,h,ih]

private theorem site_count (f : Formula) (ss : List Site) (x : Nat → Bool)
    (accept : ss.all (supported f)=true) (model : f.all (evalClause x)=true) :
    (ss.flatMap slots).countP (hit x)=ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have ⟨a,b⟩ : supported f s=true ∧ ss.all (supported f)=true := by simpa using accept
    simp [List.countP_append,supported_read f s x a model,ih b,Nat.add_comm]

theorem denies_read (f : Formula) (ss : List Site) (keys : List Literal) (pairs : List Nat)
    (accept : denies f ss keys pairs=true) : ¬ CutEnergy.HasModel f := by
  rintro ⟨x,hx⟩
  have ⟨⟨a,b⟩,c⟩ : (ss.all (supported f)=true ∧ (ss.flatMap slots).mergeSort order =
      (groups keys++complements pairs).mergeSort order) ∧ ss.length%3≠pairs.length%3 := by simpa [denies] using accept
  have perm : (ss.flatMap slots).Perm (groups keys++complements pairs) :=
    (List.mergeSort_perm _ order).symm.trans (b ▸ List.mergeSort_perm _ order)
  have count := count_perm (hit x) perm
  rw [site_count f ss x a hx,List.countP_append,grouped_count,complement_count] at count
  omega

end GAlgebra.SatReadback.IntegerBox
