import GAlgebra.SatSpinFolds

namespace GAlgebra.SatReadback.MajorityCells

open Eikonal
abbrev Edge := Nat × Nat
abbrev Face := BalancedCuts.Face
abbrev Groups := Array (List Literal)

structure Row where
  a : Nat
  b : Nat
  c : Nat
  yes : List Nat
  no : List Nat
  deriving Inhabited

structure Cover where
  cap : Nat
  gaps : List Edge
  deriving Inhabited

structure Cell where
  face : Face
  rows : List Row
  ab : Cover
  ac : Cover
  bc : Cover
  deriving Inhabited

def pm (l : Literal) (positive : Bool) : Literal := (l.1, if positive then l.2 else !l.2)
def names (gs : Groups) (k : Nat) := gs[k]?.getD []
def memberLit (gs : Groups) (base : Literal) (i : Nat) :=
  pm (((names gs base.1)[i]?).getD (0,false)) base.2
def atWord (gs : Groups) (x : Assignment) (base : Literal) (i : Nat) :=
  BalancedCuts.literal x (memberLit gs base i)
def actual (gs : Groups) (f : Face) (r : Row) : Face :=
  ⟨memberLit gs f.a r.a,memberLit gs f.b r.b,memberLit gs f.c r.c⟩

def rr (n : Nat) := List.range n
def dims (gs : Groups) (l : Literal) := (names gs l.1).length
def complete (n m : Nat) := (rr n).flatMap fun a => (rr m).map fun b => (a,b)
def repeated (cap : Nat) (edges : List Edge) := (List.replicate cap edges).flatten
def edgeCross (x y : Nat → Bool) (e : Edge) := x e.1 != y e.2

def costs (n : Nat) (x : Nat → Bool) := (rr n).countP x
def zeros (n : Nat) (x : Nat → Bool) := (rr n).countP fun v => !x v

private theorem total (vs : List Nat) (x : Nat → Bool) :
    vs.countP x + vs.countP (fun i => !x i) = vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih => cases h : x a <;> simp [h] <;> omega

private theorem expansion (as bs : List Nat) (x y : Nat → Bool) :
    (as.flatMap (fun a => bs.map (fun b => (a,b)))).countP (edgeCross x y) =
      as.countP x * bs.countP (fun v => !y v) + as.countP (fun v => !x v) * bs.countP y := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
    cases h : x a <;> simp [Function.comp_def,edgeCross,h,Nat.add_mul,show (fun i => y i)=y from rfl] <;> omega

private theorem product_bound (a u b v : Nat) (ha : u≤a) (hb : v≤b) :
    2*(a*v+u*b) ≤ (a+u)*(b+v) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [Nat.add_mul,Nat.mul_add]
  omega

def majority (n : Nat) (x : Nat → Bool) (b : Bool) :=
  if b then zeros n x ≤ costs n x else costs n x ≤ zeros n x

theorem cross_bound (n m : Nat) (x y : Nat → Bool) (b : Bool)
    (hx : majority n x b) (hy : majority m y b) :
    (complete n m).countP (edgeCross x y) ≤ (n*m)/2 := by
  have t₁ := total (rr n) x
  have t₂ := total (rr m) y
  change costs n x + zeros n x = (rr n).length at t₁
  change costs m y + zeros m y = (rr m).length at t₂
  simp only [rr,List.length_range] at t₁ t₂
  have ct := expansion (rr n) (rr m) x y
  change (complete n m).countP (edgeCross x y) = costs n x*zeros m y+zeros n x*costs m y at ct
  cases b with
  | true =>
    have h := product_bound _ _ _ _ hx hy
    rw [t₁,t₂] at h
    omega
  | false =>
    have h := product_bound _ _ _ _ hx hy
    rw [Nat.add_comm (zeros n x),Nat.add_comm (zeros m y),t₁,t₂] at h
    omega

private theorem repeat_count (k : Nat) (es : List Edge) (p : Edge→Bool) :
    (repeated k es).countP p = k*es.countP p := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => simp [repeated,List.replicate_succ,List.countP_append,Nat.succ_mul] at ih ⊢; omega

def covered (rs : List Edge) (n m : Nat) (c : Cover) : Bool :=
  c.cap > 0 && (rs++c.gaps).mergeSort BalancedCuts.order ==
    (repeated c.cap (complete n m)).mergeSort BalancedCuts.order

theorem cover_read (rs : List Edge) (n m : Nat) (c : Cover) (ok : covered rs n m c=true)
    (x y : Nat→Bool) (b : Bool) (hx : majority n x b) (hy : majority m y b) :
    rs.countP (edgeCross x y) ≤ c.cap * ((n*m)/2) := by
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  have same : (rs++c.gaps).Perm (repeated c.cap (complete n m)) :=
    (List.mergeSort_perm _ BalancedCuts.order).symm.trans (eq ▸ List.mergeSort_perm _ BalancedCuts.order)
  have h := same.countP_eq (edgeCross x y)
  rw [List.countP_append,repeat_count] at h
  have bound := Nat.mul_le_mul_left c.cap (cross_bound n m x y b hx hy)
  omega

def mixed (u v w : Bool) := (u != v) || (u != w)
def ab (r : Row) := (r.a,r.b)
def ac (r : Row) := (r.a,r.c)
def bc (r : Row) := (r.b,r.c)

theorem row_count (rs : List Row) (x y z : Nat→Bool)
    (ok : ∀ r∈rs, mixed (x r.a) (y r.b) (z r.c)=true) :
    (rs.map ab).countP (edgeCross x y) + (rs.map ac).countP (edgeCross x z) +
      (rs.map bc).countP (edgeCross y z) = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have good := ok r List.mem_cons_self
    have h := ih (fun s hs => ok s (List.mem_cons_of_mem _ hs))
    cases p : x r.a <;> cases q : y r.b <;> cases d : z r.c <;>
      simp [mixed,p,q,d] at good <;> simp [ab,ac,bc,edgeCross,p,q,d,Nat.mul_add] at h ⊢ <;> omega

def stats (c : Cell) (na nb nc : Nat) : Bool :=
  covered (c.rows.map ab) na nb c.ab && covered (c.rows.map ac) na nc c.ac &&
    covered (c.rows.map bc) nb nc c.bc &&
    c.ab.cap*((na*nb)/2)+c.ac.cap*((na*nc)/2)+c.bc.cap*((nb*nc)/2) < 2*c.rows.length

theorem rounding (c : Cell) (na nb nc : Nat) (x y z : Nat→Bool) (a b d : Bool)
    (cert : stats c na nb nc=true) (good : ∀ r∈c.rows, mixed (x r.a) (y r.b) (z r.c)=true)
    (ha : majority na x a) (hb : majority nb y b) (hd : majority nc z d) :
    mixed a b d=true := by
  simp only [stats,Bool.and_eq_true,decide_eq_true_eq] at cert
  by_cases yes : mixed a b d=true
  · exact yes
  obtain ⟨abEq,acEq⟩ : b=a ∧ d=a := by cases a <;> cases b <;> cases d <;> simp_all [mixed]
  subst b
  subst d
  have h₁ := cover_read _ _ _ _ cert.1.1.1 x y a ha hb
  have h₂ := cover_read _ _ _ _ cert.1.1.2 x z a ha hd
  have h₃ := cover_read _ _ _ _ cert.1.2 y z a hb hd
  have ct := row_count _ _ _ _ good
  omega

def rounded (gs : Groups) (x : Assignment) (k : Nat) : Bool :=
  let n := dims gs (k,true)
  let f := atWord gs x (k,true)
  decide (zeros n f ≤ costs n f)

private theorem signed_majority (gs : Groups) (x : Assignment) (l : Literal) :
    majority (dims gs l) (atWord gs x l) (BalancedCuts.literal (rounded gs x) l) := by
  rcases l with ⟨k,b⟩
  let f := atWord gs x (k,true)
  let n := dims gs (k,true)
  change majority n _ (rounded gs x k == b)
  have hf (i) : atWord gs x (k,false) i = !(f i) := by
    dsimp [atWord,memberLit,pm,BalancedCuts.literal,f]
    cases x _ <;> cases (((names gs k)[i]?).getD (0,false)).2 <;> decide
  have flip : atWord gs x (k,false) = fun i => !f i := funext hf
  cases h : rounded gs x k with
  | true =>
    have bound : zeros n f ≤ costs n f := of_decide_eq_true h
    cases b <;> simp only [Bool.true_beq,majority,flip,zeros,costs,Bool.not_not] <;> exact bound
  | false =>
    have bound : ¬zeros n f ≤ costs n f := of_decide_eq_false h
    have rev := Nat.le_of_lt (Nat.lt_of_not_ge bound)
    cases b <;> simp only [Bool.false_beq,majority,flip,zeros,costs,Bool.not_not] <;> exact rev

def derived (raw : Array Clause) (refs : List Nat) (goal : Clause) : Bool :=
  let ps := refs.filterMap fun i => raw[i]?
  PortMoments.accepts ps ⟨List.range ps.length,goal⟩

theorem derived_read (f : Formula) (refs : List Nat) (c : Clause) (x : Assignment)
    (h : derived f.toArray refs c=true) (hx : ModelCode.Model f x) : evalClause x c=true := by
  let ps := refs.filterMap (fun i => f.toArray[i]?)
  apply PortMoments.step_read ps ⟨List.range ps.length,c⟩ x h
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hq
  exact List.all_eq_true.mp hx _ (List.mem_of_getElem? (by simpa using hi))

private theorem faces (x : Assignment) (f : Face) :
    (evalClause x f.positive=true ∧ evalClause x f.negative=true) ↔
    mixed (BalancedCuts.literal x f.a) (BalancedCuts.literal x f.b) (BalancedCuts.literal x f.c)=true := by
  rcases f with ⟨⟨a,s⟩,⟨b,t⟩,⟨c,u⟩⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases s <;> cases t <;> cases u <;>
    simp [evalClause,BalancedCuts.Face.positive,BalancedCuts.Face.negative,BalancedCuts.literal,mixed,ha,hb,hc]

def checked (raw : Array Clause) (gs : Groups) (c : Cell) : Bool :=
  stats c (dims gs c.face.a) (dims gs c.face.b) (dims gs c.face.c) && c.rows.all fun r =>
    let v := actual gs c.face r
    derived raw r.yes v.positive && derived raw r.no v.negative

def base (cs : List Cell) : Formula := cs.flatMap fun c => [c.face.positive,c.face.negative]

def originalRows (gs : Groups) (cs : List Cell) : Formula :=
  cs.flatMap fun c => c.rows.flatMap fun r =>
    let f := actual gs c.face r
    [f.positive,f.negative]

theorem constant_read (gs : Groups) (cs : List Cell) (x y : Assignment)
    (lift : ∀ c∈cs, ∀ r∈c.rows,
      atWord gs x c.face.a r.a=BalancedCuts.literal y c.face.a ∧
      atWord gs x c.face.b r.b=BalancedCuts.literal y c.face.b ∧
      atWord gs x c.face.c r.c=BalancedCuts.literal y c.face.c)
    (model : ModelCode.Model (base cs) y) : ModelCode.Model (originalRows gs cs) x := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  have pos := List.all_eq_true.mp model _ (List.mem_flatMap.mpr ⟨c,hc,by simp⟩ :
    c.face.positive ∈ base cs)
  have neg := List.all_eq_true.mp model _ (List.mem_flatMap.mpr ⟨c,hc,by simp⟩ :
    c.face.negative ∈ base cs)
  obtain ⟨a,b,d⟩ := lift c hc r hr
  have equation : mixed (atWord gs x c.face.a r.a) (atWord gs x c.face.b r.b) (atWord gs x c.face.c r.c)=true := by
    rw [a,b,d]
    exact (faces y c.face).mp ⟨pos,neg⟩
  have good := (faces x (actual gs c.face r)).mpr equation
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact good.1
  · exact good.2

theorem model_read (f : Formula) (gs : Groups) (cs : List Cell) (x : Assignment)
    (ok : cs.all (checked f.toArray gs)=true) (hx : ModelCode.Model f x) :
    ModelCode.Model (base cs) (rounded gs x) := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c hc)
  have mixedRow (r : Row) (hr : r∈c.rows) :
      mixed (atWord gs x c.face.a r.a) (atWord gs x c.face.b r.b) (atWord gs x c.face.c r.c)=true := by
    have d := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 r hr)
    exact (faces x (actual gs c.face r)).mp
      ⟨derived_read _ _ _ _ d.1 hx,derived_read _ _ _ _ d.2 hx⟩
  have m := rounding _ _ _ _ _ _ _ _ _ _ h.1 mixedRow
    (signed_majority gs x c.face.a) (signed_majority gs x c.face.b) (signed_majority gs x c.face.c)
  have out := (faces (rounded gs x) c.face).mpr m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact out.1
  · exact out.2

def check? (f : Formula) (ones : Option (List Nat)) (gs : Groups) (cs : List Cell)
    (negative : Option BalancedCuts.Certificate) : Option Bool := do
  if let some w := ones then
    let sorted := w.mergeSort.toArray
    if f.all (evalClause (fun v => sorted.binSearchContains v (· < ·))) then return true else none
  else
    let cert ← negative
    if cs.all (checked f.toArray gs) && BalancedCuts.verify (base cs) cert then return false else none

theorem check_read (f : Formula) (ones : Option (List Nat)) (gs : Groups) (cs : List Cell)
    (negative : Option BalancedCuts.Certificate) (answer : Bool) (ok : check? f ones gs cs negative=some answer) :
    (answer=true ↔ CutEnergy.HasModel f) := by
  cases ones with
  | some w =>
    simp only [check?] at ok
    split at ok
    next word => cases ok; exact ⟨fun _ => ⟨_,word⟩,fun _ => rfl⟩
    next => simp at ok
  | none =>
    cases negative with
    | none => simp [check?] at ok
    | some cert =>
      have pass : ((∀ c∈cs, checked f.toArray gs c=true) ∧ BalancedCuts.verify (base cs) cert=true) ∧
          answer=false := by simpa [check?] using ok
      obtain ⟨⟨cells,refute⟩,rfl⟩ := pass
      exact ⟨by simp,fun ⟨x,hx⟩ => False.elim (BalancedCuts.verify_read _ _ refute
        ⟨rounded gs x,model_read f gs cs x (List.all_eq_true.mpr cells) hx⟩)⟩

end GAlgebra.SatReadback.MajorityCells
