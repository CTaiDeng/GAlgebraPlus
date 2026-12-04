import GAlgebra.SatMajorityCells

namespace GAlgebra.SatReadback.ExteriorFields

open Eikonal

def improves (gain : Int) (toward : Bool) := 0 < gain ∨ (gain = 0 ∧ toward = true)

theorem all_completions (a mass : Int) (toward : Bool) (hm : 0 ≤ mass) :
    (∀ z : Int, -mass ≤ z → z ≤ mass → improves (a+z) toward) ↔ improves (a-mass) toward := by
  unfold improves
  constructor
  · intro h
    have z := h (-mass) (Int.le_refl _) (by omega)
    simpa [Int.sub_eq_add_neg] using z
  · intro h z hz _
    rcases h with pos | ⟨zero,pref⟩
    · exact Or.inl (by omega)
    · by_cases strict : 0<a+z
      · exact Or.inl strict
      · exact Or.inr ⟨by omega,pref⟩

theorem rank_step (n before after d e : Nat) (he : e ≤ n)
    (move : after < before ∨ after=before ∧ e<d) :
    (n+1)*after+e < (n+1)*before+d := by
  rcases move with h | ⟨rfl,h⟩
  · have h' := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    omega
  · omega

inductive Run {X : Type} (move : X → X → Prop) : Nat → X → X → Prop where
  | stop (x) : Run move 0 x x
  | step {n x y z} : move x y → Run move n y z → Run move (n+1) x z

theorem settle_read {X : Type} (rank : X → Nat) (move : X → X → Prop)
    (down : ∀ x y, move x y → rank y < rank x) (x : X) :
    ∃ n y, Run move n x y ∧ (∀ z, ¬ move y z) ∧ n + rank y ≤ rank x := by
  classical
  by_cases h : ∃ z, move x z
  · obtain ⟨z,hz⟩ := h
    have lt := down x z hz
    obtain ⟨n,y,path,stop,cap⟩ := settle_read rank move down z
    exact ⟨n+1,y,.step hz path,stop,by omega⟩
  · exact ⟨0,x,.stop _,fun z hz => h ⟨z,hz⟩,by omega⟩
termination_by rank x

theorem repair_row (a b c p q r : Bool)
    (good : MajorityCells.mixed a b c=true → p=q ∧ p=r)
    (bad : MajorityCells.mixed a b c=false → MajorityCells.mixed p q r=true) :
    MajorityCells.mixed (a^^p) (b^^q) (c^^r)=true := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> simp_all [MajorityCells.mixed]

def spin (b : Bool) : Int := if b then 1 else -1
def dot : List Int → List Bool → Int
  | a::as, b::bs => a*spin b + dot as bs
  | _, _ => 0

def addField : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: addField as bs

private theorem add_dot (a b : List Int) (word : List Bool) :
    dot (addField a b) word = dot a word + dot b word := by
  induction a generalizing b word with
  | nil => simp [addField,dot]
  | cons a rest ih =>
    cases b with
    | nil => simp [addField,dot]
    | cons b bs =>
      cases word with
      | nil => simp [addField,dot]
      | cons v vs => simp [addField,dot,ih,Int.add_mul]; omega

private theorem scale_dot (a : List Int) (s : Int) (word : List Bool) :
    dot (a.map (s*·)) word = s * dot a word := by
  induction a generalizing word with
  | nil => simp [dot]
  | cons v vs ih =>
    cases word with
    | nil => simp [dot]
    | cons b w => simp [dot,ih,Int.mul_add,Int.mul_assoc]

def quadratic : List (List Int) → List Bool → Int
  | c::cs, b::bs => spin b * dot c bs + quadratic cs bs
  | _, _ => 0

structure State where
  field : List Int
  cost : Int
  deriving DecidableEq, Inhabited, Repr

def advance (col : List Int) (b : Bool) (p : State) : State :=
  ⟨addField p.field.tail (col.map (spin b * ·)), p.cost + spin b * p.field.headD 0⟩

def value (p : State) (cs : List (List Int)) (word : List Bool) :=
  p.cost + dot p.field word + quadratic cs word

theorem advance_read (col : List Int) (cs : List (List Int)) (p : State) (b : Bool) (w : List Bool) :
    value (advance col b p) cs w = value p (col::cs) (b::w) := by
  rcases p with ⟨f,q⟩
  cases f with
  | nil => simp [advance,value,addField,scale_dot,dot,quadratic,Int.add_assoc]
  | cons a fs =>
    simp [advance,value,add_dot,scale_dot,dot,quadratic]
    rw [Int.mul_comm (spin b) a]
    omega

def children (c : List Int) (ps : List State) :=
  ps.flatMap fun p => [advance c false p,advance c true p]

def covers (small full : List State) :=
  small.all full.contains && full.all fun p => small.any fun q => q.field == p.field && decide (q.cost ≤ p.cost)

private theorem lower (a b : List State) (ok : covers a b=true) (p : State) (hp : p∈b) :
    ∃ q∈a, q.field=p.field ∧ q.cost≤p.cost := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p hp
  simpa using h

def replay : List (List Int) → List (List State) → List State → Option (List State)
  | [], [], ps => some ps
  | c::cs, next::ts, ps => if covers next (children c ps) then replay cs ts next else none
  | _, _, _ => none

/-- Every actual exterior word has a surviving terminal of no larger cost. -/
theorem replay_read (cs : List (List Int)) (ts : List (List State)) (ps last : List State)
    (ok : replay cs ts ps=some last) (p : State) (hp : p∈ps) (w : List Bool) (size : w.length=cs.length) :
    ∃ q∈last, q.cost ≤ value p cs w := by
  induction cs generalizing ts ps p w with
  | nil =>
    cases ts with
    | nil =>
      have eq : ps=last := by simpa [replay] using ok
      subst last
      exact ⟨p,hp,by cases w <;> simp_all [value,dot,quadratic]⟩
    | cons => simp [replay] at ok
  | cons c cs ih =>
    cases ts with
    | nil => simp [replay] at ok
    | cons next ts =>
      cases w with
      | nil => simp at size
      | cons b w =>
        simp only [replay] at ok
        split at ok
        next pass =>
          have member : advance c b p ∈ children c ps := by
            apply List.mem_flatMap.mpr
            exact ⟨p,hp,by cases b <;> simp⟩
          obtain ⟨r,hr,eq,le⟩ := lower _ _ pass _ member
          obtain ⟨q,hq,bound⟩ := ih ts next ok r hr w (by simpa using size)
          refine ⟨q,hq,?_⟩
          rw [←advance_read]
          unfold value at bound ⊢
          rw [eq] at bound
          omega
        next => simp at ok

/-- Conversely every retained record has an actual chain of spin choices. -/
theorem replay_lift (cs : List (List Int)) (ts : List (List State)) (ps last : List State)
    (ok : replay cs ts ps=some last) (q : State) (hq : q∈last) :
    ∃ p∈ps, ∃ w, w.length=cs.length ∧ value p cs w=q.cost := by
  induction cs generalizing ts ps with
  | nil =>
    cases ts with
    | nil =>
      have eq : ps=last := by simpa [replay] using ok
      subst last
      exact ⟨q,hq,[],rfl,by cases q with | mk f a => cases f <;> simp [value,dot,quadratic]⟩
    | cons => simp [replay] at ok
  | cons c cs ih =>
    cases ts with
    | nil => simp [replay] at ok
    | cons next ts =>
      simp only [replay] at ok
      split at ok
      next pass =>
        obtain ⟨r,hr,w,len,eq⟩ := ih ts next ok
        have member := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 r hr)
        obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact ⟨p,hp,false::w,by simp [len],(advance_read ..).symm.trans eq⟩
        · exact ⟨p,hp,true::w,by simp [len],(advance_read ..).symm.trans eq⟩
      next => simp at ok

abbrev Edge := (Nat × Nat) × Bool

def edge (a b : Nat) (s : Bool) : Edge := (BalancedCuts.key a b,s)
def edgeValue (x : Assignment) (e : Edge) :=
  spin e.2 * spin (x e.1.1) * spin (x e.1.2)
def total (x : Assignment) (es : List Edge) := (es.map (edgeValue x)).sum

private theorem edge_read (x : Assignment) (a b : Nat) (s : Bool) :
    edgeValue x (edge a b s) = spin s * spin (x a) * spin (x b) := by
  unfold edgeValue edge BalancedCuts.key
  split <;> dsimp <;> ac_rfl

def litEdge (l r : Literal) := edge l.1 r.1 (l.2 == r.2)
def edges (f : BalancedCuts.Face) := [litEdge f.a f.b,litEdge f.a f.c,litEdge f.b f.c]

private theorem face_read (x : Assignment) (f : BalancedCuts.Face)
    (p : evalClause x f.positive=true) (q : evalClause x f.negative=true) : total x (edges f) = -1 := by
  rcases f with ⟨⟨i,a⟩,⟨j,b⟩,⟨k,c⟩⟩
  cases hi : x i <;> cases hj : x j <;> cases hk : x k <;> cases a <;> cases b <;> cases c <;>
    simp_all [total,edges,litEdge,edge_read,spin,evalClause,BalancedCuts.Face.positive,BalancedCuts.Face.negative]

structure Row where
  face : BalancedCuts.Face
  yes : List Nat
  no : List Nat
  deriving Inhabited

def supported (raw : Array Clause) (r : Row) :=
  MajorityCells.derived raw r.yes r.face.positive && MajorityCells.derived raw r.no r.face.negative

theorem source_read (f : Formula) (rs : List Row) (x : Assignment) (hx : ModelCode.Model f x)
    (ok : rs.all (supported f.toArray)=true) : total x (rs.flatMap fun r => edges r.face) = -(rs.length:Int) := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have hh : supported f.toArray r=true ∧ rs.all (supported f.toArray)=true := by simpa using ok
    have h := Bool.and_eq_true_iff.mp hh.1
    have z := face_read x r.face
      (MajorityCells.derived_read _ _ _ _ h.1 hx) (MajorityCells.derived_read _ _ _ _ h.2 hx)
    have t := ih hh.2
    simp only [List.flatMap_cons,total,List.map_append,List.sum_append] at z t ⊢
    rw [z,t]
    simp
    omega

abbrev Column := List (List Bool)
def weight (s : List Bool) := (s.map spin).sum
def emitted (u : Nat) : List Nat → Column → List Edge
  | v::vs, s::cs => (s.map (edge u v)) ++ emitted u vs cs
  | _, _ => []
def matrixEdges : List Nat → List Column → List Edge
  | u::vs, c::cs => emitted u vs c ++ matrixEdges vs cs
  | _, _ => []
def matrix (cs : List Column) := cs.map fun c => c.map weight

private theorem cell_read (x : Assignment) (u v : Nat) (s : List Bool) :
    total x (s.map (edge u v)) = spin (x u) * (weight s * spin (x v)) := by
  induction s with
  | nil => simp [total,weight]
  | cons a s ih =>
    simp only [List.map_cons,total,List.sum_cons,edge_read,weight] at ih ⊢
    rw [ih,Int.add_mul,Int.mul_add]
    ac_rfl

private theorem column_read (x : Assignment) (u : Nat) (vs : List Nat) (c : Column) :
    total x (emitted u vs c) = spin (x u) * dot (c.map weight) (vs.map x) := by
  induction vs generalizing c with
  | nil => cases c <;> simp [emitted,total,dot]
  | cons v vs ih =>
    cases c with
    | nil => simp [emitted,total,dot]
    | cons s cs =>
      have a := cell_read x u v s
      have b := ih cs
      simp only [emitted,List.map_cons,dot,total,List.map_append,List.sum_append] at a b ⊢
      rw [a,b,Int.mul_add]

theorem matrix_read (x : Assignment) (vs : List Nat) (cs : List Column) :
    total x (matrixEdges vs cs) = quadratic (matrix cs) (vs.map x) := by
  induction vs generalizing cs with
  | nil => cases cs <;> simp [matrixEdges,total,matrix,quadratic]
  | cons v vs ih =>
    cases cs with
    | nil => simp [matrixEdges,total,matrix,quadratic]
    | cons c cs =>
      have a := column_read x v vs c
      have b := ih cs
      simp only [matrixEdges,matrix,List.map_cons,quadratic,total,List.map_append,List.sum_append] at a b ⊢
      rw [a,b]

structure Certificate where
  names : List Nat
  rows : List Row
  columns : List Column
  tables : List (List State)
  deriving Inhabited

def order (a b : Edge) := decide (a.1.1 < b.1.1 ∨ a.1.1=b.1.1 ∧
  (a.1.2 < b.1.2 ∨ a.1.2=b.1.2 ∧ (a.2=false ∨ b.2=true)))

private theorem sum_perm {a b : List Int} (p : a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k
def start : State := ⟨[],0⟩
def denies (f : Formula) (c : Certificate) := Id.run do
  if !(c.rows.all (supported f.toArray)) || c.names.length != c.columns.length then return false
  let a := c.rows.flatMap fun r => edges r.face
  let b := matrixEdges c.names c.columns
  if a.mergeSort order != b.mergeSort order then return false
  let some last := replay (matrix c.columns) c.tables [start] | return false
  return last.all fun p => decide (-(c.rows.length:Int) < p.cost)

theorem denies_read (f : Formula) (c : Certificate) (ok : denies f c=true) : ¬ CutEnergy.HasModel f := by
  rintro ⟨x,hx⟩
  simp only [denies,Id.run] at ok
  split at ok
  next => simp at ok
  next h =>
    have ⟨supportedRows,len⟩ : c.rows.all (supported f.toArray)=true ∧ c.names.length=c.columns.length := by
      simpa using h
    split at ok
    next => simp at ok
    next eq =>
      let es := c.rows.flatMap fun r => edges r.face
      let ms := matrixEdges c.names c.columns
      have sorted : es.mergeSort order=ms.mergeSort order := by simpa [es,ms] using eq
      have perm : es.Perm ms := (List.mergeSort_perm _ order).symm.trans (sorted ▸ List.mergeSort_perm _ order)
      have costs : total x es=total x ms := sum_perm (perm.map (edgeValue x))
      have raw := source_read f c.rows x hx supportedRows
      have graph := matrix_read x c.names c.columns
      split at ok
      next last run =>
        obtain ⟨p,hp,low⟩ := replay_read _ _ _ _ run start (by simp) (c.names.map x) (by simpa [matrix] using len)
        have high := of_decide_eq_true (List.all_eq_true.mp ok p hp)
        change total x es = _ at raw
        change total x ms = _ at graph
        simp only [value,start,dot,Int.zero_add] at low
        omega
      next => simp at ok

def check? (f : Formula) (ones : Option (List Nat)) (cert : Option Certificate) : Option Bool := do
  if let some w := ones then return ← MajorityCells.check? f (some w) #[] [] none
  let c ← cert
  if denies f c then return false else none

theorem check_read (f : Formula) (ones : Option (List Nat)) (cert : Option Certificate) (v : Bool)
    (ok : check? f ones cert=some v) : (v=true ↔ CutEnergy.HasModel f) := by
  cases ones with
  | some w => exact MajorityCells.check_read _ _ _ _ _ _ (by simpa [check?] using ok)
  | none =>
    cases cert with
    | none => simp [check?] at ok
    | some c =>
      have ⟨pass,eq⟩ : denies f c=true ∧ v=false := by simpa [check?] using ok
      subst v
      exact ⟨by simp,fun yes => False.elim (denies_read _ _ pass yes)⟩

def norm (v : List Int) := (v.map SpinFolds.absv).sum
def aligned (v : List Int) := v.map fun a => decide (0≤a)

private theorem dot_nil (v : List Int) : dot v []=0 := by cases v <;> rfl

private theorem dot_bound (v : List Int) (w : List Bool) : dot v w ≤ norm v := by
  induction v generalizing w with
  | nil => simp [dot,norm]
  | cons a v ih =>
    have nz := ih []
    rw [dot_nil] at nz
    cases w with
    | nil => simp [dot,norm,SpinFolds.absv] at *; split <;> omega
    | cons b w =>
      have h := ih w
      cases b <;> simp [dot,norm,spin,SpinFolds.absv] at * <;> split <;> omega

private theorem attained (v : List Int) : dot v (aligned v) = norm v := by
  induction v with
  | nil => simp [dot,norm]
  | cons a v ih =>
    by_cases h : 0≤a
    · have neg : ¬a<0 := by omega
      simp [aligned,dot,norm,spin,SpinFolds.absv,h,neg] at ih ⊢
      omega
    · have neg : a<0 := by omega
      simp [aligned,dot,norm,spin,SpinFolds.absv,h,neg] at ih ⊢
      omega

theorem dominance (v : List Int) (cap : Int) :
    (∀ w : List Bool, w.length=v.length → dot v w ≤ cap) ↔ norm v ≤ cap := by
  constructor
  · intro h
    simpa [attained] using h (aligned v) (by simp [aligned])
  · exact fun h w _ => Int.le_trans (dot_bound v w) h

theorem strict_region (before after sites loss : Nat)
    (forest : loss < sites) (gain : before + sites ≤ after + loss) : before < after := by omega

theorem matched_field (base w : Int) (sign : w=1 ∨ w= -1) (a b : Bool)
    (eq : base+w*spin a=base+w*spin b) : a=b := by
  rcases sign with rfl | rfl <;> cases a <;> cases b <;> simp_all [spin]

end GAlgebra.SatReadback.ExteriorFields
