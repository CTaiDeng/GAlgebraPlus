import GAlgebra.SatAffineCount

namespace GAlgebra.SatReadback.Syndrome

open AffineJoin Eikonal Polynomial

abbrev PairForm := Row × Row

def readForm {n : Nat} (x : Bits n) (r : Row) : Bool := dot n x r.1 ^^ r.2

def liveForm {n : Nat} (x : Bits n) (p : PairForm) : Bool :=
  readForm x p.1 || readForm x p.2

def plus (r s : Row) : Row := (r.1 ^^^ s.1, r.2 ^^ s.2)

theorem read_plus {n : Nat} (x : Bits n) (a b : Row) :
    readForm x (plus a b) = (readForm x a ^^ readForm x b) := by
  simp [readForm, plus, dot_xor, Bool.xor_comm, Bool.xor_left_comm]

private def literal (vs : List Nat) (l : Literal) : Row := (2 ^ vs.idxOf l.1, !l.2)

private def decode {n : Nat} (vs : List Nat) (x : Bits n) : Assignment :=
  fun v => dot n x (2 ^ vs.idxOf v)

private theorem literal_read {n : Nat} (vs : List Nat) (x : Bits n) (l : Literal) :
    readForm x (literal vs l) = Guard.val (decode vs x) l := by
  simp only [literal, readForm, Guard.val, decode]
  cases dot n x (2 ^ vs.idxOf l.1) <;> cases l.2 <;> rfl

/-- One fresh free bit per source row. The second pair compares its entries with zero. -/
def rowForms (vs : List Nat) (i : Nat) (r : Guard.SourceRow) : List PairForm :=
  let a := literal vs r.a
  let b := literal vs r.b
  let c := literal vs r.c
  let u := 2 ^ (vs.length + i)
  [(plus a b, plus b (u,false)), ((u,true), c)]

private theorem row_eval {n : Nat} (x : Bits n) (vs : List Nat) (i : Nat) (r : Guard.SourceRow) :
    (rowForms vs i r).all (liveForm x) =
    (((Guard.val (decode vs x) r.a ^^ Guard.val (decode vs x) r.b) ||
      (Guard.val (decode vs x) r.b ^^ dot n x (2 ^ (vs.length+i)))) &&
      (!dot n x (2 ^ (vs.length+i)) || Guard.val (decode vs x) r.c)) := by
  simp only [rowForms,List.all_cons,List.all_nil,Bool.and_true,liveForm,read_plus,literal_read]
  simp [readForm]

theorem row_projection (a b c : Bool) :
    (∃ u : Bool, (((a ^^ b) || (b ^^ u)) && (!u || c)) = true) ↔ (a || b || c) = true := by
  cases a <;> cases b <;> cases c <;> decide

private theorem row_lift (a b c : Bool) (h : (a || b || c) = true) :
    let u := !a && !b
    (((a ^^ b) || (b ^^ u)) && (!u || c)) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

def names (rs : List Guard.SourceRow) := variables (rs.map Guard.clause)

def forms (rs : List Guard.SourceRow) : List PairForm :=
  rs.zipIdx.flatMap fun (r,i) => rowForms (names rs) i r

private theorem listed (rs : List Guard.SourceRow) (r : Guard.SourceRow) (hr : r ∈ rs)
    (l : Literal) (hl : l ∈ Guard.clause r) : l.1 ∈ names rs := by
  simp only [names, variables, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨r,hr,rfl⟩, l,hl,rfl⟩

private def lift (rs : List Guard.SourceRow) (y : Assignment) : Bits ((names rs).length+rs.length) :=
  let vs := names rs
  bitsOf (vs.length+rs.length) fun j =>
    if j < vs.length then (vs[j]?.map y).getD false
    else (rs[j-vs.length]?.map fun r => !Guard.val y r.a && !Guard.val y r.b).getD false

private theorem lift_name (rs : List Guard.SourceRow) (y : Assignment) (v : Nat) (hv : v ∈ names rs) :
    decode (names rs) (lift rs y) v = y v := by
  have lt := List.idxOf_lt_length_of_mem hv
  simp [decode, lift, dot_basis, lt, show (names rs).idxOf v < (names rs).length + rs.length by omega,
    List.getElem_idxOf]

private theorem clause_truth (r : Guard.SourceRow) (x : Assignment) :
    evalClause x (Guard.clause r) = (Guard.val x r.a || Guard.val x r.b || Guard.val x r.c) := by
  simp [evalClause, Guard.clause, Guard.val, Bool.or_assoc]

def sourceRows (f : Formula) : List Guard.SourceRow := f.flatMap Guard.sourceRows

private theorem source_rows (f : Formula) (legal : Direction.Width3 f) (y : Assignment) :
    ((sourceRows f).map Guard.clause).all (evalClause y) = f.all (evalClause y) := by
  have taut : evalClause y (Guard.clause ⟨(0,true),(0,false),(0,true)⟩)=true := by
    cases eq : y 0 <;> simp [Guard.clause,evalClause,eq]
  simpa only [Guard.rowsOf,sourceRows,List.map_cons,List.all_cons,taut,Bool.true_and] using Guard.rows_readback f legal y

theorem source_readback (f : Formula) (legal : Direction.Width3 f) :
    let rs := sourceRows f
    (∃ x : Bits ((names rs).length + rs.length), (forms rs).all (liveForm x) = true) ↔
    ∃ y, ModelCode.Model f y := by
  let rs := sourceRows f
  let vs := names rs
  change (∃ x : Bits (vs.length+rs.length), (forms rs).all (liveForm x) = true) ↔ _
  constructor
  · rintro ⟨x,h⟩
    let y := decode vs x
    refine ⟨y, ?_⟩
    change f.all (evalClause y) = true
    rw [← source_rows f legal y]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have member : r ∈ rs.zipIdx.map Prod.fst := by simpa [rs] using hr
    obtain ⟨⟨v,i⟩,hi,eq⟩ := List.mem_map.mp member
    change v = r at eq
    subst v
    have pair : (rowForms vs i r).all (liveForm x) = true :=
      List.all_eq_true.mpr fun a ha => List.all_eq_true.mp h a (List.mem_flatMap.mpr ⟨(r,i),hi,ha⟩)
    rw [row_eval] at pair
    exact (clause_truth r y).trans ((row_projection ..).mp ⟨_,pair⟩)
  · rintro ⟨y,hy⟩
    refine ⟨lift rs y, List.all_eq_true.mpr ?_⟩
    intro p hp
    obtain ⟨⟨r,i⟩,hi,part⟩ := List.mem_flatMap.mp hp
    obtain ⟨lt,eq⟩ := List.mem_zipIdx' hi
    have idx : rs[i]?=some r := by rw [List.getElem?_eq_getElem lt,← eq]
    have hr := List.mem_of_getElem? idx
    have orig := List.all_eq_true.mp ((source_rows f legal y).trans hy)
      (Guard.clause r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    rw [clause_truth] at orig
    have bit (l : Literal) (hl : l ∈ Guard.clause r) :
        Guard.val (decode vs (lift rs y)) l = Guard.val y l := by
      simp only [Guard.val, vs, lift_name rs y l.1 (listed rs r hr l hl)]
    have aux : dot (vs.length+rs.length) (lift rs y) (2^(vs.length+i)) =
        (!Guard.val y r.a && !Guard.val y r.b) := by
      simp [lift, vs, dot_basis, lt, show ¬ (names rs).length + i < (names rs).length by omega, ← eq]
    have pair : (rowForms vs i r).all (liveForm (lift rs y)) = true := by
      rw [row_eval,aux,bit r.a (by simp [Guard.clause]),bit r.b (by simp [Guard.clause]),
        bit r.c (by simp [Guard.clause])]
      exact row_lift _ _ _ orig
    exact List.all_eq_true.mp pair p part

def image {n : Nat} (x : Bits n) : (ps : List PairForm) → Bits (2*ps.length)
  | [] => ()
  | p::ps => (readForm x p.1, readForm x p.2, image x ps)

def live : (q : Nat) → Bits (2*q) → Bool
  | 0, _ => true
  | q+1, (u,v,x) => (u || v) && live q x

theorem image_live {n : Nat} (x : Bits n) (ps : List PairForm) :
    live ps.length (image x ps) = ps.all (liveForm x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => change (_ && live ps.length (image x ps)) = (_ && _); rw [ih]; rfl

private def tag (j : Nat) (r : Row) : Tagged := ([], ⟨r.1,2^j,r.2⟩)

private def tags : List PairForm → List Tagged
  | [] => []
  | p::ps => tag (2*ps.length+1) p.1 :: tag (2*ps.length) p.2 :: tags ps

private theorem tag_pos (ps : List PairForm) (r : Tagged) (hr : r ∈ tags ps) :
    ∃ j < 2*ps.length, r.2.low.1 = 2^j := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨_,by simp <;> omega,rfl⟩
    rcases List.mem_cons.mp h with rfl | t
    · exact ⟨_,by simp <;> omega,rfl⟩
    obtain ⟨j,lt,eq⟩ := ih t
    exact ⟨j,by simp; omega,eq⟩

private theorem high_bit (n j : Nat) (x : Bits n) (h : n ≤ j) : dot n x (2^j) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    simp [dot, show j ≠ n by omega, ih x (by omega)]

private theorem tag_read {n : Nat} (x : Bits n) (ps : List PairForm) (y : Bits (2*ps.length)) :
    (∀ r ∈ tags ps, value x y r.2 = false) ↔ y = image x ps := by
  induction ps with
  | nil => cases y; exact ⟨fun _ => rfl, fun _ r h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨a,b,y⟩ := y
    let k := 2*ps.length
    have previous (r : Tagged) (hr : r ∈ tags ps) :
        value (n:=k+2) x (a,b,y) r.2 = value x y r.2 := by
      obtain ⟨j,hj,mj⟩ := tag_pos ps r hr
      change j < k at hj
      simp [value, dot, mj, show j ≠ k by omega, show j ≠ k+1 by omega] <;> rfl
    have tail : (∀ r ∈ tags ps, value (n:=k+2) x (a,b,y) r.2 = false) ↔ y = image x ps := by
      rw [← ih y]
      exact forall_congr' fun r => forall_congr' fun hr => by rw [previous r hr]
    have head₁ : value (n:=k+2) x (a,b,y) (tag (k+1) p.1).2 = false ↔ a=readForm x p.1 := by
      simp [value,tag,readForm,dot,high_bit k (k+1) y (by omega), Bool.xor_comm]
    have head₂ : value (n:=k+2) x (a,b,y) (tag k p.2).2 = false ↔ b=readForm x p.2 := by
      simp [value,tag,readForm,dot,high_bit k k y (by omega), Bool.xor_comm]
    change (∀ r ∈ tag (k+1) p.1 :: tag k p.2 :: tags ps, _) ↔ (a,b,y) = _
    simp only [List.forall_mem_cons,head₁,head₂,tail,image]
    exact ⟨fun ⟨ha,hb,hy⟩ => by rw [ha,hb,hy]; rfl, fun h => by cases h; exact ⟨rfl,rfl,rfl⟩⟩

private def lockTag (r : Row) : Tagged := ([],⟨r.1,0,r.2⟩)

/-- Project both the pair readings and any established equations on the free bits. -/
def checksWith (n : Nat) (locks : List Row) (ps : List PairForm) : List Row :=
  ((splitRows n (tags ps ++ locks.map lockTag)).linear).filter (fun r => r.1 != 0 || r.2)

theorem checks_with_readback (n : Nat) (locks : List Row) (ps : List PairForm) (y : Bits (2*ps.length)) :
    Models (2*ps.length) y (checksWith n locks ps) ↔ ∃ x : Bits n, image x ps=y ∧ Models n x locks := by
  have keep : Models (2*ps.length) y (checksWith n locks ps) ↔
      Models (2*ps.length) y (splitRows n (tags ps ++ locks.map lockTag)).linear := by
    constructor
    · intro h r hr
      by_cases good : (r.1 != 0 || r.2) = true
      · exact h r (List.mem_filter.mpr ⟨hr,good⟩)
      · obtain ⟨u,b⟩ := r
        simp at good
        simp [Holds,good, Polynomial.dot_zero]
    · intro h r hr; exact h r (List.mem_filter.mp hr).1
  rw [keep,← relaxation_projection]
  apply exists_congr
  intro x
  simp only [List.forall_mem_append,List.forall_mem_map]
  apply and_congr ((tag_read x ps y).trans eq_comm)
  unfold Models Holds
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  simp [lockTag,value,Polynomial.dot_zero]

abbrev checks (n : Nat) (ps : List PairForm) := checksWith n [] ps

theorem checks_readback (n : Nat) (ps : List PairForm) (y : Bits (2*ps.length)) :
    Models (2*ps.length) y (checks n ps) ↔ ∃ x : Bits n, image x ps=y := by
  simpa [Models] using checks_with_readback n [] ps y

end GAlgebra.SatReadback.Syndrome
