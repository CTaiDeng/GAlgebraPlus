import GAlgebra.SatWindowHull
import GAlgebra.SatCubicLift
import GAlgebra.SatEikonalCut

namespace GAlgebra.SatReadback.WindowObstruction

open Eikonal WindowHull
abbrev Model := ModelCode.Model

/-- One selected literal for each clause, with consistent signs at repeated
names. A system of distinct representatives has this property. -/
def Selected (f : Formula) (p : List Literal) : Prop :=
  (∀ c ∈ f, ∃ l ∈ c, l ∈ p) ∧
  ∀ l ∈ p, ∀ t ∈ p, l.1=t.1 → l.2=t.2

def setBit (a : Assignment) (v : Nat) (b : Bool) : Assignment := fun j => if j=v then b else a j

theorem free_coordinate (f : Formula) (p : List Literal) (v : Nat)
    (valid : Selected f p) (unused : ∀ l ∈ p, l.1 ≠ v) :
    ∃ a : Assignment, ∀ b, Model f (setBit a v b) := by
  let a := fun j => p.contains (j,true)
  refine ⟨a,fun b => List.all_eq_true.mpr (fun c hc => ?_)⟩
  obtain ⟨l,hl,inP⟩ := valid.1 c hc
  apply List.any_eq_true.mpr
  refine ⟨l,hl,beq_iff_eq.mpr ?_⟩
  simp only [setBit,unused l inP,ite_false]
  obtain ⟨j,s⟩ := l
  change p.contains (j,true) = s
  cases s with
  | true => exact List.contains_iff_mem.mpr inP
  | false =>
    cases hit : p.contains (j,true) with
    | false => rfl
    | true => exact absurd (valid.2 _ inP _ (List.contains_iff_mem.mp hit) rfl) Bool.false_ne_true

private theorem away (a : Assignment) (v : Nat) (s : List Nat) (absent : v ∉ s) :
    xorOn (setBit a v true) s = xorOn (setBit a v false) s := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    have ne : i≠v := by intro h; subst i; exact absent List.mem_cons_self
    simp [xorOn,setBit,ne,ih (fun m => absent (List.mem_cons_of_mem _ m))]

theorem toggle_parity (a : Assignment) (v : Nat) (s : List Nat) (distinct : s.Nodup) (used : v ∈ s) :
    xorOn (setBit a v true) s = !xorOn (setBit a v false) s := by
  induction s with
  | nil => contradiction
  | cons i t ih =>
    obtain ⟨fresh,dt⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp used with rfl | member
    · simp only [xorOn,setBit,ite_true,Bool.true_xor,Bool.false_xor]
      exact congrArg Bool.not (away a v t fresh)
    · have ne : i≠v := fun eq => fresh (eq ▸ member)
      simp [xorOn,setBit,ne,ih dt member]

/-- If every original bit can be toggled in a pair of models, a parity
equation valid on every model has zero support and zero right-hand side. -/
theorem no_affine_equation (f : Formula)
    (free : ∀ v, ∃ a : Assignment, ∀ b, Model f (setBit a v b))
    (s : List Nat) (distinct : s.Nodup) (b : Bool)
    (law : ∀ y, Model f y → xorOn y s = b) : s=[] ∧ b=false := by
  cases s with
  | nil =>
    obtain ⟨a,h⟩ := free 0
    exact ⟨rfl,(law _ (h false)).symm⟩
  | cons v t =>
    obtain ⟨a,h⟩ := free v
    have diff := toggle_parity a v (v::t) distinct List.mem_cons_self
    rw [law _ (h true),law _ (h false)] at diff
    cases b <;> contradiction

/-- A finite, consistently satisfiable formula which forces its port to zero. -/
structure Pin where
  width : Nat
  formula : Formula
  bounded : ∀ c ∈ formula, ∀ l ∈ c, l.1 < width
  witness : Assignment
  accepted : Model formula witness
  locked : ∀ y, Model formula y → y 0=false

def origin (v : Nat) := 4*v
def first (i : Nat) := 4*i+1
def second (i : Nat) := 4*i+2
def site (g : Pin) (k v : Nat) := 4*(g.width*k+v)+3
private def source (l : Literal) : Literal := (origin l.1,l.2)

def block (g : Pin) (k : Nat) : Formula :=
  g.formula.map fun c => c.map fun (v,b) => (site g k v,b)

private theorem block_read (g : Pin) (k : Nat) (y : Assignment) :
    Model (block g k) y ↔ Model g.formula (fun v => y (site g k v)) := by
  simp [block,Model,ModelCode.Model,evalClause,Function.comp_def]

def chain (g : Pin) (r : Guard.SourceRow) (i : Nat) : Formula :=
  [[source r.a,(first i,true),(site g (2*i) 0,true)],
   [(first i,false),source r.b,(second i,true)],
   [(second i,false),source r.c,(site g (2*i+1) 0,true)]]

def piece (g : Pin) (r : Guard.SourceRow) (i : Nat) : Formula :=
  block g (2*i) ++ block g (2*i+1) ++ chain g r i

def image (g : Pin) (f : Formula) : Formula :=
  (Guard.rowsOf f).zipIdx.flatMap fun (r,i) => piece g r i

private theorem chain_read (g : Pin) (r : Guard.SourceRow) (i : Nat) (y : Assignment)
    (l : y (site g (2*i) 0)=false) (h : y (site g (2*i+1) 0)=false) :
    Model (chain g r i) y ↔
      ((Guard.val (fun v => y (origin v)) r.a || y (first i)) &&
       (!y (first i) || Guard.val (fun v => y (origin v)) r.b || y (second i)) &&
       (!y (second i) || Guard.val (fun v => y (origin v)) r.c)) = true := by
  simp [Model,ModelCode.Model,chain,evalClause,source,Guard.val,l,h,Bool.and_assoc,Bool.or_assoc]

theorem piece_projects (g : Pin) (r : Guard.SourceRow) (i : Nat) (y : Assignment)
    (ok : Model (piece g r i) y) : evalClause (fun v => y (origin v)) (Guard.clause r)=true := by
  simp only [piece,Model,ModelCode.Model,List.all_append,Bool.and_eq_true] at ok
  have l := g.locked _ ((block_read ..).mp ok.1.1)
  have h := g.locked _ ((block_read ..).mp ok.1.2)
  have valid := CubicLift.wire_rule _ _ _ _ _ ((chain_read g r i y l h).mp ok.2)
  simpa [Guard.clause,Guard.val,evalClause,Bool.or_assoc] using valid

def extend (g : Pin) (rs : List Guard.SourceRow) (x : Assignment) (v : Nat) : Bool :=
  let i := v/4
  match v%4 with
  | 0 => x i
  | 1 => rs[i]?.any fun r => !Guard.val x r.a
  | 2 => rs[i]?.any fun r => !Guard.val x r.a && !Guard.val x r.b
  | _ => g.witness (i%g.width)

private theorem original_bit (g : Pin) (rs : List Guard.SourceRow) (x : Assignment) (v : Nat) :
    extend g rs x (origin v) = x v := by simp [extend,origin]

private theorem port_bit (g : Pin) (rs : List Guard.SourceRow) (x : Assignment) (k v : Nat) (hv : v<g.width) :
    extend g rs x (site g k v) = g.witness v := by
  have div (u : Nat) : (4*u+3)/4=u := by omega
  simp [extend,site,div,Nat.add_mod,Nat.mod_eq_of_lt hv]

private theorem fits_block (g : Pin) (rs : List Guard.SourceRow) (x : Assignment) (k : Nat) :
    Model (block g k) (extend g rs x) := by
  apply (block_read ..).mpr
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp g.accepted c hc)
  exact List.any_eq_true.mpr ⟨l,hl,by simpa only [port_bit g rs x k l.1 (g.bounded c hc l hl)] using hit⟩

private theorem piece_extends (g : Pin) (rs : List Guard.SourceRow) (x : Assignment)
    (r : Guard.SourceRow) (i : Nat) (idx : rs[i]?=some r) (hit : evalClause x (Guard.clause r)=true) :
    Model (piece g r i) (extend g rs x) := by
  let y := extend g rs x
  have l := fits_block g rs x (2*i)
  have h := fits_block g rs x (2*i+1)
  simp only [piece,Model,ModelCode.Model,List.all_append,Bool.and_eq_true]
  refine ⟨⟨l,h⟩,(chain_read _ _ _ _ (g.locked _ ((block_read ..).mp l)) (g.locked _ ((block_read ..).mp h))).mpr ?_⟩
  have u : y (first i) = !Guard.val x r.a := by simp [y,extend,first,show (4*i+1)/4=i by omega,idx]
  have w : y (second i) = (!Guard.val x r.a && !Guard.val x r.b) := by simp [y,extend,second,show (4*i+2)/4=i by omega,idx]
  change ((Guard.val (fun v => y (origin v)) r.a || y (first i)) &&
    (!y (first i) || Guard.val (fun v => y (origin v)) r.b || y (second i)) &&
    (!y (second i) || Guard.val (fun v => y (origin v)) r.c)) = true
  rw [show (fun v => y (origin v)) = x from funext (original_bit g rs x),u,w]
  apply CubicLift.wire_extend
  simpa [Guard.clause,Guard.val,evalClause,Bool.or_assoc] using hit

theorem source_readback (g : Pin) (f : Formula) (legal : Direction.Width3 f) :
    (∃ y, Model (image g f) y) ↔ ∃ x, Model f x := by
  let rs := Guard.rowsOf f
  constructor
  · rintro ⟨y,hy⟩
    let x := fun v => y (origin v)
    refine ⟨x,?_⟩
    change f.all (evalClause x) = true
    rw [← Guard.rows_readback f legal]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have seen : r ∈ rs.zipIdx.map Prod.fst := by simpa [rs] using hr
    obtain ⟨⟨v,i⟩,hi,eq⟩ := List.mem_map.mp seen
    change v=r at eq
    subst v
    have part : Model (piece g r i) y := List.all_eq_true.mpr fun c hc =>
      List.all_eq_true.mp hy c (List.mem_flatMap.mpr ⟨(r,i),hi,hc⟩)
    exact piece_projects g r i y part
  · rintro ⟨x,hx⟩
    refine ⟨extend g rs x,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨⟨r,i⟩,member,child⟩ := List.mem_flatMap.mp hc
    obtain ⟨lt,eq⟩ := List.mem_zipIdx' member
    have idx : rs[i]?=some r := by rw [List.getElem?_eq_getElem lt,← eq]
    have hit := List.all_eq_true.mp ((Guard.rows_readback f legal x).trans hx)
      (Guard.clause r) (List.mem_map.mpr ⟨r,List.mem_of_getElem? idx,rfl⟩)
    exact List.all_eq_true.mp (piece_extends g rs x r i idx hit) c child

/-- A bounded refutation check used to replay the finite example below. -/
private def unit : Formula → Option Literal
  | [] => none
  | [l] :: _ => some l
  | _ :: rest => unit rest

private theorem unit_mem (f : Formula) (l : Literal) (h : unit f = some l) : [l] ∈ f := by
  induction f with
  | nil => contradiction
  | cons c cs ih =>
    cases c with
    | nil => exact List.mem_cons_of_mem _ (ih h)
    | cons a t =>
      cases t with
      | nil =>
        obtain rfl := Option.some.inj h
        exact List.mem_cons_self
      | cons _ _ => exact List.mem_cons_of_mem _ (ih h)

private def assign (f : Formula) (v : Nat) (b : Bool) := Cut.restrict f [v] (fun _ => b)

private def branchVar (f : Formula) : Nat :=
  let best := f.foldl (fun a c => if c.length<a.length then c else a) (f.headD [])
  (best.headD (0,false)).1

def replay : Nat → Formula → Bool
  | 0,f => f.contains []
  | fuel+1,f => f.contains [] ||
      match unit f with
      | some l => replay fuel (assign f l.1 l.2)
      | none =>
        let v := branchVar f
        !f.isEmpty && replay fuel (assign f v false) && replay fuel (assign f v true)

private theorem keep_assignment (f : Formula) (x : Assignment) (model : Model f x)
    (v : Nat) (b : Bool) (eq : b=x v) : Model (assign f v b) x :=
  (Cut.restrict_readback f [v] (fun _ => b) x (by simpa using eq)).trans model

theorem replay_refutes (fuel : Nat) (f : Formula) (rejected : replay fuel f=true) :
    ∀ x, ¬Model f x := by
  induction fuel generalizing f with
  | zero =>
    intro x model
    exact Bool.false_ne_true (List.all_eq_true.mp model [] (List.contains_iff_mem.mp rejected))
  | succ k ih =>
    intro x model
    rcases Bool.or_eq_true_iff.mp rejected with bad | next
    · exact Bool.false_ne_true (List.all_eq_true.mp model [] (List.contains_iff_mem.mp bad))
    · cases u : unit f with
      | some l =>
        have val := List.all_eq_true.mp model [l] (unit_mem _ _ u)
        have eq : x l.1=l.2 := by simpa [evalClause] using val
        have smaller : replay k (assign f l.1 l.2)=true := by simpa [u] using next
        exact ih _ smaller x (keep_assignment f x model _ _ eq.symm)
      | none =>
        let v := branchVar f
        have both : (!f.isEmpty && replay k (assign f v false) && replay k (assign f v true))=true := by
          simpa [u,v] using next
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
        have selected : replay k (assign f v (x v))=true := by
          cases b : x v with
          | false => exact (Bool.and_eq_true_iff.mp left).2
          | true => exact right
        exact ih _ selected x (keep_assignment f x model v _ rfl)

/-- Sorted triples of nonzero five-bit words with xor zero. Every pair of
distinct names lies in exactly one triple. A fixed 32-bit recurrence supplies signs. -/
def steiner : Formula := Id.run do
  let mut state := 1
  let mut cs : Formula := []
  for a in (List.range 31).map (·+1) do
    for b in (List.range 31).map (·+1) do
      let c := a ^^^ b
      if a<b && b<c then
        state := (1664525*state + 1013904223) % (2^32)
        let signs := state / (2^29)
        cs := [(a,signs.testBit 0),(b,signs.testBit 1),(c,signs.testBit 2)]::cs
  return cs.reverse

set_option maxRecDepth 65536 in
theorem prefix_model : Model (steiner.take 138) (fun v => (390085576 : Nat).testBit v) := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem prefix_refuted : ∀ y, ¬Model (steiner.take 139) y :=
  replay_refutes 31 _ (by decide)

set_option maxRecDepth 65536 in
private theorem last_clause : steiner.take 139 =
    steiner.take 138 ++ [[(13,false),(23,true),(26,false)]] := by decide

theorem prefix_locks (y : Assignment) (ok : Model (steiner.take 138) y) : y 23 = false := by
  cases b : y 23 with
  | false => rfl
  | true =>
    exfalso
    apply prefix_refuted y
    rw [last_clause]
    simpa [Model,ModelCode.Model,evalClause,b] using ok

end GAlgebra.SatReadback.WindowObstruction
