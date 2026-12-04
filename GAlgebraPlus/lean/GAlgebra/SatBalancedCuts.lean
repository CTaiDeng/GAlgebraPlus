import GAlgebra.SatSeparatorBlocks

namespace GAlgebra.SatReadback.BalancedCuts

open Eikonal

abbrev Edge := Nat × Nat
abbrev Signed := Literal × Literal

structure Face where
  a : Literal
  b : Literal
  c : Literal
  deriving Repr, Inhabited

def Face.positive (f : Face) : Clause := [f.a,f.b,f.c]
def Face.negative (f : Face) : Clause := f.positive.map fun l => (l.1,!l.2)
def Face.edges (f : Face) : List Signed := [(f.a,f.b),(f.a,f.c),(f.b,f.c)]

def key (a b : Nat) : Edge := if a ≤ b then (a,b) else (b,a)
def edge (s : Signed) := key s.1.1 s.2.1
def crossed (y : Assignment) (e : Edge) := y e.1 != y e.2
def literal (x : Assignment) (l : Literal) := x l.1 == l.2
def signedCross (x : Assignment) (s : Signed) := literal x s.1 != literal x s.2
def defect (g : Assignment) (s : Signed) := (s.1.2 ^^ g s.1.1) != (s.2.2 ^^ g s.2.1)
def rawEdges (ss : List Signed) := ss.map edge
def defects (g : Assignment) (ss : List Signed) := (ss.filter (defect g)).map edge

private theorem cross_key (y : Assignment) (a b : Nat) :
    crossed y (key a b) = (y a != y b) := by
  unfold crossed key
  split <;> simp [bne_comm]

private theorem bit_score (a b s t g h : Bool) :
    ((a == s) != (b == t)).toNat +
       2 * (((s ^^ g) != (t ^^ h)) && ((a ^^ g) != (b ^^ h))).toNat =
    ((a ^^ g) != (b ^^ h)).toNat + ((s ^^ g) != (t ^^ h)).toNat := by
  cases a <;> cases b <;> cases s <;> cases t <;> cases g <;> cases h <;> decide

/-- Signed disagreements plus two lost disagreements on switched pairs equal the ordinary score and the sign count. -/
theorem score_read (ss : List Signed) (x g : Assignment) :
    let y := fun v => x v ^^ g v
    ss.countP (signedCross x) + 2 * (defects g ss).countP (crossed y) =
      (rawEdges ss).countP (crossed y) + (defects g ss).length := by
  dsimp only
  induction ss with
  | nil => simp [defects,rawEdges]
  | cons s tail ih =>
    let y : Assignment := fun v => x v ^^ g v
    have bit : (signedCross x s).toNat + 2 * (defect g s && crossed y (edge s)).toNat =
        (crossed y (edge s)).toNat + (defect g s).toNat := by
      simpa only [y,signedCross,literal,defect,edge,cross_key] using
        bit_score (x s.1.1) (x s.2.1) s.1.2 s.2.2 (g s.1.1) (g s.2.1)
    change List.countP _ (s::tail) + 2 * List.countP (crossed y) (defects g (s::tail)) =
        List.countP (crossed y) (rawEdges (s::tail)) + (defects g (s::tail)).length
    change List.countP _ tail + 2 * List.countP (crossed y) (defects g tail) =
        List.countP (crossed y) (rawEdges tail) + (defects g tail).length at ih
    cases h : defect g s <;> cases c : crossed y (edge s) <;>
      cases d : signedCross x s <;>
      simp [h,c,d] at bit <;>
      simp [defects,rawEdges,h,c,d] at ih ⊢ <;> omega

def pairs : List Nat → List Edge
  | [] => []
  | a::rest => (rest.map (key a)) ++ pairs rest

private theorem complement_count (vs : List Nat) (y : Assignment) :
    vs.countP y + vs.countP (fun v => !(y v)) = vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih => cases h : y a <;> simp [h] <;> omega

theorem cardinality_read (vs : List Nat) (y : Assignment) :
    (pairs vs).countP (crossed y) = vs.countP y * vs.countP (fun v => !(y v)) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [pairs,List.countP_append,List.countP_map,ih,List.countP_cons]
    cases h : y a <;> simp [Function.comp_def,cross_key,h,Nat.add_mul,Nat.mul_add,Nat.add_comm]

private theorem row_score (r : Face) (x : Assignment)
    (pos : evalClause x r.positive = true) (neg : evalClause x r.negative = true) :
    r.edges.countP (signedCross x) = 2 := by
  rcases r with ⟨⟨a,s⟩,⟨b,t⟩,⟨c,u⟩⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    cases s <;> cases t <;> cases u <;>
    simp_all [evalClause,Face.positive,Face.negative,Face.edges,signedCross,literal]

theorem source_score (f : Formula) (rs : List Face)
    (checked : ∀ r ∈ rs, r.positive ∈ f ∧ r.negative ∈ f)
    (x : Assignment) (model : ModelCode.Model f x) :
    (rs.flatMap Face.edges).countP (signedCross x) = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨p,q⟩ := checked r List.mem_cons_self
    have h := row_score r x (List.all_eq_true.mp model _ p) (List.all_eq_true.mp model _ q)
    rw [List.flatMap_cons,List.countP_append,h,ih (fun a ha => checked a (List.mem_cons_of_mem _ ha))]
    simp; omega

def walk (bad : List Edge) (excluded : Edge) (goal : Nat) : Nat → List Nat → Bool
  | a, [] => a == goal
  | a, b::tail => bad.contains (key a b) && key a b != excluded && walk bad excluded goal b tail

private theorem walk_read (bad : List Edge) (excluded : Edge) (y : Assignment)
    (clean : ∀ e ∈ bad, e ≠ excluded → crossed y e = false)
    (a b : Nat) (path : List Nat) (ok : walk bad excluded b a path = true) : y a = y b := by
  induction path generalizing a with
  | nil => have eql : a=b := beq_iff_eq.mp ok; rw [eql]
  | cons c tail ih =>
    simp only [walk,Bool.and_eq_true] at ok
    have hc := clean _ (List.contains_iff_mem.mp ok.1.1) (by simpa using ok.1.2)
    rw [cross_key] at hc
    have ac : y a=y c := by simpa using hc
    exact ac.trans (ih c ok.2)

private theorem unique_hit (es : List Edge) (y : Assignment) (bound : es.countP (crossed y) ≤ 1)
    {e d : Edge} (he : e ∈ es) (hit : crossed y e = true) (hd : d ∈ es) (other : d ≠ e) :
    crossed y d = false := by
  cases h : crossed y d with
  | false => rfl
  | true =>
    have a := List.mem_filter.mpr (And.intro he hit)
    have b := List.mem_filter.mpr (And.intro hd h)
    rw [List.countP_eq_length_filter] at bound
    generalize es.filter (crossed y) = ys at a b bound
    cases ys with
    | nil => simp at a
    | cons v rest =>
      cases rest with
      | nil => simp at a b; exact False.elim (other (b.trans a.symm))
      | cons w ws => simp at bound

structure Link where
  parent : Nat
  child : Nat
  path : List Nat
  deriving Repr, Inhabited

def grow (bad : List Edge) (zero : Bool) : List Nat → List Link → Option (List Nat)
  | seen, [] => some seen
  | seen, l::rest => do
    let e := key l.parent l.child
    if seen.contains l.parent && bad.contains e && (zero || walk bad e l.child l.parent l.path)
      then grow bad zero (l.child::seen) rest else none

theorem connected_read (bad : List Edge) (zero : Bool) (y : Assignment)
    (bounded : bad.countP (crossed y) ≤ (if zero then 0 else 1))
    (base : Bool) (seen final : List Nat) (links : List Link)
    (initial : ∀ v ∈ seen, y v=base) (ok : grow bad zero seen links=some final) :
    ∀ v ∈ final, y v=base := by
  induction links generalizing seen with
  | nil => cases ok; exact initial
  | cons l rest ih =>
    simp only [grow] at ok
    split at ok
    next pass =>
      obtain ⟨⟨old,active⟩,route⟩ := Bool.and_eq_true_iff.mp pass |>.imp_left Bool.and_eq_true_iff.mp
      have he := List.contains_iff_mem.mp active
      have eqbit : y l.parent = y l.child := by
        cases h : crossed y (key l.parent l.child) with
        | false => simpa [cross_key] using h
        | true =>
          cases zero with
          | true =>
            have positive := List.countP_pos_iff.mpr ⟨_,he,h⟩
            change bad.countP (crossed y) ≤ 0 at bounded
            omega
          | false =>
            exact walk_read _ _ y (fun d hd different => unique_hit bad y (by simpa using bounded) he h hd different)
              _ _ _ (by simpa using route)
      apply ih _ (fun v hv => ?_) ok
      rcases List.mem_cons.mp hv with rfl | prior
      · exact eqbit.symm.trans (initial l.parent (List.contains_iff_mem.mp old))
      · exact initial v prior
    next => simp at ok

def order (a b : Edge) : Bool := decide (a.1 < b.1 ∨ a.1=b.1 ∧ a.2 ≤ b.2)
def outside (seen : List Nat) (e : Edge) := !(seen.contains e.1 && seen.contains e.2)

private theorem outside_bound (es : List Edge) (seen : List Nat) (y : Assignment) (b : Bool)
    (fixed : ∀ v ∈ seen, y v=b) :
    es.countP (crossed y) ≤ es.countP (outside seen) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    have localBound : crossed y e = true → outside seen e = true := by
      intro h
      unfold outside
      cases a : seen.contains e.1 with
      | false => rfl
      | true =>
        cases c : seen.contains e.2 with
        | false => rfl
        | true =>
          have l := fixed _ (List.contains_iff_mem.mp a)
          have r := fixed _ (List.contains_iff_mem.mp c)
          simp [crossed,l,r] at h
    cases a : crossed y e <;> cases b' : outside seen e <;>
      simp [a,b'] at * <;> omega

structure Certificate where
  names : List Nat
  switches : List Nat
  faces : List Face
  root : Nat
  links : List Link
  deriving Repr, Inhabited

def verify (f : Formula) (c : Certificate) : Bool := Id.run do
  if !(c.faces.all fun r => f.contains r.positive && f.contains r.negative) then return false
  let ss := c.faces.flatMap Face.edges
  let es := pairs c.names
  if (rawEdges ss).mergeSort order != es.mergeSort order then return false
  let n := c.names.length
  let top := n*n/4
  if !((List.range (n+1)).all fun k => decide (k*(n-k) ≤ top)) then return false
  let bad := defects c.switches.contains ss
  let wanted := 2*c.faces.length
  if top+bad.length < wanted then return true
  if top+bad.length ≥ wanted+4 then return false
  let some group := grow bad (decide (top+bad.length < wanted+2)) [c.root] c.links | return false
  return decide (es.countP (outside group) + bad.length < wanted)

theorem verify_read (f : Formula) (c : Certificate) (done : verify f c = true) : ¬CutEnergy.HasModel f := by
  rintro ⟨x,hx⟩
  simp only [verify,Id.run] at done
  split at done
  next => simp at done
  next source =>
    split at done
    next => simp at done
    next permuted =>
      split at done
      next => simp at done
      next capacities =>
        let ss := c.faces.flatMap Face.edges
        let y : Assignment := fun v => x v ^^ c.switches.contains v
        let bad := defects c.switches.contains ss
        let es := pairs c.names
        let n := c.names.length
        have rows : ∀ r ∈ c.faces, r.positive ∈ f ∧ r.negative ∈ f := by
          simpa using source
        have sorted : (rawEdges ss).mergeSort order = es.mergeSort order := by simpa [ss,es] using permuted
        have perm : (rawEdges ss).Perm es :=
          (List.mergeSort_perm _ order).symm.trans (sorted ▸ List.mergeSort_perm _ order)
        have balance := score_read ss x c.switches.contains
        change ss.countP (signedCross x) + 2*bad.countP (crossed y) =
          (rawEdges ss).countP (crossed y) + bad.length at balance
        rw [source_score f _ rows x hx,perm.countP_eq (crossed y)] at balance
        have sizes := complement_count c.names y
        have score := cardinality_read c.names y
        have cap : es.countP (crossed y) ≤ n*n/4 := by
          have allK : ((List.range (n+1)).all fun k => decide (k*(n-k) ≤ n*n/4))=true := by simpa [n] using capacities
          have member : c.names.countP y ∈ List.range (n+1) :=
            List.mem_range.mpr (Nat.lt_succ_of_le List.countP_le_length)
          have h := of_decide_eq_true (List.all_eq_true.mp allK _ member)
          have count : n - c.names.countP y = c.names.countP (fun v => !y v) := by dsimp [n]; omega
          rw [count] at h
          exact score ▸ h
        split at done
        next gap => change n*n/4+bad.length < 2*c.faces.length at gap; omega
        next =>
          split at done
          next => simp at done
          next room =>
            change ¬ n*n/4+bad.length ≥ 2*c.faces.length+4 at room
            split at done
            next group run =>
              change decide (es.countP (outside group) + bad.length < 2*c.faces.length)=true at done
              have bounded : bad.countP (crossed y) ≤
                  (if decide (n*n/4+bad.length < 2*c.faces.length+2) then 0 else 1) := by
                split <;> rename_i h <;> simp at h <;> omega
              have fixed := connected_read bad _ y bounded (y c.root) [c.root] group c.links
                (fun v hv => by simpa using congrArg y (List.mem_singleton.mp hv)) run
              have h := outside_bound es group y _ fixed
              have h' := of_decide_eq_true done
              omega
            next => simp at done

/-- A split at disjoint components transports both the chosen size and the whole cost. -/
theorem profile_join {X Y : Type} (sizeX costX : X → Nat) (sizeY costY : Y → Nat) (k t : Nat) :
    (∃ x y, sizeX x + sizeY y = k ∧ costX x + costY y ≤ t) ↔
    ∃ a b p q, a+b=k ∧ p+q≤t ∧ (∃ x, sizeX x=a ∧ costX x=p) ∧
      (∃ y, sizeY y=b ∧ costY y=q) := by
  constructor
  · rintro ⟨x,y,h,ht⟩
    exact ⟨_,_,_,_,h,ht,⟨x,rfl,rfl⟩,⟨y,rfl,rfl⟩⟩
  · rintro ⟨_,_,_,_,h,ht,⟨x,rfl,rfl⟩,⟨y,rfl,rfl⟩⟩
    exact ⟨x,y,h,ht⟩

def check? (f : Formula) (ones : Option (List Nat)) (steps : List PortMoments.Step)
    (geometry : Option Certificate) : Option Bool := do
  if let some w := ones then
    if f.all (evalClause w.contains) then return true else none
  else
    let g ← AffinePorts.learn f steps
    let c ← geometry
    if verify g c then return false else none

theorem check_read (f : Formula) (ones : Option (List Nat)) (steps : List PortMoments.Step)
    (geometry : Option Certificate) (answer : Bool) (ok : check? f ones steps geometry=some answer) :
    (answer=true ↔ CutEnergy.HasModel f) := by
  cases ones with
  | some w =>
    simp only [check?] at ok
    split at ok
    next word => cases ok; exact ⟨fun _ => ⟨w.contains,word⟩,fun _ => rfl⟩
    next => simp at ok
  | none =>
    cases h : AffinePorts.learn f steps with
    | none => simp [check?,h] at ok
    | some g =>
      cases geometry with
      | none => simp [check?,h] at ok
      | some c =>
        cases v : verify g c with
        | false => simp [check?,h,v] at ok
        | true =>
          have a : answer=false := by simpa [check?,h,v] using ok.symm
          cases a
          exact ⟨by simp, fun ⟨x,hx⟩ => False.elim (verify_read g c v ⟨x,AffinePorts.learn_read _ _ _ h x hx⟩)⟩

end GAlgebra.SatReadback.BalancedCuts
