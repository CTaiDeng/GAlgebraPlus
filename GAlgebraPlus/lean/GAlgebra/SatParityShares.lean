import GAlgebra.SatTranslationQuotient

namespace GAlgebra.SatReadback.ParityShares

open Eikonal CutEnergy

def names (v : Nat) := [6*v,6*v+2,6*v+4]
def decode (x : Assignment) (v : Nat) := x (6*v) ^^ x (6*v+2) ^^ x (6*v+4)
def scope (c : Clause) := (c.flatMap fun l => names l.1).eraseDups

def expand (c : Clause) : Formula := Boundary.table (scope c) (fun w =>
  evalClause (decode (fun v => w.contains (v,true))) c)

private theorem read_word (vs : List Nat) (x : Assignment) (v : Nat) (hv : v∈vs) :
    (Boundary.word x vs).contains (v,true)=x v := by
  apply Bool.eq_iff_iff.mpr
  simp only [Boundary.word,List.contains_iff_mem,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨i,_,e,b⟩ => e ▸ b,fun h => ⟨v,hv,rfl,h⟩⟩

theorem expand_readback (c : Clause) (x : Assignment) :
    ModelCode.Model (expand c) x ↔ evalClause (decode x) c=true := by
  rw [expand,Boundary.table_readback]
  have same (l : Literal) (h : l∈c) :
      decode (fun v => (Boundary.word x (scope c)).contains (v,true)) l.1=decode x l.1 := by
    have member (v : Nat) (hv : v∈names l.1) : v∈scope c :=
      List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨l,h,hv⟩)
    simp only [decode,read_word _ x _ (member _ (by simp [names] : 6*l.1 ∈ names l.1)),
      read_word _ x _ (member _ (by simp [names] : 6*l.1+2 ∈ names l.1)),
      read_word _ x _ (member _ (by simp [names] : 6*l.1+4 ∈ names l.1))]
  simp only [evalClause,List.any_eq_true]
  exact ⟨fun ⟨l,h,b⟩ => ⟨l,h,by rwa [same l h] at b⟩,
    fun ⟨l,h,b⟩ => ⟨l,h,by rwa [same l h]⟩⟩

def wide (f : Formula) := f.flatMap expand

theorem wide_model (f : Formula) (x : Assignment) :
    ModelCode.Model (wide f) x ↔ ModelCode.Model f (decode x) := by
  change (f.flatMap expand).all _=true ↔ f.all _=true
  rw [List.all_flatMap]
  simp only [List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun _ => by
    simpa only [ModelCode.Model,List.all_eq_true] using expand_readback c x

def lift (x : Assignment) : Assignment := fun n => if n%6=0 then x (n/6) else false

theorem decode_lift (x : Assignment) (v : Nat) : decode (lift x) v=x v := by
  simp [decode,lift,show (6*v)%6=0 by omega,show (6*v)/6=v by omega]

theorem prescribe_pair (p a b : Bool) :
    (a ^^ b ^^ (p ^^ a ^^ b))=p ∧ (a ^^ (p ^^ a ^^ b) ^^ b)=p ∧
      ((p ^^ a ^^ b) ^^ a ^^ b)=p := by decide +revert

theorem wide_readback (f : Formula) : HasModel (wide f) ↔ HasModel f := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,(wide_model f x).mp h⟩
  · rintro ⟨x,h⟩
    exact ⟨lift x,(wide_model ..).mpr (by simpa only [show decode (lift x)=x from funext (decode_lift x)] using h)⟩

/-- A checkpoint sequence crosses a downward transition only in a true slot. -/
def Bridges : Bool → Bool → List Bool → Prop
  | s,t,[] => s=t
  | s,t,h::rest => ∃ u : Bool, Guard.step s h u=true ∧ Bridges u t rest

theorem segment_readback (s t h : Bool) (rest : List Bool) :
    Bridges s t (h::rest) ↔ (!s || t || (h::rest).any id)=true := by
  induction rest generalizing s t h with
  | nil =>
    cases s <;> cases t <;> cases h <;> simp [Bridges,Guard.step]
  | cons k ks ih =>
    change (∃ u : Bool, _ ∧ Bridges u t (k::ks)) ↔ _
    simp only [ih,Bool.exists_bool,List.any_cons,id_eq]
    cases s <;> cases t <;> cases h <;> cases k <;> cases ks.any id <;> decide

theorem join_segments (s t : Bool) (a b : List Bool) :
    Bridges s t (a++b) ↔ ∃ mid, Bridges s mid a ∧ Bridges mid t b := by
  induction a generalizing s with
  | nil => simp [Bridges]
  | cons h tail ih =>
    change (∃ u : Bool, _ ∧ Bridges u t (tail++b)) ↔ ∃ mid, (∃ u : Bool, _ ∧ _) ∧ _
    constructor
    · rintro ⟨u,gate,path⟩
      obtain ⟨mid,left,right⟩ := (ih u).mp path
      exact ⟨mid,⟨u,gate,left⟩,right⟩
    · rintro ⟨mid,⟨u,gate,left⟩,right⟩
      exact ⟨u,gate,(ih u).mpr ⟨mid,left,right⟩⟩

private def middle : Clause → List Clause
  | a::b::c::rest => [a] :: middle (b::c::rest)
  | tail => [tail]

def slots : Clause → List Clause
  | a::b::c::d::rest => [a,b] :: middle (c::d::rest)
  | row => [row]

def wire (i j : Nat) := 2*(6*i+j)+1

def gate (i m j : Nat) (ls : Clause) : Clause :=
  (if j=0 then [] else [(wire i (j-1),false)]) ++ ls ++
  (if j+1 < m then [(wire i j,true)] else [])

def chain (i : Nat) (c : Clause) : Formula :=
  let cells := slots c
  cells.zipIdx.map fun (ls,j) => gate i cells.length j ls

theorem gate_readback (x : Assignment) (i m j : Nat) (ls : Clause) :
    evalClause x (gate i m j ls) = Guard.step (if j=0 then true else x (wire i (j-1)))
      (evalClause x ls) (if j+1<m then x (wire i j) else false) := by
  cases j with
  | zero => by_cases later : 1<m <;> simp [gate,Guard.step,evalClause,later]
  | succ j => by_cases later : j+1+1<m <;> simp [gate,Guard.step,evalClause,later,Bool.or_assoc]

theorem chain_model (x : Assignment) (i : Nat) (c : Clause) :
    ModelCode.Model (chain i c) x ↔ ∀ p∈(slots c).zipIdx,
      Guard.step (if p.2=0 then true else x (wire i (p.2-1))) (evalClause x p.1)
        (if p.2+1<(slots c).length then x (wire i p.2) else false)=true := by
  simp [ModelCode.Model,chain,List.all_eq_true,gate_readback]

/-- On legal 3-SAT, a long row has at most nine names and six private wires. -/
def encoded (f : Formula) := (wide f).zipIdx.flatMap (fun (c,i) => chain i c)

end GAlgebra.SatReadback.ParityShares
