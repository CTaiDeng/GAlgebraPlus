import GAlgebra.SatPolynomial

namespace GAlgebra.SatReadback.CubicLift

open Eikonal
abbrev Model := ModelCode.Model

/-- Nine different ternary supports. Names 0, 1 and 2 are false in both models. -/
def frame : Formula :=
  [[(2,true),(4,true),(5,true)],[(3,true),(1,true),(5,false)],[(0,false),(4,false),(5,true)],
   [(3,false),(0,true),(4,false)],[(1,false),(4,true),(5,false)],[(3,true),(2,false),(5,true)],
   [(3,false),(0,false),(5,false)],[(3,false),(2,false),(4,true)],[(3,true),(1,false),(4,false)]]

private def frameOK (a b c d e f : Bool) : Bool :=
  (c || e || f) && (d || b || !f) && (!a || !e || f) && (!d || a || !e) &&
  (!b || e || !f) && (d || !c || f) && (!d || !a || !f) && (!d || !c || e) && (d || !b || !e)

private theorem frame_table (a b c d e f : Bool) :
    frameOK a b c d e f = true ↔
      a=false ∧ b=false ∧ c=false ∧
        ((d=false ∧ e=true ∧ f=false) ∨ (d=true ∧ e=false ∧ f=true)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem frame_models (y : Assignment) : Model frame y ↔
    y 0=false ∧ y 1=false ∧ y 2=false ∧
      ((y 3=false ∧ y 4=true ∧ y 5=false) ∨ (y 3=true ∧ y 4=false ∧ y 5=true)) := by
  rw [← frame_table]
  simp [Model,ModelCode.Model,frame,frameOK,evalClause,Bool.and_assoc,Bool.or_assoc]

def origin (v : Nat) := 3*v+6
def first (i : Nat) := 3*i+7
def second (i : Nat) := 3*i+8
private def lifted (l : Literal) : Literal := (origin l.1,l.2)

def chain (r : Guard.SourceRow) (i : Nat) : Formula :=
  [[lifted r.a,(first i,true),(0,true)],[(first i,false),lifted r.b,(second i,true)],
   [(second i,false),lifted r.c,(1,true)]]

theorem wire_rule (a b c u w : Bool) :
    ((a || u) && (!u || b || w) && (!w || c)) = true → (a || b || c) = true := by decide +revert

theorem wire_extend (a b c : Bool) :
    (a || b || c) = true →
      ((a || !a) && (!(!a) || b || (!a && !b)) && (!(!a && !b) || c)) = true := by decide +revert

private theorem chain_read (r : Guard.SourceRow) (i : Nat) (y : Assignment)
    (zero : y 0=false) (one : y 1=false) :
    Model (chain r i) y ↔
      ((Guard.val (fun v => y (origin v)) r.a || y (first i)) &&
       (!y (first i) || Guard.val (fun v => y (origin v)) r.b || y (second i)) &&
       (!y (second i) || Guard.val (fun v => y (origin v)) r.c)) = true := by
  simp [Model,ModelCode.Model,chain,evalClause,lifted,Guard.val,zero,one,Bool.and_assoc,Bool.or_assoc]

private def taut : Guard.SourceRow := ⟨(0,true),(0,false),(0,true)⟩

def rows (f : Formula) (extra : Nat) := Guard.rowsOf f ++ List.replicate extra taut

private theorem rows_read (f : Formula) (extra : Nat) (x : Assignment) (legal : Direction.Width3 f) :
    ((rows f extra).map Guard.clause).all (evalClause x) = f.all (evalClause x) := by
  have yes : evalClause x (Guard.clause taut) = true := by cases b : x 0 <;> simp [taut,Guard.clause,evalClause,b]
  simp [rows,Guard.rows_readback f legal,yes]

def image (f : Formula) (extra : Nat) : Formula :=
  frame ++ (rows f extra).zipIdx.flatMap (fun (r,i) => chain r i)

def extend (rs : List Guard.SourceRow) (x : Assignment) (v : Nat) : Bool :=
  if v<6 then v == 4 else
    let j := (v-6)/3
    match (v-6)%3 with
    | 0 => x j
    | 1 => rs[j]?.any (fun r => !Guard.val x r.a)
    | _ => rs[j]?.any (fun r => !Guard.val x r.a && !Guard.val x r.b)

private theorem extend_origin (rs : List Guard.SourceRow) (x : Assignment) (v : Nat) :
    extend rs x (origin v) = x v := by simp [extend,origin,show ¬3*v+6<6 by omega]

theorem original_readback (f : Formula) (extra : Nat) (legal : Direction.Width3 f) :
    (∃ y, Model (image f extra) y) ↔ ∃ x, Model f x := by
  let rs := rows f extra
  constructor
  · rintro ⟨y,hy⟩
    simp only [Model,ModelCode.Model,image,List.all_append,Bool.and_eq_true] at hy
    obtain ⟨zero,one,_⟩ := (frame_models y).mp hy.1
    let x := fun v => y (origin v)
    refine ⟨x,?_⟩
    change f.all (evalClause x) = true
    rw [← rows_read f extra x legal]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have seen : r ∈ rs.zipIdx.map Prod.fst := by simpa using hr
    obtain ⟨⟨r',i⟩,hi,eq⟩ := List.mem_map.mp seen
    change r'=r at eq
    subst r'
    have ok : Model (chain r i) y := List.all_eq_true.mpr fun c h =>
      List.all_eq_true.mp hy.2 c (List.mem_flatMap.mpr ⟨(r,i),hi,h⟩)
    have bits := wire_rule _ _ _ _ _ ((chain_read r i y zero one).mp ok)
    simpa [x,Guard.val,Guard.clause,evalClause,Bool.or_assoc] using bits
  · rintro ⟨x,hx⟩
    let y := extend rs x
    have fixed : Model frame y := (frame_models y).mpr ⟨rfl,rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    refine ⟨y,?_⟩
    simp only [Model,ModelCode.Model,image,List.all_append,Bool.and_eq_true]
    refine ⟨fixed,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨⟨r,i⟩,hi,cl⟩ := List.mem_flatMap.mp hc
    have idx := List.mem_zipIdx' hi
    have atRow : rs[i]? = some r := by rw [List.getElem?_eq_getElem idx.1,← idx.2]
    have truth := List.all_eq_true.mp ((rows_read f extra x legal).trans hx)
      (Guard.clause r) (List.mem_map.mpr ⟨r,List.mem_of_getElem? atRow,rfl⟩)
    have h := wire_extend (Guard.val x r.a) (Guard.val x r.b) (Guard.val x r.c)
      (by simpa [Guard.val,Guard.clause,evalClause,Bool.or_assoc] using truth)
    have a : y (first i) = !Guard.val x r.a := by
      simp [y,extend,first,show ¬3*i+7<6 by omega,show 3*i+7-6=3*i+1 by omega,
        show (3*i+1)/3=i by omega,atRow]
    have b : y (second i) = (!Guard.val x r.a && !Guard.val x r.b) := by
      simp [y,extend,second,show ¬3*i+8<6 by omega,show 3*i+8-6=3*i+2 by omega,
        show (3*i+2)/3=i by omega,atRow]
    have orig : (fun v => y (origin v)) = x := funext (extend_origin rs x)
    have m := (chain_read r i y rfl rfl).mpr (by rw [orig,a,b]; exact h)
    exact List.all_eq_true.mp m c cl

end GAlgebra.SatReadback.CubicLift
