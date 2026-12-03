import GAlgebra.SatBooleanPullback

namespace GAlgebra.SatReadback.WitnessSpan

open Eikonal BooleanPullback WindowHull

private theorem append (y : Assignment) (a b : Poly) :
    xorOn y (a++b)=(xorOn y a ^^ xorOn y b) := by
  induction a with
  | nil => simp [xorOn]
  | cons s a ih => simp [xorOn,ih]

private theorem sum (y z : Assignment) (p : Poly) :
    xorOn (fun t => y t ^^ z t) p=(xorOn y p ^^ xorOn z p) := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [xorOn,ih,Bool.xor_assoc,Bool.xor_left_comm]

private theorem map (y g : Nat → Nat) (z : Assignment) (p : Poly) :
    xorOn (fun t => z (y t)) (p.map g)=xorOn (fun t => z (y (g t))) p := by
  induction p with | nil => rfl | cons a p ih => simp [xorOn,ih]

def against (y : Assignment) (a : Poly) (t : Nat) := xorOn (fun s => y (s ||| t)) a

theorem product_functional (y : Assignment) (a p : Poly) :
    xorOn y (multiply a p)=xorOn (against y a) p := by
  rw [multiply,normal_functional]
  induction a with
  | nil =>
    change false=xorOn (fun _ => false) p
    induction p with | nil => rfl | cons t p ih => simp [xorOn,← ih]
  | cons s a ih =>
    rw [List.flatMap_cons,append,ih]
    have mapped := map id (s ||| ·) y p
    change xorOn y (p.map (s ||| ·))=xorOn (fun t => y (s ||| t)) p at mapped
    rw [mapped,← sum]
    rfl

/-- Reference expansion only. The solver computes products by repeated compression. -/
def choices : List (List Poly) → List Poly
  | [] => [[0]]
  | row::rest => row.flatMap (fun l => (choices rest).map (multiply l))

theorem products_functional (rows : List (List Poly)) (y : Assignment) :
    (∃ p∈products rows, xorOn y p=true) ↔ ∃ p∈choices rows, xorOn y p=true := by
  induction rows generalizing y with
  | nil => rfl
  | cons row rest ih =>
    rw [products,attachRow,basis_functional,choices]
    have regroup (ps : List Poly) :
        (∃ p∈row.flatMap (fun l => ps.map (multiply l)), xorOn y p=true) ↔
          ∃ l∈row, ∃ p∈ps, xorOn (against y l) p=true := by
      constructor
      · rintro ⟨_,hp,good⟩
        obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hp
        obtain ⟨p,ht,rfl⟩ := List.mem_map.mp hm
        exact ⟨l,hl,p,ht,(product_functional ..).symm.trans good⟩
      · rintro ⟨l,hl,p,ht,good⟩
        exact ⟨_,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨p,ht,rfl⟩⟩,(product_functional ..).trans good⟩
    rw [regroup,regroup]
    exact exists_congr (fun l => and_congr_right (fun _ => ih (against y l)))

def singleton? (f : Formula) : Option AffineFibre.View :=
  let g := AffineFibre.compile f
  ((g.clauses.flatten.eraseDups).filterMap (fun l => AffineFibre.cut? g [l])).minOn? (fun v => v.clauses.length)

theorem singleton_readback (f : Formula) (v : AffineFibre.View) (done : singleton? f=some v) :
    v.yes ↔ CutEnergy.HasModel f := by
  obtain ⟨l,_,ok⟩ := List.mem_filterMap.mp (List.minOn?_mem done)
  exact (AffineFibre.cut_readback _ [l] v ok).trans (exists_congr (AffineFibre.compile_readback f))

def signed? (f : Formula) : Option Bool := do
  let v ← singleton? f
  v.finish? (Boundary.budget f)

theorem signed_sound (f : Formula) {b : Bool} (h : signed? f=some b) : b=true ↔ CutEnergy.HasModel f := by
  cases c : singleton? f with
  | none => simp [signed?,c] at h
  | some v =>
    exact (AffineFibre.View.finish_sound _ _ (by simpa [signed?,c] using h)).trans (singleton_readback _ _ c)

def decide? (f : Formula) :=
  match AffineTransversal.decide? f with
  | some b => some b
  | none => match signed? f with
    | some b => some b
    | none => BooleanPullback.paid? f

theorem decide_sound (f : Formula) {b : Bool} (h : decide? f=some b) : b=true ↔ CutEnergy.HasModel f := by
  cases first : AffineTransversal.decide? f with
  | some a =>
    obtain rfl : a=b := by simpa [decide?,first] using h
    exact AffineTransversal.decide_sound _ first
  | none =>
    cases second : signed? f with
    | some a =>
      obtain rfl : a=b := by simpa [decide?,first,second] using h
      exact signed_sound _ second
    | none => exact BooleanPullback.paid_sound _ (by simpa [decide?,first,second] using h)

end GAlgebra.SatReadback.WitnessSpan
