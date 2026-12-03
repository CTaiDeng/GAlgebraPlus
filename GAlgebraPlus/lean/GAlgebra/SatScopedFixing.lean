import GAlgebra.SatBoundaryCore
import GAlgebra.SatWindowCount

namespace GAlgebra.SatReadback.ScopedFixing

open Eikonal CutEnergy

/-- Two bits represent an unassigned name or one of its two selected polarities. -/
def rail (v : Nat) (b : Bool) := 2*v+b.toNat

def active (v : Nat) : Clause := [(rail v false,true),(rail v true,true)]

def permitted (v : Nat) : Clause := [(rail v false,false),(rail v true,false)]

def demands (scope : List Nat) (c : Clause) : Formula :=
  let inside := c.filter fun l => scope.contains l.1
  let witnesses := inside.map fun l => (rail l.1 l.2,true)
  inside.flatMap fun l => [[(rail l.1 false,false)] ++ witnesses, [(rail l.1 true,false)] ++ witnesses]

def encoding (f : Formula) (scope : List Nat) : Formula :=
  scope.map permitted ++ f.flatMap (demands scope)

def decode (scope : List Nat) (x : Assignment) : Fixing :=
  ⟨scope.filter (fun v => x (rail v false) || x (rail v true)),
   scope.filter (fun v => x (rail v true))⟩

private theorem decode_names (scope : List Nat) (x : Assignment) (v : Nat) :
    (decode scope x).names.contains v =
      (scope.contains v && (x (rail v false) || x (rail v true))) := by
  apply Bool.eq_iff_iff.mpr
  simp [decode]

private theorem decode_ones (scope : List Nat) (x : Assignment) (v : Nat) :
    (decode scope x).ones.contains v = (scope.contains v && x (rail v true)) := by
  apply Bool.eq_iff_iff.mpr
  simp [decode]

private theorem selected (scope : List Nat) (x : Assignment) (exclusive : ModelCode.Model (scope.map permitted) x)
    (v : Nat) (b : Bool) :
    ((decode scope x).names.contains v && ((decode scope x).ones.contains v == b)) =
      (scope.contains v && x (rail v b)) := by
  rw [decode_names,decode_ones]
  cases inside : scope.contains v with
  | false => simp
  | true =>
    have valid := List.all_eq_true.mp exclusive (permitted v)
      (List.mem_map.mpr ⟨v,List.contains_iff_mem.mp inside,rfl⟩)
    cases a : x (rail v false) <;> cases t : x (rail v true) <;> cases b <;>
      simp_all [permitted,evalClause]

theorem encoding_readback (f : Formula) (scope : List Nat) (x : Assignment) :
    ModelCode.Model (encoding f scope) x ↔
      ModelCode.Model (scope.map permitted) x ∧ accepted (decode scope x) f=true := by
  change ((scope.map permitted) ++ f.flatMap (demands scope)).all _=true ↔ _
  rw [List.all_append,Bool.and_eq_true]
  apply and_congr_right
  intro exclusive
  have hits (c : Clause) :
      evalClause x ((c.filter (fun l => scope.contains l.1)).map (fun l => (rail l.1 l.2,true))) =
      confirms (decode scope x) c := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalClause,List.any_eq_true,List.mem_map,List.mem_filter,confirms]
    constructor
    · rintro ⟨_,⟨l,⟨hl,inside⟩,rfl⟩,bit⟩
      refine ⟨l,hl,?_⟩
      rw [selected scope x exclusive]
      exact Bool.and_eq_true_iff.mpr ⟨inside,by simpa using bit⟩
    · rintro ⟨l,hl,bit⟩
      rw [selected scope x exclusive,Bool.and_eq_true] at bit
      exact ⟨_,⟨l,⟨hl,bit.1⟩,rfl⟩,by simp [bit.2]⟩
  have row (c : Clause) : (demands scope c).all (evalClause x) =
      (!touches (decode scope x) c || confirms (decode scope x) c) := by
    cases confirmed : confirms (decode scope x) c with
    | true =>
      simp [demands,evalClause,List.all_flatMap,List.all_map,← hits c,evalClause] at *
      simp_all
    | false =>
      apply Bool.eq_iff_iff.mpr
      simp only [demands,List.all_flatMap,List.all_eq_true,List.mem_filter,List.all_cons,
        List.all_nil,Bool.and_true,List.singleton_append,evalClause,List.any_cons]
      have no := (hits c).trans confirmed
      change (List.any _ _)=false at no
      simp only [no,Bool.or_false,Bool.and_eq_true,Bool.not_eq_true',touches,List.any_eq_false]
      constructor
      · intro h l hl
        rw [decode_names]
        cases member : scope.contains l.1 with
        | false => simp
        | true =>
          have pair := h l ⟨hl,member⟩
          cases a : x (rail l.1 false) <;> cases b : x (rail l.1 true) <;> simp_all
      · intro h l hl
        have off := h l hl.1
        rw [decode_names] at off
        cases a : x (rail l.1 false) <;> cases b : x (rail l.1 true) <;> simp_all
  change (f.flatMap (demands scope)).all (evalClause x)=true ↔ f.all _=true
  simp only [List.all_flatMap,List.all_eq_true,row]

/-- Ask for a fixing covering the required names. The answer is replayed on the
original rows, independently of the SAT search and its temporary names. -/
def candidate? (f : Formula) (scope required : List Nat) : Option Fixing := do
  let pins ← Boundary.findModel (2*scope.length) (required.map active ++ encoding f scope)
  let g := decode scope (fun n => pins.contains (n,true))
  if required.all g.names.contains && accepted g f then some g else none

/-- Retain the previously covered names and try each missing one. -/
def greatest (f : Formula) (scope : List Nat) : Fixing := Id.run do
  let mut best : Fixing := ⟨[],[]⟩
  for v in scope do
    if !best.names.contains v then
      if let some g := candidate? f scope (v::best.names) then best := g
  return best

/-- Scope discovery only reads the raw variable graph. Names can be sparse. -/
def scopes (f : Formula) : List (List Nat) :=
  let cap := Boundary.budget f
  let bags := (variables f).filterMap fun v =>
    let bag := (variables (Boundary.inside f [v])).mergeSort
    if 2*bag.length ≤ cap then some bag else none
  bags.eraseDups.mergeSort (fun a b => a.length≤b.length)

def sweep : List (List Nat) → Formula → Formula
  | [],f => f
  | bag::rest,f =>
    let live := variables (Boundary.inside f bag)
    let support := bag.filter live.contains
    let next := if support.isEmpty then f else peel f (greatest f support)
    sweep rest next

theorem sweep_readback (bags : List (List Nat)) (f : Formula) :
    HasModel (sweep bags f) ↔ HasModel f := by
  induction bags generalizing f with
  | nil => rfl
  | cons bag rest ih =>
    unfold sweep
    rw [ih]
    split
    · rfl
    · exact (peel_readback _ _).symm

def residual (f : Formula) := sweep (scopes f) f

def reduced (f : Formula) := Boundary.residual (residual f)

theorem reduced_readback (f : Formula) : HasModel (reduced f) ↔ HasModel f :=
  (Boundary.fold_readback _ _ _).trans (sweep_readback _ _)

def finish? (cap : Nat) (f : Formula) : Option Bool :=
  match Boundary.units? f with
  | some b => some b
  | none =>
    let n := (variables f).length
    if n ≤ cap then Boundary.local? n f else none

theorem finish_sound (cap : Nat) (f : Formula) {b : Bool} (done : finish? cap f=some b) :
    b=true ↔ HasModel f := by
  unfold finish? at done
  cases h : Boundary.units? f with
  | some v =>
    obtain rfl : v=b := by simpa [h] using done
    exact Boundary.units_sound _ h
  | none =>
    simp only [h] at done
    split at done
    · exact Boundary.local_sound _ _ done
    · contradiction

def decide? (f : Formula) : Option Bool := finish? (Boundary.budget f) (reduced f)

theorem decide_sound (f : Formula) {b : Bool} (done : decide? f=some b) :
    b=true ↔ HasModel f := (finish_sound _ _ done).trans (reduced_readback f)

def solve (f : Formula) : Bool :=
  let r := reduced f
  match finish? (Boundary.budget f) r with
  | some b => b
  | none => WindowCount.solve 0 r

theorem solve_readback (f : Formula) : solve f=true ↔ HasModel f := by
  unfold solve
  dsimp only
  cases h : finish? (Boundary.budget f) (reduced f) with
  | some v =>
    exact (finish_sound _ _ h).trans (reduced_readback f)
  | none => exact (WindowCount.solve_readback _ _).trans (reduced_readback f)

end GAlgebra.SatReadback.ScopedFixing
