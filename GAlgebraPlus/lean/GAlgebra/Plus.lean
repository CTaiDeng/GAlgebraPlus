import GAlgebra.Paths
import GAlgebra.Repair
import GAlgebra.TrivialFiber
import GAlgebra.FlowGluing

set_option autoImplicit false
namespace GAlgebra

/-- Rows are in the original frozen task coordinates. Empty rows and zero coefficients are legal. -/
structure PlusChart where
  rows : List (List Rat)
  rhs : List Rat
  strict : List Bool
  guards : List (Rat × Bool)
  deriving Repr

def plusDot (row weights : List Rat) : Rat :=
  (row.zipWith (· * ·) weights).sum

def plusSign (x : Rat) (strict : Bool) : Bool :=
  if strict then decide (0 < x) else decide (0 ≤ x)

def PlusChart.accepts (m : PlusChart) (w : List Rat) : Bool :=
  m.strict.length == w.length && m.rows.all (fun r => r.length == w.length) &&
    (m.rows.map (fun r => plusDot r w)) == m.rhs &&
    (w.zipWith plusSign m.strict).all id && m.guards.all (fun (x,s) => plusSign x s)

theorem plus_endpoint_rows (m : PlusChart) (w : List Rat) (hit : m.accepts w = true) :
    m.rows.map (fun r => plusDot r w) = m.rhs := by
  simp [PlusChart.accepts, Bool.and_eq_true] at hit
  exact hit.1.1.2

def plusCredit (old before after discount reward damage : Rat) : Rat :=
  discount*old + reward*max (before-after) 0 - damage*max (after-before) 0

theorem plus_credit_descent (old before after discount reward damage : Rat) (h : after ≤ before) :
    plusCredit old before after discount reward damage = discount*old + reward*(before-after) := by
  have pos : 0 ≤ before-after := by grind
  have neg : after-before ≤ 0 := by grind
  unfold plusCredit
  grind

theorem plus_contraction_bound (energy : Nat → Rat) (q : Rat) (hq : 0 ≤ q)
    (step : ∀ n, energy (n+1) ≤ q * energy n) (n : Nat) :
    energy n ≤ q^n * energy 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_left ih hq
    rw [Rat.pow_succ, Rat.mul_comm (q^n) q, Rat.mul_assoc]
    exact Rat.le_trans (step n) h

theorem plus_conservative {Task Proof : Type} (checks : Task → Proof → Prop)
    (old new : Task → Proof → Prop)
    (lift : ∀ t p, old t p → new t p) (t : Task) :
    (∃ p, old t p ∧ checks t p) → ∃ p, new t p ∧ checks t p := by
  rintro ⟨p, produced, verified⟩
  exact ⟨p, lift t p produced, verified⟩

theorem plus_separator {Witness State : Type} (read : Witness → State) (old : Witness → Prop)
    (test : State → Rat) (target : State) (vanish : ∀ w, old w → test (read w) = 0)
    (detected : test target ≠ 0) : ¬ ∃ w, old w ∧ read w = target := by
  rintro ⟨w, hw, h⟩
  exact detected (h ▸ vanish w hw)

theorem plus_pair_majorant (a b : Rat) : 2*a*b ≤ a*a+b*b := by
  have sq : 0 ≤ (a-b)*(a-b) := by
    rcases (Rat.le_total (a := a) (b := b)) with h | h
    · have nonneg : 0 ≤ b-a := by grind
      have hh := Rat.mul_nonneg nonneg nonneg
      have eq : (a-b)*(a-b) = (b-a)*(b-a) := by grind
      rw [eq]; exact hh
    · exact Rat.mul_nonneg (by grind) (by grind)
  grind

theorem plus_gram_nonnegative (atoms : List (Rat × Rat))
    (weights : ∀ p ∈ atoms, 0 ≤ p.1) :
    0 ≤ (atoms.map (fun p => p.1 * p.2^2)).sum := by
  induction atoms with
  | nil => decide
  | cons p rest ih =>
    have hw := weights p (List.mem_cons_self ..)
    have hs : 0 ≤ p.2 * p.2 := by
      rcases (Rat.le_total (a := 0) (b := p.2)) with hp | hp
      · exact Rat.mul_nonneg hp hp
      · have hn : 0 ≤ -p.2 := by grind
        have h := Rat.mul_nonneg hn hn
        grind
    have ht := ih (fun a ha => weights a (List.mem_cons_of_mem _ ha))
    have hp := Rat.mul_nonneg hw hs
    simp only [List.map_cons, List.sum_cons]
    rw [show p.2^2 = p.2*p.2 by grind]
    exact Rat.add_nonneg hp ht

theorem plus_all_degrees {Fiber Polynomial : Type} (degree : Polynomial → Nat)
    (reads : Fiber → Polynomial → Prop)
    (covered : ∀ f d p, degree p ≤ d → reads f p) : ∀ f p, reads f p :=
  fun f p => covered f (degree p) p (Nat.le_refl _)

inductive PlusFamily where
  | number | dynamics

private def probeGraph : DirectedGraph (Fin 2) Bool where
  source _ := 0
  target _ := 1

private def probeEdges (v : Fin 2) : List {e : Bool // probeGraph.source e = v} :=
  if h : (0 : Fin 2) = v then [⟨false,h⟩,⟨true,h⟩] else []

/-- Both proposals for one type undergo the same exact endpoint test. -/
def plusModel (m : PlusChart) (proposal : Bool → List Rat) : LHTSFinite 2 Bool where
  graph := probeGraph
  candidates := probeEdges
  complete := by intro e; cases e <;> decide +kernel
  legal e := m.accepts (proposal e)
  cost _ := 1
  consumption _ := [1]
  terminal v _ := v == 1
  remainingLower v _ := if v == 1 then 0 else 1
  lowerSound := by
    intro caps start finish path before after _ terminal
    cases path with
    | nil v => simp_all [DirectedGraph.pathEdges]
    | cons edge rest => simp [DirectedGraph.pathEdges, probeGraph]

def plusHit (charts : PlusFamily → PlusChart) (proposals : PlusFamily → Bool → List Rat)
    (tag : PlusFamily) (budget : Nat) : Option (Nat × List Bool) :=
  let models := fun t => plusModel (charts t) (proposals t)
  if budget < (models tag).remainingLower 0 [0] then none
  else tphHit (n := fun _ => 2) (Edge := fun _ => Bool) models ⟨tag,0,[budget]⟩ 1

private def exampleChart : PlusFamily → PlusChart
  | .number => ⟨[[1,0],[0,1]],[1/9,4/9-1/9],[false,false],[]⟩
  | .dynamics => ⟨[[1,0,0],[-2,2,0],[1,-2,1]],[56,48,-8],[true,true,true],[]⟩

private def exampleWeights : PlusFamily → Bool → List Rat
  | .number, true => [1/9,1/3]
  | .number, false => [0,0]
  | .dynamics, true => [56,80,96]
  | .dynamics, false => [56,56,56]

theorem plus_two_family_hits :
    plusHit exampleChart exampleWeights .number 1 = some (1,[true]) ∧
    plusHit exampleChart exampleWeights .dynamics 1 = some (1,[true]) ∧
    plusHit exampleChart exampleWeights .dynamics 0 = none := by decide +kernel

theorem plus_xi_stage_zero :
    XiArithmetic.classicalMoment 0 [(0,(1 : Rat))] = 2/15 ∧
    XiArithmetic.classicalMoment 0 [(1,(1 : Rat))] = 19/135 := by decide +kernel

end GAlgebra
