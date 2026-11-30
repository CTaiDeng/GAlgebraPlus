import GAlgebraPlus

open GAlgebra GAlgebra.Plus
namespace CorrespondenceExamples

/-- All statements in this file start with typed Lean inputs. -/
def atoms : List (Rat × Rat) := [(0,1),(1/3,-1),(1/3,2)]
def momentTask : Task := .spectral 2 "finite-rational-measure" none (.atoms atoms)

theorem all_degree_endpoint : taskAccepts momentTask [] = true := by decide +kernel

example (p : Rat → Rat) :
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => (z*w) * (p z)^2)).sum ∧
    0 ≤ ((mergeAtoms atoms).map (fun (z,w) => ((4/9-z)*w) * (p z)^2)).sum :=
  atomic_readback 2 "finite-rational-measure" atoms all_degree_endpoint p

example : ∀ w, taskAccepts (.spectral 1 "trivial-Q" (some 0) (.xiStage 0)) w = false :=
  xi_zero_cutoff.1

example : taskAccepts (.prime (.goldbach 50)) [0,2,0,6] = true := by decide +kernel

def radial : Task := .poloidal 1 2

example : ∃ c, radial.chart = .ok c ∧ EndpointSpec c.endpoint [56,80,96] :=
  (task_accepts_iff radial [56,80,96]).mp curl_certified.1

example (x : Rat) (hx : 1 ≤ x ∧ x ≤ 2) :
    56 ≤ 5*(-88+64*x-8*x^2) - 8*(5-2*x)*(2*x-11) := curl_interval x hx

example : taskAccepts (.kinetic (1,1) (1,2) (1/8) (1/4) (1/3)) [3/4,1/2,5/8,1/4] = true :=
  by decide +kernel

end CorrespondenceExamples
