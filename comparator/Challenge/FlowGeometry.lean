module

public import Challenge.LoewnerInput
public import Challenge.Comparison
public import Challenge.TimeChange
public import Challenge.HerglotzCoefficients
public import Challenge.LaurentFlow
public import Challenge.VelocityCoefficients
public import Mathlib
public import Challenge.Basic
public import Challenge.FunctionalEvolution

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/FlowGeometry.lean -/
noncomputable section
open Set Complex Filter Function MeasureTheory Metric
open scoped Topology
namespace Springer

def timeRemainder (g : ℂ → ℂ) (φ : ℝ → ℂ → ℂ) (t : ℝ) :=
  flowRemainder g (φ (elapsed t)) (Real.sqrt t)

end Springer
end
