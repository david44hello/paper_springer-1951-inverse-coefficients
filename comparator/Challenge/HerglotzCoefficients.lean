module

public import Challenge.Basic

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/HerglotzCoefficients.lean -/
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace Springer

def herglotzTransform (μ : Measure Circle) (z : ℂ) := ∫ ξ, (1+(ξ:ℂ)*z)/(1-(ξ:ℂ)*z) ∂μ

end Springer
end
