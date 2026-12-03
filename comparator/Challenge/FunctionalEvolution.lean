module

public import Challenge.ReciprocalResidue
public import Challenge.ModelSeries
public import Challenge.FunctionalDerivative

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/FunctionalEvolution.lean -/
noncomputable section
open PowerSeries Finset MeasureTheory
namespace Springer

def averagedDirection (H : PowerSeries ℂ) (a : Circle → ℂ) (μ : Measure Circle) : PowerSeries ℂ :=
  PowerSeries.mk fun j => ∫ ξ, (ξ:ℂ)^2*(reciprocalDirection H (a ξ)).coeff j ∂μ

end Springer
end
