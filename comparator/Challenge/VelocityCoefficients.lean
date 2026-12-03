module

public import Challenge.ReciprocalResidue
public import Challenge.Basic

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/VelocityCoefficients.lean -/
noncomputable section
open Finset PowerSeries Set Filter Complex
open scoped Topology
namespace Springer

def storedRemainder (R : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => -taylorCoeff R (k+1))

end Springer
end
