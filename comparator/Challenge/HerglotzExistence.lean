module

public import Challenge.Basic
public import Challenge.HerglotzCoefficients
public import Challenge.HerglotzFamily

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/HerglotzExistence.lean -/
noncomputable section
open Set Metric Filter MeasureTheory Complex
open scoped Topology
namespace Springer

theorem herglotz_representation : HerglotzRepresentation := by sorry

end Springer
end
