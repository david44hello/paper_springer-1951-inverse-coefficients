module

public import Challenge.FlowNormalization

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/TimeChange.lean -/
noncomputable section
open Set Complex MeasureTheory
namespace Springer

def elapsed (t : ℝ) := -Real.log t/2

end Springer
end
