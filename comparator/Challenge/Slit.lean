module

public import Challenge.Basic

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/Slit.lean -/
noncomputable section
open Set Function Filter Finset Polynomial
open scoped Topology Polynomial
namespace Springer

def slitMap (b z : ℂ) := z+b/z

end Springer
end
