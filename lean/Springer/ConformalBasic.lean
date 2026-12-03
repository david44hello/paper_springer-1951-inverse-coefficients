module

public import Springer.LoewnerInput

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Springer

/-- Every point outside `U` lies on a connected unbounded part of the complement,
so no closed path in `U` winds around it. -/
def Unholed (U : Set ℂ) : Prop :=
  ∀ a ∉ U, ∃ C : Set ℂ, a ∈ C ∧ C ⊆ Uᶜ ∧ IsPreconnected C ∧ ¬ Bornology.IsBounded C

/-- Zero-free holomorphic functions on `U` have holomorphic square roots. -/
def HasSqrtOn (U : Set ℂ) : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F U → (∀ z ∈ U, F z ≠ 0) →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, G z ^ 2 = F z

/-- A one-to-one analytic map of the unit disk into itself that fixes 0, with derivative `a` there. -/
structure DiskMap (f : ℂ → ℂ) (a : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f disc
  maps : MapsTo f disc disc
  univalent : InjOn f disc
  fixed_zero : f 0 = 0
  at_origin : HasDerivAt f (a:ℂ) 0

/-- A normalized family of disk maps with its transition maps, in the time `l`
for which the derivative at 0 is `exp (-l)`. -/
structure DiskEvolution (T : ℝ) (φ : ℝ → ℂ → ℂ) (χ : ℝ → ℝ → ℂ → ℂ) : Prop where
  map : ∀ l ∈ Icc 0 T, DiskMap (φ l) (Real.exp (-l))
  initial : EqOn (φ 0) id disc
  transition : ∀ l m, 0 ≤ l → l ≤ m → m ≤ T → DiskMap (χ l m) (Real.exp (l-m))
  comp : ∀ l m, 0 ≤ l → l ≤ m → m ≤ T → EqOn (φ m) (χ l m ∘ φ l) disc

end Springer
