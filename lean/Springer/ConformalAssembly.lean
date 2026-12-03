module

public import Springer.ConformalRiemann
public import Springer.ConformalFamily
public import Springer.ConformalLimit

set_option backward.proofsInPublic true
@[expose] public section

/-!
Assembly of the normalized disk Loewner representation from the conformal mapping,
normal-family, dilation-family, limit, and ODE modules.
-/

noncomputable section
open Set
namespace Springer

private lemma montelProperty : MontelProperty :=
  fun {_} hU {_} hd hb => montel_subsequence hU hd hb

private lemma riemannProperty : RiemannProperty :=
  fun {_} hUo hUc hUb h0 hsq => exists_riemann_map hUo hUc hUb h0 hsq

/-- A dilation `z ↦ ψ (r z)` of a normalized disk map is the end of a normalized evolution. -/
theorem diskEvolution_dilate {ρ : ℝ} {ψ : ℂ → ℂ} (hρ : 0<ρ) (hρ1 : ρ<1) (hψ : DiskMap ψ ρ)
    {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ φ χ, DiskEvolution (Real.log (1/(r*ρ))) φ χ ∧
      EqOn (φ (Real.log (1/(r*ρ)))) (fun z => ψ ((r:ℂ)*z)) disc :=
  diskEvolution_dilate_of montelProperty riemannProperty hρ hρ1 hψ hr hr1

/-- The normalized disk Loewner representation, proved from standard axioms alone. -/
theorem normalizedLoewnerRepresentation : NormalizedLoewnerRepresentation := by
  intro ψ ρ hρ hρ1 hψa hψm hψi hψ0 hψd
  have hψ : DiskMap ψ ρ := ⟨hψa, hψm, hψi, hψ0, hψd⟩
  obtain ⟨φ, χ, hev, hend⟩ :=
    diskEvolution_limit hρ hρ1 hψ (fun r hr hr1 => diskEvolution_dilate hρ hρ1 hψ hr hr1)
  obtain ⟨p, hp⟩ := hev.exists_data hρ hρ1 hend
  exact ⟨p, φ, hp⟩

end Springer
