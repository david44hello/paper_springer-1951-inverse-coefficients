/-
Two statements of the paper, each assembled into one theorem: the Loewner representation with the uniqueness of its
trajectories, and the evolution equation at infinity for a map that omits a closed disk.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.LoewnerTwins
public import Springer.LoewnerUnique
public import Springer.ActualCoefficientFlow
public import Springer.FlowExterior

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Function Complex
open scoped Topology
namespace Springer

/-- The normalized Loewner representation in the disk: a Herglotz field with measurable slices, for every initial
point a unique absolutely continuous solution of the differential equation, univalent self-maps with derivative
`exp (-l)` at the origin, and the given map at the final time. -/
theorem loewner_representation_with_uniqueness {ψ : ℂ → ℂ} {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (ha : AnalyticOnNhd ℂ ψ disc) (hm : MapsTo ψ disc disc) (hi : InjOn ψ disc) (h0 : ψ 0=0)
    (hd : HasDerivAt ψ (ρ:ℂ) 0) :
    ∃ p φ : ℝ → ℂ → ℂ,
      (∀ z∈disc, AEMeasurable (fun l => p l z) (volume.restrict (Icc 0 (Real.log (1/ρ))))) ∧
      (∀ᵐ l ∂volume.restrict (Icc 0 (Real.log (1/ρ))),
        AnalyticOnNhd ℂ (p l) disc ∧ p l 0=1 ∧ ∀ z∈disc, 0<(p l z).re) ∧
      (∀ z∈disc, φ 0 z=z ∧
        AbsolutelyContinuousOnInterval (fun l => φ l z) 0 (Real.log (1/ρ)) ∧
        (∀ᵐ l ∂volume.restrict (Icc 0 (Real.log (1/ρ))),
          HasDerivAt (fun s => φ s z) (-φ l z*p l (φ l z)) l) ∧
        (∀ y : ℝ → ℂ, y 0=z → AbsolutelyContinuousOnInterval y 0 (Real.log (1/ρ)) →
          MapsTo y (Icc 0 (Real.log (1/ρ))) disc →
          (∀ᵐ l ∂volume.restrict (Icc 0 (Real.log (1/ρ))), HasDerivAt y (-y l*p l (y l)) l) →
          EqOn y (fun l => φ l z) (Icc 0 (Real.log (1/ρ))))) ∧
      (∀ l∈Icc 0 (Real.log (1/ρ)), AnalyticOnNhd ℂ (φ l) disc ∧ InjOn (φ l) disc ∧ MapsTo (φ l) disc disc ∧
        φ l 0=0 ∧ HasDerivAt (φ l) (Real.exp (-l):ℂ) 0) ∧
      EqOn (φ (Real.log (1/ρ))) ψ disc := by
  obtain ⟨p, φ, h⟩ := normalizedLoewnerRepresentation ψ ρ hρ hρ1 ha hm hi h0 hd
  refine ⟨p, φ, h.p_meas, h.p_good, fun z hz => ⟨h.initial hz, h.path_ac z hz, h.path_deriv z hz, ?_⟩,
    fun l hl => ⟨h.analytic l hl, h.univalent l hl, h.maps l hl, h.fixed_zero l hl, h.at_origin l hl⟩, h.terminal⟩
  intro y hy0 hy hym hyd
  exact h.solution_unique hρ hρ1.le hz hy0 hy hym hyd

/-- For a map of the class that omits the closed disk of radius `ρ` about `w₀`: functions `Y t`, analytic near
infinity, for `ρ^2 ≤ t ≤ 1`, of the form `w + P t - H t (w)`, from the translation `w - w₀` to the inverse function,
whose center `P` and coefficients `H` satisfy the evolution equations driven by probability measures on the circle
(`CoefficientFlow`). -/
theorem evolution_at_infinity {g : ℂ → ℂ} (hg : Sigma g) {w₀ : ℂ} {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (hom : ∀ z∈exterior, ρ<‖g z-w₀‖) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∃ (Y : ℝ → ℂ → ℂ) (H : ℝ → PowerSeries ℂ) (P : ℝ → ℂ) (μ : ℝ → Measure Circle),
      (∀ t∈Icc (ρ^2) 1, AnalyticOnNhd ℂ (Y t) {w | R₀<‖w‖}) ∧
      (∀ t∈Icc (ρ^2) 1, ∀ w : ℂ, R₀<‖w‖ →
        HasSum (fun k : ℕ => (H t).coeff k*(w⁻¹)^(k+1)) (w+P t-Y t w)) ∧
      (∀ w : ℂ, R₀<‖w‖ → Y (ρ^2) w=w-w₀ ∧ Y 1 w=invFunOn g exterior w) ∧
      P (ρ^2) = -w₀ ∧
      (∀ f : C(Circle,ℂ), Measurable (fun t => ∫ ξ, f ξ ∂μ t)) ∧
      CoefficientFlow g (ρ^2) H P μ := by
  obtain ⟨p, φ, h⟩ := Sigma.normalizedLoewner_of_omitted_disk hg w₀ hρ hρ1 hom
  obtain ⟨μ, hflow, h0, hweak⟩ := actual_coefficient_flow hg hρ hρ1 hom h
  obtain ⟨K, hK, hY, hsum, hend⟩ := actual_exterior_family hg hρ hρ1 hom h
  exact ⟨K, hK, exteriorTrajectory g φ, fun t => storedRemainder (timeRemainder g φ t),
    fun t => timeRemainder g φ t 0, μ, hY, fun t ht w hw => (hsum t ht w hw).2, hend, h0, hweak, hflow⟩

end Springer
