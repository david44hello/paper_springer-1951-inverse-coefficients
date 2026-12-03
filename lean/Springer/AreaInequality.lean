/-
The upper bound for that weighted area: the image of an annulus lies in a star region swept by the image of the
outer circle.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaPrinciple

set_option backward.proofsInPublic true
@[expose] public section

/-!
The upper half of the area inequality: the image of an annulus lies in the region swept by the segments
from `0` to the image of the outer circle, and the weighted area of that region is a Fourier sum.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer

/-- The determinant of the real-linear map `h ↦ h.re a + h.im b`. -/
theorem det_re_im (a b : ℂ) :
    (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b : ℂ →L[ℝ] ℂ).det = (conj a * b).im := by
  change LinearMap.det ((Complex.reCLM.smulRight a + Complex.imCLM.smulRight b : ℂ →L[ℝ] ℂ)
    : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, Complex.mul_im]
  ring

section Outer

variable {g : ℂ → ℂ}

/-- `g(z) = z + E(1/z)` with `E` analytic in the disk and `E(0) = 0`. -/
def outerRemainder (g : ℂ → ℂ) : ℂ → ℂ := dslope (profile g) 0

theorem isOpen_disc' : IsOpen disc := Metric.isOpen_ball

theorem outerRemainder_analytic (hg : Sigma g) : AnalyticOnNhd ℂ (outerRemainder g) disc := by
  have h0 : disc ∈ 𝓝 (0:ℂ) := isOpen_disc'.mem_nhds (mem_disc_of_norm_lt (by simp))
  exact ((Complex.differentiableOn_dslope h0).mpr hg.regular.differentiableOn).analyticOnNhd isOpen_disc'

theorem outer_eq {z : ℂ} (hz : 1 < ‖z‖) : g z = z + outerRemainder g z⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hi : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have : outerRemainder g z⁻¹ = g z - z := by
    rw [outerRemainder, dslope_of_ne _ hi, slope_def_field, profile_zero]
    simp only [profile, ite_eq_right hi, inv_inv, sub_zero]
    field_simp
  rw [this]
  ring

theorem isOpen_image_annulus (hg : Sigma g) {A : Set ℂ} (hA : IsOpen A) (hAe : A ⊆ exterior) :
    IsOpen (g '' A) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  rcases (hg.analytic z (hAe hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ x in 𝓝[≠] z, g x = g z ∧ x ∈ exterior :=
      (h.and (isOpen_exterior.eventually_mem (hAe hz))).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, ⟨hx, hxe⟩, hne⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hne (hg.univalent hxe (hAe hz) hx)
  · exact h (image_mem_map (hA.mem_nhds hz))

/-- The facts on a large circle that the upper bound uses. -/
structure GoodRadius (g : ℂ → ℂ) (R : ℝ) : Prop where
  one_lt : 1 < R
  small : ∀ θ : ℝ, ‖outerRemainder g (((R:ℂ) * Complex.exp (θ * I))⁻¹)‖ ≤ R / 2
  turning : ∀ θ : ℝ, 0 < (conj (g ((R:ℂ) * Complex.exp (θ * I)))
    * (deriv g ((R:ℂ) * Complex.exp (θ * I)) * ((R:ℂ) * Complex.exp (θ * I) * I))).im

theorem norm_circle {R : ℝ} (hR : 0 < R) (θ : ℝ) : ‖(R:ℂ) * Complex.exp (θ * I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]

theorem eventually_goodRadius (hg : Sigma g) : ∀ᶠ R : ℝ in atTop, GoodRadius g R := by
  set E := outerRemainder g with hE
  have hEa := outerRemainder_analytic hg
  have hball : Metric.closedBall (0:ℂ) (1/2) ⊆ disc := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    exact mem_disc_of_norm_lt (by linarith)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    (hEa.continuousOn.mono hball)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    (hEa.deriv.continuousOn.mono hball)
  have h0 : (0:ℂ) ∈ Metric.closedBall (0:ℂ) (1/2) := Metric.mem_closedBall_self (by norm_num)
  have p1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 h0)
  have p2 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 h0)
  filter_upwards [eventually_ge_atTop (2 + 2 * M1 + M2 + M1 * M2)] with R hR
  have p3 : 0 ≤ M1 * M2 := mul_nonneg p1 p2
  have hR1 : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have mem : ∀ θ : ℝ, ((R:ℂ) * Complex.exp (θ * I))⁻¹ ∈ Metric.closedBall (0:ℂ) (1/2) := by
    intro θ
    rw [mem_closedBall_zero_iff, norm_inv, norm_circle hR0, one_div]
    exact inv_anti₀ two_pos (by linarith)
  refine ⟨hR1, fun θ => (hM1 _ (mem θ)).trans (by linarith), fun θ => ?_⟩
  set z : ℂ := (R:ℂ) * Complex.exp (θ * I) with hz
  have hzn : ‖z‖ = R := norm_circle hR0 θ
  have hz1 : 1 < ‖z‖ := by rw [hzn]; exact hR1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  set e := E z⁻¹ with he
  set e' := deriv E z⁻¹ with he'
  have hd : deriv g z = 1 - e' / z ^ 2 := by
    have hzi : z⁻¹ ∈ disc := hball (mem θ)
    have h1 : HasDerivAt (fun x => x + E x⁻¹) (1 + e' * (-(z ^ 2)⁻¹)) z :=
      (hasDerivAt_id z).add ((hEa _ hzi).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz0))
    have heq : g =ᶠ[𝓝 z] fun x => x + E x⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_exterior.mem_nhds hz1) fun x hx => outer_eq hx
    rw [(h1.congr_of_eventuallyEq heq).deriv]
    ring
  have hg' : g z = z + e := outer_eq hz1
  have hexpr : (conj (g z) * (deriv g z * (z * I))).im
      = R ^ 2 + (conj e * z - conj z * (e' / z) - conj e * (e' / z)).re := by
    have h1 : conj (g z) * (deriv g z * (z * I))
        = (conj z * z + (conj e * z - conj z * (e' / z) - conj e * (e' / z))) * I := by
      rw [hg', hd, map_add]
      field_simp
      ring
    rw [h1, Complex.mul_I_im, Complex.add_re, Complex.conj_mul', hzn]
    norm_cast
  rw [hexpr]
  have n1 : ‖e‖ ≤ M1 := hM1 _ (mem θ)
  have n2 : ‖e'‖ ≤ M2 := hM2 _ (mem θ)
  have n3 : ‖e' / z‖ ≤ M2 / R := by
    rw [norm_div, hzn]
    gcongr
  have n4 : M2 / R ≤ M2 := div_le_self p2 hR1.le
  have b : ‖conj e * z - conj z * (e' / z) - conj e * (e' / z)‖ ≤ M1 * R + M2 + M1 * M2 := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, RCLike.norm_conj, hzn]
      exact mul_le_mul_of_nonneg_right n1 hR0.le
    · rw [norm_mul, RCLike.norm_conj, hzn]
      refine (mul_le_mul_of_nonneg_left n3 hR0.le).trans_eq ?_
      field_simp
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul n1 (n3.trans n4) (norm_nonneg _) p1
  have l := (abs_le.mp (Complex.abs_re_le_norm
    (conj e * z - conj z * (e' / z) - conj e * (e' / z)))).1
  have big : M1 * R + M2 + M1 * M2 < R ^ 2 := by
    have h1 : 1 + M2 + M1 * M2 < R - M1 := by linarith
    have h2 : R - M1 ≤ R * (R - M1) := le_mul_of_one_le_left (by linarith) hR1.le
    nlinarith
  linarith

variable {R : ℝ}

/-- The image of the circle of radius `R`. -/
def outerCurve (g : ℂ → ℂ) (R θ : ℝ) : ℂ := g ((R:ℂ) * Complex.exp (θ * I))

def outerVelocity (g : ℂ → ℂ) (R θ : ℝ) : ℂ :=
  deriv g ((R:ℂ) * Complex.exp (θ * I)) * ((R:ℂ) * Complex.exp (θ * I) * I)

theorem circle_hasDerivAt (R θ : ℝ) :
    HasDerivAt (fun x : ℝ => (R:ℂ) * Complex.exp (x * I)) ((R:ℂ) * Complex.exp (θ * I) * I) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (x:ℂ) * I) I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const I
  have := h1.cexp.const_mul (R:ℂ)
  simpa only [mul_assoc] using this

theorem outerCurve_hasDerivAt (hg : Sigma g) (hR : 1 < R) (θ : ℝ) :
    HasDerivAt (outerCurve g R) (outerVelocity g R θ) θ := by
  have hm : (R:ℂ) * Complex.exp (θ * I) ∈ exterior := by
    change 1 < ‖(R:ℂ) * Complex.exp (θ * I)‖
    rwa [norm_circle (zero_lt_one.trans hR)]
  exact (hg.analytic _ hm).differentiableAt.hasDerivAt.comp θ (circle_hasDerivAt R θ)

theorem outerVelocity_continuous (hg : Sigma g) (hR : 1 < R) : Continuous (outerVelocity g R) := by
  have hm : ∀ θ : ℝ, (R:ℂ) * Complex.exp (θ * I) ∈ exterior := fun θ => by
    change 1 < ‖(R:ℂ) * Complex.exp (θ * I)‖
    rwa [norm_circle (zero_lt_one.trans hR)]
  have hc : Continuous fun θ : ℝ => (R:ℂ) * Complex.exp (θ * I) := by fun_prop
  exact (hg.analytic.deriv.continuousOn.comp_continuous hc hm).mul (hc.mul continuous_const)

theorem outerCurve_periodic (R θ : ℝ) : outerCurve g R (θ + 2 * π) = outerCurve g R θ := by
  unfold outerCurve
  congr 2
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The argument of the curve, chosen continuously. -/
def outerArg (g : ℂ → ℂ) (R θ : ℝ) : ℝ :=
  θ + (Complex.log (1 + outerRemainder g (((R:ℂ) * Complex.exp (θ * I))⁻¹)
    * (((R:ℂ) * Complex.exp (θ * I))⁻¹))).im

theorem outer_factor (h : GoodRadius g R) (θ : ℝ) :
    outerCurve g R θ = (R:ℂ) * Complex.exp (θ * I)
        * (1 + outerRemainder g (((R:ℂ) * Complex.exp (θ * I))⁻¹) * (((R:ℂ) * Complex.exp (θ * I))⁻¹))
      ∧ 0 < (1 + outerRemainder g (((R:ℂ) * Complex.exp (θ * I))⁻¹)
          * (((R:ℂ) * Complex.exp (θ * I))⁻¹)).re
      ∧ R / 2 ≤ ‖outerCurve g R θ‖ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set z : ℂ := (R:ℂ) * Complex.exp (θ * I) with hz
  have hzn : ‖z‖ = R := norm_circle hR0 θ
  have hz1 : 1 < ‖z‖ := by rw [hzn]; exact h.one_lt
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  set e := outerRemainder g z⁻¹ with he
  have hg' : outerCurve g R θ = z + e := outer_eq hz1
  have small : ‖e‖ ≤ R / 2 := h.small θ
  have hw : ‖e * z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_inv, hzn, ← div_eq_mul_inv, div_le_iff₀ hR0]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hg']
    field_simp
  · rw [Complex.add_re, Complex.one_re]
    have := (abs_le.mp ((Complex.abs_re_le_norm (e * z⁻¹)).trans hw)).1
    linarith
  · rw [hg']
    have := norm_sub_norm_le z (-e)
    rw [sub_neg_eq_add, norm_neg, hzn] at this
    linarith

theorem outer_polar (h : GoodRadius g R) (θ : ℝ) :
    outerCurve g R θ = (‖outerCurve g R θ‖ : ℂ) * Complex.exp ((outerArg g R θ : ℂ) * I) := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  obtain ⟨hf, hre, _⟩ := outer_factor h θ
  set w : ℂ := outerRemainder g (((R:ℂ) * Complex.exp (θ * I))⁻¹)
    * (((R:ℂ) * Complex.exp (θ * I))⁻¹) with hw
  have hne : (1:ℂ) + w ≠ 0 := fun e => by
    rw [e, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have h1 : (1:ℂ) + w = (‖1 + w‖ : ℂ) * Complex.exp (((Complex.log (1 + w)).im : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 + w)]
    rw [Complex.log_im]
  have hn : ‖outerCurve g R θ‖ = R * ‖1 + w‖ := by
    rw [hf, norm_mul, norm_circle hR0]
  rw [hn]
  conv_lhs => rw [hf, h1]
  have : outerArg g R θ = θ + (Complex.log (1 + w)).im := rfl
  rw [this]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem outerArg_hasDerivAt (hg : Sigma g) (h : GoodRadius g R) (θ : ℝ) :
    HasDerivAt (outerArg g R) (outerVelocity g R θ / outerCurve g R θ).im θ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set w : ℝ → ℂ := fun x => outerCurve g R x / ((R:ℂ) * Complex.exp (x * I)) - 1 with hw
  have hne : ∀ x : ℝ, (R:ℂ) * Complex.exp (x * I) ≠ 0 := fun x =>
    mul_ne_zero (by exact_mod_cast hR0.ne') (Complex.exp_ne_zero _)
  have hww : ∀ x : ℝ, outerRemainder g (((R:ℂ) * Complex.exp (x * I))⁻¹)
      * (((R:ℂ) * Complex.exp (x * I))⁻¹) = w x := by
    intro x
    have := (outer_factor h x).1
    simp only [hw]
    rw [this, mul_div_cancel_left₀ _ (hne x), add_sub_cancel_left]
  have hre : 0 < (1 + w θ).re := by
    rw [← hww]
    exact (outer_factor h θ).2.1
  have hγ0 : outerCurve g R θ ≠ 0 := by
    have := (outer_factor h θ).2.2
    exact norm_pos_iff.mp (by linarith)
  have dw : HasDerivAt (fun x => 1 + w x)
      ((outerVelocity g R θ - outerCurve g R θ * I) / ((R:ℂ) * Complex.exp (θ * I))) θ := by
    have d := (((outerCurve_hasDerivAt hg h.one_lt θ).div (circle_hasDerivAt R θ) (hne θ)).sub_const
      1).const_add 1
    refine d.congr_deriv ?_
    have := hne θ
    field_simp
  have dl := dw.clog_real (Or.inl hre)
  have di : HasDerivAt (fun x => (Complex.log (1 + w x)).im)
      (outerVelocity g R θ / outerCurve g R θ - I).im θ := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ dl
    refine this.congr_deriv ?_
    change ((_ / ((R:ℂ) * Complex.exp (θ * I))) / (1 + w θ)).im = _
    congr 1
    have e : 1 + w θ = outerCurve g R θ / ((R:ℂ) * Complex.exp (θ * I)) := by
      simp only [hw]
      ring
    have := hne θ
    rw [e]
    field_simp
    have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    exact mul_div_cancel_right₀ _ hRc
  have := (hasDerivAt_id θ).add di
  have hfun : outerArg g R = fun x => x + (Complex.log (1 + w x)).im := by
    funext x
    simp only [outerArg, hww]
  rw [hfun]
  refine this.congr_deriv ?_
  rw [Complex.sub_im, Complex.I_im]
  ring

theorem outerArg_strictMono (hg : Sigma g) (h : GoodRadius g R) : StrictMono (outerArg g R) := by
  refine strictMono_of_deriv_pos fun θ => ?_
  rw [(outerArg_hasDerivAt hg h θ).deriv, Complex.div_im]
  have hγ0 : outerCurve g R θ ≠ 0 := by
    have := (outer_factor h θ).2.2
    have hR0 : 0 < R := zero_lt_one.trans h.one_lt
    exact norm_pos_iff.mp (by linarith)
  have hn := Complex.normSq_pos.mpr hγ0
  have ht : 0 < (conj (outerCurve g R θ) * outerVelocity g R θ).im := h.turning θ
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at ht
  rw [div_sub_div_same]
  refine div_pos ?_ hn
  linarith

theorem outerArg_add (R θ : ℝ) : outerArg g R (θ + 2 * π) = outerArg g R θ + 2 * π := by
  have e : (R:ℂ) * Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = (R:ℂ) * Complex.exp (θ * I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold outerArg
  rw [e]
  ring

/-- Every non-zero number is a positive multiple of a point of the curve. -/
theorem outer_ray (hg : Sigma g) (h : GoodRadius g R) {w : ℂ} (hw : w ≠ 0) :
    ∃ θ ∈ Ioc (-π) π, w = ((‖w‖ / ‖outerCurve g R θ‖ : ℝ) : ℂ) * outerCurve g R θ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set φ := outerArg g R with hφ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun θ => (outerArg_hasDerivAt hg h θ).continuousAt
  have h2 : φ π = φ (-π) + 2 * π := by
    have := outerArg_add (g := g) R (-π)
    rwa [show -π + 2 * π = π by ring] at this
  set α := toIocMod Real.two_pi_pos (φ (-π)) w.arg with hα
  have hmem : α ∈ Ioc (φ (-π)) (φ π) := by
    rw [h2]
    exact toIocMod_mem_Ioc _ _ _
  obtain ⟨θ, hθ, hθα⟩ := intermediate_value_Ioc (by linarith [Real.pi_pos]) hc.continuousOn hmem
  refine ⟨θ, hθ, ?_⟩
  have hn : ‖outerCurve g R θ‖ ≠ 0 := by
    have := (outer_factor h θ).2.2
    intro e
    linarith
  have hexp : Complex.exp ((φ θ : ℂ) * I) = Complex.exp ((w.arg : ℂ) * I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIocDiv Real.two_pi_pos (φ (-π)) w.arg, ?_⟩
    have e : φ θ = w.arg - toIocDiv Real.two_pi_pos (φ (-π)) w.arg • (2 * π) := by
      rw [hθα, hα, ← self_sub_toIocDiv_zsmul]
    rw [e, zsmul_eq_mul]
    push_cast
    ring
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  conv_rhs => arg 2; rw [outer_polar h θ]
  rw [← hexp]
  have hnc : (‖outerCurve g R θ‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hnc]

/-- The map whose image is the swept region. -/
def sweep (g : ℂ → ℂ) (R : ℝ) (p : ℂ) : ℂ := (p.re : ℂ) * outerCurve g R p.im

def sweepDomain : Set ℂ := {p | p.re ∈ Ioc (0:ℝ) 1 ∧ p.im ∈ Ioc (-π) π}

def swept (g : ℂ → ℂ) (R : ℝ) : Set ℂ := insert 0 (sweep g R '' sweepDomain)

theorem small_mem_swept (hg : Sigma g) (h : GoodRadius g R) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    w ∈ swept g R := by
  by_cases h0 : w = 0
  · exact h0 ▸ mem_insert _ _
  obtain ⟨θ, hθ, e⟩ := outer_ray hg h h0
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  have hn : 0 < ‖outerCurve g R θ‖ := by
    have := (outer_factor h θ).2.2
    linarith
  set x : ℝ := ‖w‖ / ‖outerCurve g R θ‖ with hx
  refine mem_insert_of_mem _ ⟨(x:ℂ) + (θ:ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : ((x:ℂ) + (θ:ℂ) * I).re = x := by simp
    rw [this]
    refine ⟨div_pos (norm_pos_iff.mpr h0) hn, (div_le_one hn).mpr ?_⟩
    exact hw.trans (outer_factor h θ).2.2
  · have : ((x:ℂ) + (θ:ℂ) * I).im = θ := by simp
    rwa [this]
  · have h1 : ((x:ℂ) + (θ:ℂ) * I).re = x := by simp
    have h2 : ((x:ℂ) + (θ:ℂ) * I).im = θ := by simp
    rw [sweep, h1, h2]
    exact e.symm

theorem swept_star {w : ℂ} {s : ℝ} (hs : 1 ≤ s) (h : (s:ℂ) * w ∈ swept g R) : w ∈ swept g R := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  rcases h with h | ⟨p, ⟨hp1, hp2⟩, e⟩
  · exact (mul_eq_zero.mp h).resolve_left hsc ▸ mem_insert _ _
  refine mem_insert_of_mem _ ⟨((p.re / s : ℝ) : ℂ) + (p.im:ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : (((p.re / s : ℝ) : ℂ) + (p.im:ℂ) * I).re = p.re / s := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [this]
    exact ⟨div_pos hp1.1 hs0, (div_le_one hs0).mpr (hp1.2.trans hs)⟩
  · have : (((p.re / s : ℝ) : ℂ) + (p.im:ℂ) * I).im = p.im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rwa [this]
  · have h1 : (((p.re / s : ℝ) : ℂ) + (p.im:ℂ) * I).re = p.re / s := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have h2 : (((p.re / s : ℝ) : ℂ) + (p.im:ℂ) * I).im = p.im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [sweep, h1, h2]
    unfold sweep at e
    push_cast
    field_simp
    rw [e]

theorem circle_mem_swept (h : GoodRadius g R) {z : ℂ} (hz : ‖z‖ = R) : g z ∈ swept g R := by
  refine mem_insert_of_mem _ ⟨1 + (z.arg:ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : (1 + (z.arg:ℂ) * I).re = 1 := by simp
    rw [this]
    exact ⟨one_pos, le_rfl⟩
  · have : (1 + (z.arg:ℂ) * I).im = z.arg := by simp
    rw [this]
    exact Complex.arg_mem_Ioc z
  · have h1 : (1 + (z.arg:ℂ) * I).re = 1 := by simp
    have h2 : (1 + (z.arg:ℂ) * I).im = z.arg := by simp
    rw [sweep, h1, h2, Complex.ofReal_one, one_mul, outerCurve, ← hz, Complex.norm_mul_exp_arg_mul_I]

/-- The image of the annulus lies in the swept region. -/
theorem annulus_subset_swept (hg : Sigma g) (h : GoodRadius g R) {r : ℝ} (hr : 1 < r)
    (hbig : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ R / 2) :
    g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ⊆ swept g R := by
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  set K := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} with hK
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hKe : K ⊆ exterior := fun z hz => hr.trans_le hz.1
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact hz.2
  have hKi : IsCompact (g '' K) :=
    hKc.image_of_continuousOn (hg.analytic.continuousOn.mono hKe)
  have hAK : g '' A ⊆ g '' K := image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩
  rintro w ⟨z, hz, rfl⟩
  by_contra hw
  have hw0 : g z ≠ 0 := fun e => hw (e ▸ mem_insert _ _)
  set T : Set ℝ := Ici 1 ∩ (fun s : ℝ => (s:ℂ) * g z) ⁻¹' (g '' A)ᶜ with hT
  have hTc : IsClosed T := isClosed_Ici.inter
    ((isOpen_image_annulus hg hAo hAe).isClosed_compl.preimage (by fun_prop))
  have hTne : T.Nonempty := by
    obtain ⟨B, hB⟩ := hKi.isBounded.exists_norm_le
    have hpos : 0 < ‖g z‖ := norm_pos_iff.mpr hw0
    refine ⟨max 1 ((B + 1) / ‖g z‖), Set.mem_Ici.mpr (le_max_left _ _), fun hmem => ?_⟩
    have h1 := hB _ (hAK hmem)
    have h2 : (B + 1) / ‖g z‖ ≤ max 1 ((B + 1) / ‖g z‖) := le_max_right _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (zero_le_one.trans (le_max_left _ _))] at h1
    rw [div_le_iff₀ hpos] at h2
    linarith
  have hTb : BddBelow T := ⟨1, fun s hs => hs.1⟩
  set s0 := sInf T with hs0
  have hmem : s0 ∈ T := hTc.csInf_mem hTne hTb
  have h1T : (1:ℝ) ∉ T := fun h1 => h1.2 (by
    change ((1:ℝ):ℂ) * g z ∈ g '' A
    rw [Complex.ofReal_one, one_mul]
    exact ⟨z, hz, rfl⟩)
  have hs1 : 1 < s0 := lt_of_le_of_ne hmem.1 fun e => h1T (e ▸ hmem)
  have hbelow : ∀ s ∈ Ico 1 s0, (s:ℂ) * g z ∈ g '' A := by
    intro s hs
    by_contra hn
    have : s0 ≤ s := csInf_le hTb ⟨hs.1, hn⟩
    exact absurd hs.2 (not_lt.mpr this)
  have hclos : (s0:ℂ) * g z ∈ closure (g '' A) := by
    have hcl : s0 ∈ closure (Ico 1 s0) := by
      rw [closure_Ico hs1.ne]
      exact right_mem_Icc.mpr hs1.le
    exact map_mem_closure (f := fun s : ℝ => (s:ℂ) * g z) (by fun_prop) hcl hbelow
  obtain ⟨z0, hz0, e⟩ := closure_minimal hAK hKi.isClosed hclos
  have hnA : z0 ∉ A := fun hmemA => hmem.2 ⟨z0, hmemA, e⟩
  have hnot : (s0:ℂ) * g z ∉ swept g R := fun hc => hw (swept_star hs1.le hc)
  apply hnot
  rw [← e]
  rcases hz0.1.eq_or_lt with h1 | h1
  · exact small_mem_swept hg h (hbig z0 h1.symm)
  rcases hz0.2.eq_or_lt with h2 | h2
  · exact circle_mem_swept h h2
  exact (hnA ⟨h1, h2⟩).elim

theorem sweep_injOn (hg : Sigma g) (h : GoodRadius g R) : InjOn (sweep g R) sweepDomain := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ e
  have npos : ∀ θ : ℝ, 0 < ‖outerCurve g R θ‖ := fun θ => by
    have := (outer_factor h θ).2.2
    linarith
  have hm := outerArg_strictMono hg h
  have e' : ((p.re * ‖outerCurve g R p.im‖ : ℝ) : ℂ) * Complex.exp ((outerArg g R p.im : ℂ) * I)
      = ((q.re * ‖outerCurve g R q.im‖ : ℝ) : ℂ) * Complex.exp ((outerArg g R q.im : ℂ) * I) := by
    unfold sweep at e
    rw [outer_polar h p.im, outer_polar h q.im] at e
    push_cast
    simpa only [mul_assoc] using e
  have hnorm := congrArg (‖·‖) e'
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  rw [Real.norm_of_nonneg hp1.1.le, Real.norm_of_nonneg hq1.1.le, norm_norm, norm_norm] at hnorm
  have hne : ((q.re * ‖outerCurve g R q.im‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hq1.1 (npos q.im)).ne'
  rw [hnorm] at e'
  have hexp := mul_left_cancel₀ hne e'
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk' : outerArg g R p.im = outerArg g R q.im + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.add_im] using this
  have h2 : outerArg g R π = outerArg g R (-π) + 2 * π := by
    have := outerArg_add (g := g) R (-π)
    rwa [show -π + 2 * π = π by ring] at this
  have range : ∀ θ ∈ Ioc (-π) π, outerArg g R θ ∈ Ioc (outerArg g R (-π)) (outerArg g R π) :=
    fun θ hθ => ⟨hm hθ.1, hm.monotone hθ.2⟩
  have r1 := range _ hp2
  have r2 := range _ hq2
  have hk0 : k = 0 := by
    have hpi := Real.two_pi_pos
    have a : (k:ℝ) * (2 * π) < 1 * (2 * π) := by linarith [r1.2, r2.1]
    have b : (-1) * (2 * π) < (k:ℝ) * (2 * π) := by linarith [r1.1, r2.2]
    have a' : (k:ℝ) < 1 := lt_of_mul_lt_mul_right a hpi.le
    have b' : (-1:ℝ) < k := lt_of_mul_lt_mul_right b hpi.le
    have a'' : k < 1 := by exact_mod_cast a'
    have b'' : -1 < k := by exact_mod_cast b'
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk'
  have him : p.im = q.im := hm.injective hk'
  have hre : p.re = q.re := by
    rw [him] at hnorm
    exact mul_right_cancel₀ (npos q.im).ne' hnorm
  exact Complex.ext hre him

/-- The weighted area of the swept region, from above by the boundary integral. -/
theorem weighted_swept_le (hg : Sigma g) (h : GoodRadius g R) (P : ℂ[X]) :
    ∫⁻ w in swept g R, ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2)
      ≤ ENNReal.ofReal (∫ θ in (-π)..π,
          (∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * outerCurve g R θ)‖ ^ 2)
            * (conj (outerCurve g R θ) * outerVelocity g R θ).im) := by
  set γ := outerCurve g R with hγ
  set J : ℝ → ℝ := fun θ => (conj (γ θ) * outerVelocity g R θ).im with hJ
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun θ =>
    (outerCurve_hasDerivAt hg h.one_lt θ).continuousAt
  have hJc : Continuous J := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hγc).mul (outerVelocity_continuous hg h.one_lt))
  have hJ0 : ∀ θ, 0 < J θ := fun θ => h.turning θ
  have hSm : MeasurableSet sweepDomain :=
    (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioc)
  set D : ℂ → (ℂ →L[ℝ] ℂ) := fun p => Complex.reCLM.smulRight (γ p.im)
    + Complex.imCLM.smulRight ((p.re:ℂ) * outerVelocity g R p.im) with hD
  have hDer : ∀ p ∈ sweepDomain, HasFDerivWithinAt (sweep g R) (D p) sweepDomain p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℂ => (q.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) p :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℂ => γ q.im)
        (Complex.imCLM.smulRight (outerVelocity g R p.im)) p := by
      have := (outerCurve_hasDerivAt hg h.one_lt p.im).hasFDerivAt.comp p Complex.imCLM.hasFDerivAt
      refine this.congr_fderiv ?_
      ext1 v
      simp
    refine ((h1.mul h2).congr_fderiv ?_).hasFDerivWithinAt
    ext1 v
    simp [hD, Complex.real_smul]
    ring
  have hdet : ∀ p ∈ sweepDomain, |(D p).det| = p.re * J p.im := by
    intro p hp
    have e : (conj (γ p.im) * ((p.re:ℂ) * outerVelocity g R p.im)).im = p.re * J p.im := by
      rw [hJ, mul_left_comm, Complex.im_ofReal_mul]
    rw [hD, det_re_im, e, abs_of_pos (mul_pos hp.1.1 (hJ0 _))]
  have null : ∫⁻ w in swept g R, ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2)
      ≤ ∫⁻ w in sweep g R '' sweepDomain, ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2) := by
    refine lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl
    have hz : ∀ᵐ w : ℂ, w ≠ 0 := by
      refine (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:ℂ))).mono fun w hw => ?_
      simpa using hw
    refine hz.mono fun w hw hmem => ?_
    exact hmem.resolve_left hw
  refine null.trans (le_of_eq ?_)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hDer (sweep_injOn hg h)]
  set F : ℝ × ℝ → ℝ := fun q => q.1 * J q.2 * ‖P.derivative.eval ((q.1:ℂ) * γ q.2)‖ ^ 2 with hF
  have hFc : Continuous F := by
    have h1 : Continuous fun q : ℝ × ℝ => (q.1:ℂ) * γ q.2 :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (hγc.comp continuous_snd)
    exact (continuous_fst.mul (hJc.comp continuous_snd)).mul
      (((P.derivative.continuous.comp h1).norm).pow 2)
  set T : Set (ℝ × ℝ) := Ioc (0:ℝ) 1 ×ˢ Ioc (-π) π with hT
  have step1 : ∫⁻ p in sweepDomain, ENNReal.ofReal |(D p).det|
        * ENNReal.ofReal (‖P.derivative.eval (sweep g R p)‖ ^ 2)
      = ∫⁻ p in sweepDomain, ENNReal.ofReal (F (Complex.measurableEquivRealProd p)) := by
    refine setLIntegral_congr_fun hSm fun p hp => ?_
    rw [hdet p hp, ← ENNReal.ofReal_mul (mul_pos hp.1.1 (hJ0 _)).le]
    rfl
  have step2 : ∫⁻ p in sweepDomain, ENNReal.ofReal (F (Complex.measurableEquivRealProd p))
      = ∫⁻ q in T, ENNReal.ofReal (F q) :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun q => ENNReal.ofReal (F q)) T
  rw [step1, step2, hT, Measure.volume_eq_prod, setLIntegral_prod_symm (fun q => ENNReal.ofReal (F q))
    (ENNReal.measurable_ofReal.comp hFc.measurable).aemeasurable]
  set G : ℝ → ℝ := fun θ => (∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2) * J θ with hG
  have inner : ∀ θ : ℝ, ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (F (x, θ)) = ENNReal.ofReal (G θ) := by
    intro θ
    have hc : Continuous fun x => F (x, θ) := hFc.comp (Continuous.prodMk_left θ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx =>
        mul_nonneg (mul_nonneg hx.1.le (hJ0 _).le) (sq_nonneg _))),
      ← intervalIntegral.integral_of_le zero_le_one, hG]
    congr 1
    simp only
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hF]
    ring
  simp only [inner]
  have hGc : Continuous G := by
    have hinner : Continuous fun θ => ∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2 := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ x => x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2) ?_ 0 1
      have h1 : Continuous fun q : ℝ × ℝ => (q.2:ℂ) * γ q.1 :=
        (Complex.continuous_ofReal.comp continuous_snd).mul (hγc.comp continuous_fst)
      exact continuous_snd.mul (((P.derivative.continuous.comp h1).norm).pow 2)
    exact hinner.mul hJc
  have hG0 : ∀ θ, 0 ≤ G θ := fun θ => mul_nonneg
    (intervalIntegral.integral_nonneg zero_le_one fun x hx => mul_nonneg hx.1 (sq_nonneg _)) (hJ0 θ).le
  rw [← ofReal_integral_eq_lintegral_ofReal hGc.integrableOn_Ioc (Eventually.of_forall hG0),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

end Outer

end Springer
