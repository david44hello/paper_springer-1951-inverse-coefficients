/-
The remaining facts on the circular-arc maps: all coefficients and the two critical points on the unit circle.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.ArcFamily

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric
open scoped Topology
namespace Springer

/-- Every coefficient of the map with parameter `κ`: `b_k = -(1 - κ^2) κ^(k-1)` for `k ≥ 1`. -/
theorem arcFamily_forward {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) (n : ℕ) :
    forwardCoeff (arcFamily κ) (n+1) = -(1-(κ:ℂ)^2)*(κ:ℂ)^n := by
  let R : ℂ → ℂ := fun t => (1-(κ:ℂ)*t)⁻¹
  have hR : AnalyticAt ℂ R 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
  have rec0 : ∀ k, taylorCoeff R k = (κ:ℂ)^k := by
    have e : R =ᶠ[𝓝 (0:ℂ)] fun t => 1 + (κ:ℂ)*(t^1*R t) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
      have ht1 : ‖t‖<1 := by simpa using ht
      have hd : 1-(κ:ℂ)*t ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        have hn := congrArg norm h
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at hn
        nlinarith [mul_le_mul_of_nonneg_left ht1.le h0.le]
      simp only [R, pow_one]
      field_simp
      ring
    have h1R : AnalyticAt ℂ (fun t : ℂ => t^1*R t) 0 := (analyticAt_id.pow 1).mul hR
    have step : ∀ k, taylorCoeff R k = taylorCoeff (fun _ : ℂ => (1:ℂ)) k
        + (κ:ℂ) * (if 1 ≤ k then taylorCoeff R (k-1) else 0) := by
      intro k
      rw [taylorCoeff_congr e, taylorCoeff_add (f := fun _ : ℂ => (1:ℂ)) (g := fun t : ℂ => (κ:ℂ)*(t^1*R t))
        analyticAt_const (analyticAt_const.mul h1R), taylorCoeff_const_mul, taylorCoeff_shift hR 1 k]
    have one : ∀ k, taylorCoeff (fun _ : ℂ => (1:ℂ)) k = if k = 0 then 1 else 0 := by
      intro k
      have := taylorCoeff_pow k 0
      simpa using this
    intro k
    induction k with
    | zero => rw [step, one]; simp
    | succ k ih =>
      rw [step, one, if_neg (Nat.succ_ne_zero k), if_pos (by omega : 1 ≤ k+1), zero_add,
        show k+1-1 = k by omega, ih, pow_succ, mul_comm]
  have E : profile (arcFamily κ) =ᶠ[𝓝 (0:ℂ)] fun t => 1 + (-(1-(κ:ℂ)^2))*(t^2*R t) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    have ht1 : ‖t‖<1 := by simpa using ht
    have hp : profile (arcFamily κ) t = 1 - (1-(κ:ℂ)^2)*t^2/(1-κ*t) := by
      by_cases h : t=0
      · simp [h]
      have hd : 1-(κ:ℂ)*t ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        have hn := congrArg norm h
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at hn
        nlinarith [mul_le_mul_of_nonneg_left ht1.le h0.le]
      simp only [profile, if_neg h, arcFamily]
      have e : t⁻¹-(κ:ℂ) = (1-κ*t)/t := by field_simp
      rw [e]
      field_simp
    rw [hp]
    simp only [R]
    ring
  have h2R : AnalyticAt ℂ (fun t : ℂ => t^2*R t) 0 := (analyticAt_id.pow 2).mul hR
  show taylorCoeff (profile (arcFamily κ)) (n+1+1) = _
  rw [taylorCoeff_congr E, taylorCoeff_add (f := fun _ : ℂ => (1:ℂ)) (g := fun t : ℂ => (-(1-(κ:ℂ)^2))*(t^2*R t))
    analyticAt_const (analyticAt_const.mul h2R), taylorCoeff_const_mul, taylorCoeff_shift hR 2,
    if_pos (by omega : 2 ≤ n+1+1), show n+1+1-2 = n by omega, rec0]
  have one : taylorCoeff (fun _ : ℂ => (1:ℂ)) (n+1+1) = 0 := by
    have := taylorCoeff_pow (n+1+1) 0
    simpa using this
  rw [one, zero_add]

/-- The derivative of the map with parameter `κ` vanishes exactly at `κ ± i √(1 - κ^2)`, and both points lie on the
unit circle. -/
theorem arcFamily_critical {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {z : ℂ} (hz : z≠(κ:ℂ)) :
    (deriv (arcFamily κ) z = 0 ↔
      z = κ + Complex.I*(Real.sqrt (1-κ^2)) ∨ z = κ - Complex.I*(Real.sqrt (1-κ^2))) ∧
    (deriv (arcFamily κ) z = 0 → ‖z‖ = 1) := by
  have hs : 0 ≤ 1-κ^2 := by nlinarith
  set r := Real.sqrt (1-κ^2) with hr
  have hr2 : (r:ℂ)^2 = 1-(κ:ℂ)^2 := by exact_mod_cast Real.sq_sqrt hs
  have hd : z-(κ:ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hder : HasDerivAt (arcFamily κ) (1 + (1-(κ:ℂ)^2)/(z-κ)^2) z := by
    have h := (hasDerivAt_const z (1-(κ:ℂ)^2)).div ((hasDerivAt_id z).sub_const (κ:ℂ)) hd
    have h2 := (hasDerivAt_id z).sub h
    have h3 : HasDerivAt (arcFamily κ) (1 - (0*(z-κ) - (1-(κ:ℂ)^2)*1)/(z-κ)^2) z := h2
    convert h3 using 1
    ring
  have key : deriv (arcFamily κ) z = 0 ↔
      z = κ + Complex.I*r ∨ z = κ - Complex.I*r := by
    rw [hder.deriv]
    have e : 1 + (1-(κ:ℂ)^2)/(z-κ)^2 = (z - (κ + Complex.I*r))*(z - (κ - Complex.I*r))/(z-κ)^2 := by
      have hI : Complex.I^2 = -1 := Complex.I_sq
      rw [eq_div_iff (pow_ne_zero 2 hd), add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
      linear_combination (r:ℂ)^2 * hI - hr2
    rw [e, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact or_iff_left (pow_ne_zero 2 hd)
  refine ⟨key, fun h => ?_⟩
  have hsq : ∀ x : ℝ, x = r ∨ x = -r → ‖(κ:ℂ) + Complex.I*x‖ = 1 := by
    intro x hx
    have hx2 : x^2 = 1-κ^2 := by
      rcases hx with rfl | rfl
      · exact Real.sq_sqrt hs
      · rw [neg_sq]; exact Real.sq_sqrt hs
    have h2 : ‖(κ:ℂ) + Complex.I*x‖^2 = 1 := by
      rw [Complex.sq_norm, mul_comm, Complex.normSq_add_mul_I, hx2]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  rcases key.mp h with e | e
  · rw [e]; exact hsq r (Or.inl rfl)
  · rw [e, show (κ:ℂ) - Complex.I*r = κ + Complex.I*((-r : ℝ):ℂ) by push_cast; ring]
    exact hsq (-r) (Or.inr rfl)

end Springer
