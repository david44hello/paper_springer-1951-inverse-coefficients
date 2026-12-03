module

public import Springer.Coefficients

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Finset
open scoped Topology
namespace Springer

/-- A function analytic in the unit disk is the sum of its Taylor series there. -/
theorem taylor_hasSum_disc {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => taylorCoeff f n * t ^ n) (f t) := by
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.differentiableOn
  have hz : t ∈ Metric.ball (0:ℂ) 1 := by simpa using ht
  have H := Complex.hasSum_taylorSeries_on_ball hd hz
  refine H.congr_fun (fun n => ?_)
  simp only [sub_zero, smul_eq_mul, taylorCoeff]
  ring

/-- The constant Laurent coefficient of a map in the class vanishes. -/
theorem forwardCoeff_zero_eq {g : ℂ → ℂ} (hg : Sigma g) : forwardCoeff g 0 = 0 := by
  simp [forwardCoeff, taylorCoeff, iteratedDeriv_one, hg.centered]

/-- The Laurent expansion of an exterior map outside the unit circle. -/
theorem exterior_laurent_hasSum {g : ℂ → ℂ} (hg : Sigma g) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ => forwardCoeff g k * z⁻¹ ^ k) (g z - z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have ht : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have ht0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have H := (hasSum_nat_add_iff' 1).mpr (taylor_hasSum_disc hg.regular ht)
  simp only [Finset.sum_range_one, pow_zero, mul_one, taylorCoeff_zero, profile_zero] at H
  have K := H.mul_left z
  have hv : z * (profile g z⁻¹ - 1) = g z - z := by
    rw [profile, ite_eq_right ht0, inv_inv]
    field_simp
  rw [hv] at K
  refine K.congr_fun (fun k => ?_)
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  rw [forwardCoeff, pow_succ]
  linear_combination (-(taylorCoeff (profile g) (k+1) * z⁻¹ ^ k)) * hzz

/-- The Laurent coefficients are absolutely summable on every larger circle. -/
theorem summable_norm_forwardCoeff {g : ℂ → ℂ} (hg : Sigma g) {r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ => ‖forwardCoeff g k‖ * r⁻¹ ^ k) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hn : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have H := (exterior_laurent_hasSum hg (z := (r:ℂ)) (by rw [hn]; exact hr)).summable.norm
  refine H.congr (fun k => ?_)
  rw [norm_mul, norm_pow, norm_inv, hn]

/-- Beyond the term in `1/z` the map is `O(1/|z|^2)`, uniformly outside any larger circle. -/
theorem exterior_tail_bound {g : ℂ → ℂ} (hg : Sigma g) {r : ℝ} (hr : 1 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖g z - z - forwardCoeff g 1 / z‖ ≤ M / ‖z‖ ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : Summable (fun k : ℕ => ‖forwardCoeff g (k+2)‖ * r⁻¹ ^ k) := by
    have H := (summable_nat_add_iff 2).mpr (summable_norm_forwardCoeff hg hr)
    refine (H.mul_left (r^2)).congr (fun k => ?_)
    rw [pow_add, inv_pow r 2]
    field_simp
  refine ⟨∑' k : ℕ, ‖forwardCoeff g (k+2)‖ * r⁻¹ ^ k, tsum_nonneg (fun k => by positivity), ?_⟩
  intro z hz
  have hz1 : 1 < ‖z‖ := lt_of_lt_of_le hr hz
  have hzn : 0 < ‖z‖ := zero_lt_one.trans hz1
  have T := (hasSum_nat_add_iff' 2).mpr (exterior_laurent_hasSum hg hz1)
  have e : g z - z - ∑ i ∈ range 2, forwardCoeff g i * z⁻¹ ^ i = g z - z - forwardCoeff g 1 / z := by
    simp [Finset.sum_range_succ, forwardCoeff_zero_eq hg, div_eq_mul_inv]
  rw [e] at T
  have hb (k : ℕ) : ‖forwardCoeff g (k+2) * z⁻¹ ^ (k+2)‖ ≤
      (‖forwardCoeff g (k+2)‖ * r⁻¹ ^ k) / ‖z‖ ^ 2 := by
    rw [norm_mul, norm_pow, norm_inv, pow_add, div_eq_mul_inv, ← inv_pow ‖z‖ 2, ← mul_assoc]
    have hle : ‖z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hz
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hle k) (norm_nonneg _)) (by positivity)
  rw [← T.tsum_eq, ← tsum_div_const]
  exact (norm_tsum_le_tsum_norm T.summable.norm).trans
    (T.summable.norm.tsum_le_tsum hb (hs.div_const _))

/-- The derivative of an exterior map, written in the reciprocal coordinate `t = 1/z`. -/
def areaDerivative (g : ℂ → ℂ) (t : ℂ) : ℂ := profile g t - t * deriv (profile g) t

theorem areaDerivative_analytic {g : ℂ → ℂ} (hg : Sigma g) :
    AnalyticOnNhd ℂ (areaDerivative g) disc :=
  fun t ht => (hg.regular t ht).sub (analyticAt_id.mul (hg.regular t ht).deriv)

theorem exterior_hasDerivAt {g : ℂ → ℂ} (hg : Sigma g) {z : ℂ} (hz : 1 < ‖z‖) :
    HasDerivAt g (areaDerivative g z⁻¹) z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have ht : z⁻¹ ∈ disc := by
    change z⁻¹ ∈ Metric.ball (0:ℂ) 1
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hP := (hg.regular _ ht).differentiableAt.hasDerivAt
  have H := (hasDerivAt_id z).mul (hP.comp z (hasDerivAt_inv hz0))
  have he : g =ᶠ[𝓝 z] fun w => w * profile g w⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w (hw : w ≠ 0)
    rw [profile, ite_eq_right (inv_ne_zero hw), inv_inv]
    field_simp
  refine (H.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [areaDerivative, id_eq, Function.comp_apply]
  field_simp
  ring

/-- Coefficient `n` of the derivative is `(1 - n)` times coefficient `n` of the profile. -/
theorem taylorCoeff_areaDerivative {g : ℂ → ℂ} (hg : Sigma g) (n : ℕ) :
    taylorCoeff (areaDerivative g) n = (1 - (n:ℂ)) * taylorCoeff (profile g) n := by
  have h0 : (0:ℂ) ∈ disc := by simp [disc]
  have hP := hg.regular _ h0
  have hE : AnalyticAt ℂ (fun t => t * deriv (profile g) t) 0 := analyticAt_id.mul hP.deriv
  change taylorCoeff (fun t => profile g t - t * deriv (profile g) t) n = _
  rw [taylorCoeff_sub hP hE, taylorCoeff_euler hP]
  ring

end Springer
