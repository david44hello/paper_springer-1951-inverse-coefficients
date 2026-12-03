/-
The lower bound for the weighted area of the image of an annulus under a map of the class.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaPolynomial

set_option backward.proofsInPublic true
@[expose] public section

/-!
The area inequality `Σ k |h_k|² ≤ Σ n |q_n|²` for `P(g(z)) = Q(z) + H(1/z)`: the area of the image of an
annulus, counted with the weight `|P'|²`, is at least the Laurent expression and at most the integral over
the region swept by the segments from `0` to the image of the outer circle.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer

/-- The data of the inequality. -/
structure LaurentSplit (g : ℂ → ℂ) (P Q : ℂ[X]) (H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H disc
  zero : H 0 = 0
  split : ∀ z ∈ exterior, P.eval (g z) = Q.eval z + H z⁻¹

theorem mem_disc_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : w ∈ disc := by
  change w ∈ Metric.ball (0:ℂ) 1
  simpa using hw

theorem isOpen_exterior : IsOpen exterior := isOpen_lt continuous_const continuous_norm

section Lower

variable {g : ℂ → ℂ} {P Q : ℂ[X]} {H : ℂ → ℂ}

/-- The derivative of `P ∘ g` times `z^(1-N)`, as an analytic function of `1/z`. -/
def splitDerivative (Q : ℂ[X]) (H : ℂ → ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  (∑ n ∈ range (N+1), C ((n:ℂ) * Q.coeff n) * X ^ (N - n) : ℂ[X]).eval t
    - t ^ N * (t * deriv H t)

theorem splitDerivative_analytic (hH : AnalyticOnNhd ℂ H disc) (Q : ℂ[X]) (N : ℕ) :
    AnalyticOnNhd ℂ (splitDerivative Q H N) disc := by
  intro t ht
  have h1 : AnalyticAt ℂ (deriv H) t := (hH t ht).deriv
  refine AnalyticAt.sub ?_ ((analyticAt_id.pow N).mul (analyticAt_id.mul h1))
  exact (Polynomial.differentiable _).differentiableOn.analyticAt (s := univ) univ_mem

theorem taylorCoeff_splitDerivative (hH : AnalyticOnNhd ℂ H disc) (Q : ℂ[X]) (N m : ℕ) :
    taylorCoeff (splitDerivative Q H N) m
      = (∑ n ∈ range (N+1), if m = N - n then (n:ℂ) * Q.coeff n else 0)
        - (if N ≤ m then ((m - N : ℕ):ℂ) * taylorCoeff H (m - N) else 0) := by
  have h0 : (0:ℂ) ∈ disc := mem_disc_of_norm_lt (by simp)
  have hd : AnalyticAt ℂ (fun t => t * deriv H t) 0 := analyticAt_id.mul (hH 0 h0).deriv
  have hp : AnalyticAt ℂ (fun t => (∑ n ∈ range (N+1), C ((n:ℂ) * Q.coeff n) * X ^ (N - n) : ℂ[X]).eval t)
      0 := (Polynomial.differentiable _).differentiableOn.analyticAt (s := univ) univ_mem
  have hq : AnalyticAt ℂ (fun t : ℂ => t ^ N * (t * deriv H t)) 0 := (analyticAt_id.pow N).mul hd
  unfold splitDerivative
  rw [taylorCoeff_sub hp hq, taylorCoeff_polynomial,
    taylorCoeff_shift hd, finsetSum_coeff]
  congr 1
  · exact sum_congr rfl fun n _ => by rw [coeff_C_mul_X_pow]
  · split_ifs
    · rw [taylorCoeff_euler (hH 0 h0)]
    · rfl

/-- The weights of the circle of radius `ρ`. -/
theorem sum_taylorCoeff_splitDerivative (hH : AnalyticOnNhd ℂ H disc) (Q : ℂ[X]) {N M : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) :
    ρ ^ (2*N) * ∑ m ∈ range (N + 1 + M), ‖taylorCoeff (splitDerivative Q H N) m‖ ^ 2 * (ρ⁻¹) ^ (2*m)
      = (∑ n ∈ range (N+1), (n:ℝ)^2 * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n))
        + ∑ k ∈ range (M+1), (k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k) := by
  have low : ∀ m ∈ range (N+1), ‖taylorCoeff (splitDerivative Q H N) m‖
      = ((N - m : ℕ):ℝ) * ‖Q.coeff (N - m)‖ := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [taylorCoeff_splitDerivative hH]
    have e1 : (∑ n ∈ range (N+1), if m = N - n then (n:ℂ) * Q.coeff n else 0)
        = ((N - m : ℕ):ℂ) * Q.coeff (N - m) := by
      rw [sum_eq_single (N - m)]
      · rw [ite_eq_left (by omega)]
      · intro n hn hne
        rw [Finset.mem_range] at hn
        rw [ite_eq_right (by omega)]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    have e2 : (if N ≤ m then ((m - N : ℕ):ℂ) * taylorCoeff H (m - N) else 0) = 0 := by
      split_ifs with h
      · have : m - N = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul]
      · rfl
    rw [e1, e2, sub_zero, norm_mul, Complex.norm_natCast]
  have high : ∀ k : ℕ, ‖taylorCoeff (splitDerivative Q H N) (N + (k+1))‖
      = ((k+1 : ℕ):ℝ) * ‖taylorCoeff H (k+1)‖ := by
    intro k
    rw [taylorCoeff_splitDerivative hH]
    have e1 : (∑ n ∈ range (N+1), if N + (k+1) = N - n then (n:ℂ) * Q.coeff n else 0) = 0 :=
      sum_eq_zero fun n _ => by rw [ite_eq_right (by omega)]
    rw [e1, zero_sub, ite_eq_left (by omega), Nat.add_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_natCast]
  have split : N + 1 + M = (N+1) + M := rfl
  rw [split, sum_range_add, mul_add]
  congr 1
  · rw [mul_sum, ← sum_range_reflect (fun n => (n:ℝ)^2 * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n)) (N+1)]
    refine sum_congr rfl fun m hm => ?_
    rw [low m hm]
    rw [Finset.mem_range] at hm
    have e : N + 1 - 1 - m = N - m := by omega
    have hp : ρ ^ (2*N) * (ρ⁻¹) ^ (2*m) = ρ ^ (2*(N - m)) := by
      have : 2*N = 2*(N - m) + 2*m := by omega
      rw [this, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
    rw [e, ← hp]
    ring
  · rw [mul_sum, sum_range_succ' (fun k => (k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k)) M]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    refine sum_congr rfl fun k _ => ?_
    have e : N + 1 + k = N + (k+1) := by omega
    rw [e, high k]
    have hp : ρ ^ (2*N) * (ρ⁻¹) ^ (2*(N + (k+1))) = (ρ⁻¹) ^ (2*(k+1)) := by
      rw [mul_add, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
    rw [← hp]
    ring

theorem split_hasDerivAt (hg : Sigma g) (h : LaurentSplit g P Q H) {N : ℕ} (hN : Q.natDegree ≤ N)
    (hN1 : 1 ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    P.derivative.eval (g z) * deriv g z = z ^ (N - 1) * splitDerivative Q H N z⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hzi : z⁻¹ ∈ disc := mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have h1 : HasDerivAt (fun x => P.eval (g x)) (P.derivative.eval (g z) * deriv g z) z :=
    (P.hasDerivAt (g z)).comp z (hg.analytic z hz).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun x => Q.eval x + H x⁻¹)
      (Q.derivative.eval z + deriv H z⁻¹ * (-(z ^ 2)⁻¹)) z :=
    (Q.hasDerivAt z).add ((h.analytic _ hzi).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz0))
  have heq : (fun x => P.eval (g x)) =ᶠ[𝓝 z] fun x => Q.eval x + H x⁻¹ :=
    Filter.eventuallyEq_of_mem (isOpen_exterior.mem_nhds hz) fun x hx => h.split x hx
  rw [h1.unique (h2.congr_of_eventuallyEq heq)]
  have hQ : Q.derivative.eval z = ∑ n ∈ range (N+1), (n:ℂ) * Q.coeff n * z ^ (n - 1) := by
    conv_lhs => rw [Q.as_sum_range' (N+1) (by omega)]
    rw [derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun n _ => ?_
    rw [derivative_monomial, eval_monomial]
    ring
  unfold splitDerivative
  rw [mul_sub, eval_finsetSum, mul_sum, hQ, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [eval_mul, eval_C, eval_pow, eval_X]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    have e : z ^ (N - 1) * (z⁻¹) ^ (N - n) = z ^ (n - 1) := by
      have : N - 1 = (n - 1) + (N - n) := by omega
      rw [this, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    rw [← e]
    ring
  · have e : z ^ (N - 1) * ((z⁻¹) ^ N * z⁻¹) = (z ^ 2)⁻¹ := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      have : z ^ m * ((z⁻¹) ^ m * z⁻¹ * z⁻¹) = (z * z⁻¹) ^ m * (z⁻¹ * z⁻¹) := by
        rw [mul_pow]
        ring
      rw [this, mul_inv_cancel₀ hz0, one_pow, one_mul, pow_two, mul_inv]
    rw [← e]
    ring

/-- The area of the image of an annulus, counted with the weight `|P'|²`, from below. -/
theorem weighted_annulus_lower (hg : Sigma g) (h : LaurentSplit g P Q H) {N : ℕ}
    (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) {r R : ℝ} (hr : 1 < r) (hrR : r < R) (M : ℕ) :
    ENNReal.ofReal (π * ((∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * (R ^ (2*n) - r ^ (2*n)))
        + ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * ((r⁻¹) ^ (2*k) - (R⁻¹) ^ (2*k))))
      ≤ ∫⁻ w in g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R},
          ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  set V := splitDerivative Q H N with hV
  have hAm : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet).inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet)
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hVc : ContinuousOn V disc := (splitDerivative_analytic h.analytic Q N).continuousOn
  -- change of variables
  set L : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ with hLdef
  have hL : ∀ z ∈ A, HasFDerivWithinAt g (L z) A z := fun z hz =>
    ((hg.analytic z (hAe hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have cov : ∫⁻ w in g '' A, ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2)
      = ∫⁻ z in A, ENNReal.ofReal (‖z ^ (N - 1) * V z⁻¹‖ ^ 2) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm hL (hg.univalent.mono hAe)]
    refine setLIntegral_congr_fun hAm (fun z hz => ?_)
    have hdet : (L z).det = Complex.normSq (deriv g z) := by
      change LinearMap.det (LinearMap.restrictScalars ℝ
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)) : ℂ →ₗ[ℂ] ℂ)) = _
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
      simp
    rw [hdet, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← mul_pow, ← norm_mul, mul_comm (deriv g z), split_hasDerivAt hg h hN hN1 (hAe hz)]
  rw [cov, ← lintegral_indicator hAm, ← Complex.lintegral_comp_polarCoord_symm]
  set S : Set (ℝ × ℝ) := Ioo r R ×ˢ Ioo (-π) π with hS
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * ENNReal.ofReal
    (p.1 ^ (2*(N-1)) * ‖V (Complex.polarCoord.symm p)⁻¹‖ ^ 2) with hG
  have hnorm {p : ℝ × ℝ} (hp : p ∈ S) : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos (hr0.trans hp.1.1)]
  have hsub : S ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono (fun x hx => hr0.trans hx.1) Subset.rfl
  have hstep : ∫⁻ p in S, G p ≤ ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • A.indicator (fun z => ENNReal.ofReal (‖z ^ (N - 1) * V z⁻¹‖ ^ 2))
        (Complex.polarCoord.symm p) := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_)
    have hm : Complex.polarCoord.symm p ∈ A := by
      change r < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < R
      rw [hnorm hp]; exact hp.1
    simp only [hG, indicator_of_mem hm, smul_eq_mul]
    rw [norm_mul, norm_pow, hnorm hp, mul_pow, ← pow_mul, mul_comm (N-1) 2]
  refine le_trans ?_ hstep
  have hGc : ContinuousOn G S := by
    have hsymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have hne : ∀ p ∈ S, Complex.polarCoord.symm p ≠ 0 := fun p hp =>
      norm_pos_iff.mp (by rw [hnorm hp]; exact hr0.trans hp.1.1)
    have hmaps : MapsTo (fun p => (Complex.polarCoord.symm p)⁻¹) S disc := fun p hp => by
      refine mem_disc_of_norm_lt ?_
      rw [norm_inv, hnorm hp]
      exact inv_lt_one_of_one_lt₀ (hr.trans hp.1.1)
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (2*(N-1)) * ‖V (Complex.polarCoord.symm p)⁻¹‖ ^ 2) S :=
      (continuous_fst.pow _).continuousOn.mul
        (((hVc.comp (hsymm.continuousOn.inv₀ hne) hmaps).norm).pow 2)
    exact ((ENNReal.continuous_ofReal.comp continuous_fst).continuousOn.ennreal_mul
      (ENNReal.continuous_ofReal.comp_continuousOn h1)
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) (fun _ _ => Or.inr ENNReal.ofReal_ne_top))
  rw [hS, Measure.volume_eq_prod, setLIntegral_prod G
    (by rw [← Measure.volume_eq_prod]; exact hGc.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))]
  set Φ : ℝ → ℝ := fun ρ => π * ((∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n))
    - ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k)) with hΦ
  set W : ℝ → ℝ := fun ρ => 2 * π / ρ * ((∑ n ∈ range (N+1), (n:ℝ)^2 * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n))
    + ∑ k ∈ range (M+1), (k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k)) with hW
  have hcircle : ∀ ρ ∈ Ioo r R, ENNReal.ofReal (W ρ) ≤ ∫⁻ θ in Ioo (-π) π, G (ρ, θ) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    have hs1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hr.trans hρ.1)
    set φ : ℝ → ℝ := fun θ => ‖V ((ρ⁻¹ : ℝ) * Complex.exp (θ * I))‖ ^ 2 with hφ
    have hφc : Continuous φ := by
      have hm : ∀ θ : ℝ, ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (θ * I) ∈ disc := fun θ => by
        refine mem_disc_of_norm_lt ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
        exact hs1
      have hin : Continuous (fun θ : ℝ => ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (θ * I)) := by fun_prop
      exact ((hVc.comp_continuous hin hm).norm).pow 2
    have hinv (θ : ℝ) : (Complex.polarCoord.symm (ρ, θ))⁻¹ =
        ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
      have he : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I = Complex.exp (θ * I) := by
        rw [Complex.exp_mul_I]; push_cast; ring
      rw [Complex.polarCoord_symm_apply]
      dsimp only
      rw [he, mul_inv, ← Complex.exp_neg]
      push_cast
      rw [neg_mul]
    have hGθ (θ : ℝ) : G (ρ, θ) = ENNReal.ofReal (ρ ^ (2*(N-1) + 1) * φ (-θ)) := by
      simp only [hG, hinv, hφ]
      rw [← ENNReal.ofReal_mul hρ0.le]
      congr 1
      ring
    have hcont : Continuous (fun θ => ρ ^ (2*(N-1) + 1) * φ (-θ)) :=
      continuous_const.mul (hφc.comp continuous_neg)
    simp only [hGθ]
    rw [lintegral_Ioo_ofReal (by linarith [Real.pi_pos]) hcont.continuousOn
      (fun θ _ => mul_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, neg_neg]
    have hb := circle_bessel (splitDerivative_analytic h.analytic Q N) (inv_nonneg.mpr hρ0.le) hs1
      (N + 1 + M)
    have hsum := sum_taylorCoeff_splitDerivative h.analytic Q (N := N) (M := M) hρ0
    have hpow : ρ ^ (2*(N-1) + 1) = ρ ^ (2*N) / ρ := by
      rw [eq_div_iff hρ0.ne', ← pow_succ]
      congr 1
      omega
    have := mul_le_mul_of_nonneg_left hb (pow_nonneg hρ0.le (2*(N-1) + 1))
    refine le_trans (le_of_eq ?_) this
    simp only [hW]
    rw [← hsum, hpow]
    ring
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hcircle)
  have hWc : ContinuousOn W (Icc r R) := by
    have hne : ∀ x ∈ Icc r R, x ≠ 0 := fun x hx => (hr0.trans_le hx.1).ne'
    have hi : ContinuousOn (fun ρ : ℝ => ρ⁻¹) (Icc r R) := continuousOn_id.inv₀ hne
    refine (continuousOn_const.div continuousOn_id hne).mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul (continuousOn_id.pow _)
    · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hi.pow _)
  have hW0 : ∀ ρ ∈ Ioo r R, 0 ≤ W ρ := fun ρ hρ => by
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    have h1 : 0 ≤ ∑ n ∈ range (N+1), (n:ℝ)^2 * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n) :=
      sum_nonneg fun n _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hρ0.le _)
    have h2 : 0 ≤ ∑ k ∈ range (M+1), (k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k) :=
      sum_nonneg fun k _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (pow_nonneg (inv_nonneg.mpr hρ0.le) _)
    exact mul_nonneg (div_nonneg (by positivity) hρ0.le) (add_nonneg h1 h2)
  rw [lintegral_Ioo_ofReal hrR.le hWc hW0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hder : ∀ ρ ∈ uIcc r R, HasDerivAt Φ (W ρ) ρ := by
    intro ρ hρ
    rw [uIcc_of_le hrR.le] at hρ
    have hρ0 : ρ ≠ 0 := (hr0.trans_le hρ.1).ne'
    have d1 : HasDerivAt (fun x : ℝ => ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * x ^ (2*n))
        (∑ n ∈ range (N+1), 2 / ρ * ((n:ℝ)^2 * ‖Q.coeff n‖ ^ 2 * ρ ^ (2*n))) ρ := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      have := (hasDerivAt_pow (2*n) ρ).const_mul ((n:ℝ) * ‖Q.coeff n‖ ^ 2)
      refine this.congr_deriv ?_
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      have e : ρ ^ (2*n) = ρ ^ (2*n - 1) * ρ := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e]
      push_cast
      field_simp
    have d2 : HasDerivAt (fun x : ℝ => ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (x⁻¹) ^ (2*k))
        (∑ k ∈ range (M+1), -(2 / ρ) * ((k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k))) ρ := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := ((hasDerivAt_inv hρ0).pow (2*k)).const_mul ((k:ℝ) * ‖taylorCoeff H k‖ ^ 2)
      refine this.congr_deriv ?_
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      have e : (ρ⁻¹) ^ (2*k) = (ρ⁻¹) ^ (2*k - 1) * ρ⁻¹ := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e]
      push_cast
      field_simp
    have := (d1.sub d2).const_mul π
    refine this.congr_deriv ?_
    simp only [hW, ← mul_sum]
    ring
  have hint : IntervalIntegrable W volume r R := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hrR.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [hΦ, mul_sub, sum_sub_distrib]
  ring

end Lower

end Springer
