/-
The area inequality for a polynomial of a map of the class, the Faber coefficient bound and its equality case.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaInequality
public import Springer.LaurentFlow

set_option backward.proofsInPublic true
@[expose] public section

/-!
The area inequality for a polynomial of a map of the exterior class, and the form used for Faber polynomials.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer

variable {g : ℂ → ℂ} {P Q : ℂ[X]} {H : ℂ → ℂ}

/-- The Fourier coefficients of `Q(R e^{iθ}) + H(R⁻¹ e^{-iθ})`. -/
def splitFourier (Q : ℂ[X]) (H : ℂ → ℂ) (R : ℝ) : ℤ → ℂ
  | .ofNat n => Q.coeff n * (R:ℂ) ^ n
  | .negSucc m => taylorCoeff H (m+1) * ((R⁻¹ : ℝ) : ℂ) ^ (m+1)

theorem splitFourier_facts (h : LaurentSplit g P Q H) {R : ℝ} (hR : 1 < R) {N : ℕ} (hN : Q.natDegree ≤ N)
    (M : ℕ) :
    ∃ (_ : Summable fun n => ‖splitFourier Q H R n‖)
      (_ : Summable fun n : ℤ => ‖(n:ℂ) * splitFourier Q H R n‖),
      (∀ θ : ℝ, P.eval (g ((R:ℂ) * Complex.exp (θ * I)))
        = ∑' n : ℤ, splitFourier Q H R n * Complex.exp ((n:ℂ) * θ * I)) ∧
      ∑' n : ℤ, (n:ℝ) * ‖splitFourier Q H R n‖ ^ 2
        ≤ (∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * R ^ (2*n))
          - ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (R⁻¹) ^ (2*k) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  set ρ : ℝ := R⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.mpr hR0
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hR
  set c := splitFourier Q H R with hc
  have cnat : ∀ n : ℕ, c (n:ℤ) = Q.coeff n * (R:ℂ) ^ n := fun _ => rfl
  have cneg : ∀ m : ℕ, c (-((m:ℤ)+1)) = taylorCoeff H (m+1) * (ρ:ℂ) ^ (m+1) := by
    intro m
    rw [← Int.negSucc_eq]
    rfl
  have vanish : ∀ n : ℕ, n ∉ range (N+1) → Q.coeff n = 0 := fun n hn => by
    rw [Finset.mem_range] at hn
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  -- decay of the coefficients of `H`
  set ρ' : ℝ := (ρ + 1) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hρ'1 : ρ' < 1 := by rw [hρ']; linarith
  have hq : ρ / ρ' < 1 := by
    rw [div_lt_one hρ'0, hρ']
    linarith
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖taylorCoeff H n‖ * ρ' ^ n ≤ B := by
    have hn : ‖(ρ':ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hρ'0.le]
    have hs := (taylor_hasSum_disc h.analytic hn).summable
    obtain ⟨B, hB⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
    refine ⟨max B 0, le_max_right _ _, fun n => le_trans ?_ (le_max_left _ _)⟩
    have := hB (mem_range_self n)
    rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ'0.le] at this
  have decay : ∀ n, ‖taylorCoeff H n‖ * ρ ^ n ≤ B * (ρ / ρ') ^ n := by
    intro n
    have e : ρ ^ n = ρ' ^ n * (ρ / ρ') ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ hρ'0.ne']
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg (div_nonneg hρ0.le hρ'0.le) _)
  have geo : Summable fun m : ℕ => B * (((m+1 : ℕ):ℝ) * (ρ / ρ') ^ (m+1)) := by
    have hq' : ‖ρ / ρ'‖ < 1 := by
      rwa [Real.norm_of_nonneg (div_nonneg hρ0.le hρ'0.le)]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq'
    simp only [pow_one] at h1
    exact (h1.comp_injective (add_left_injective 1)).mul_left B
  have negbound : ∀ m : ℕ, ((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ ≤ B * (((m+1 : ℕ):ℝ) * (ρ / ρ') ^ (m+1)) := by
    intro m
    rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (decay (m+1)) (Nat.cast_nonneg _)
  have one_le : ∀ m : ℕ, (1:ℝ) ≤ ((m+1 : ℕ):ℝ) := fun m => by exact_mod_cast Nat.succ_pos m
  have negnorm : Summable fun m : ℕ => ((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) negbound geo
  have s1 : Summable fun n => ‖c n‖ := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine summable_of_ne_finset_zero (s := range (N+1)) fun n hn => ?_
      rw [cnat, vanish n hn, zero_mul, norm_zero]
    · exact Summable.of_nonneg_of_le (fun m => norm_nonneg _)
        (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le m)) negnorm
  have nneg : ∀ m : ℕ, ‖((-((m:ℤ)+1) : ℤ) : ℂ) * c (-((m:ℤ)+1))‖
      = ((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ := by
    intro m
    have e : ((-((m:ℤ)+1) : ℤ) : ℂ) = -(((m+1 : ℕ)):ℂ) := by push_cast; ring
    rw [norm_mul, e, norm_neg, Complex.norm_natCast]
  have s2 : Summable fun n : ℤ => ‖(n:ℂ) * c n‖ := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine summable_of_ne_finset_zero (s := range (N+1)) fun n hn => ?_
      rw [cnat, vanish n hn, zero_mul, mul_zero, norm_zero]
    · exact negnorm.congr fun m => (nneg m).symm
  refine ⟨s1, s2, fun θ => ?_, ?_⟩
  · set z : ℂ := (R:ℂ) * Complex.exp (θ * I) with hz
    have hzn : ‖z‖ = R := norm_circle hR0 θ
    have hze : z ∈ exterior := by
      change 1 < ‖z‖
      rwa [hzn]
    have hzi : ‖z⁻¹‖ < 1 := by rw [norm_inv, hzn]; exact inv_lt_one_of_one_lt₀ hR
    have epos : ∀ n : ℕ, c (n:ℤ) * Complex.exp (((n:ℤ):ℂ) * θ * I) = Q.coeff n * z ^ n := by
      intro n
      rw [cnat, hz, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
      push_cast
      ring_nf
    have zinv : z⁻¹ = (ρ:ℂ) * Complex.exp (-(θ * I)) := by
      rw [hz, mul_inv, ← Complex.exp_neg, hρ, Complex.ofReal_inv]
    have eneg : ∀ m : ℕ, c (-((m:ℤ)+1)) * Complex.exp (((-((m:ℤ)+1) : ℤ) : ℂ) * θ * I)
        = taylorCoeff H (m+1) * (z⁻¹) ^ (m+1) := by
      intro m
      rw [cneg, zinv, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
      push_cast
      ring_nf
    have hpos : HasSum (fun n : ℕ => c (n:ℤ) * Complex.exp (((n:ℤ):ℂ) * θ * I)) (Q.eval z) := by
      simp only [epos]
      have : Q.eval z = ∑ n ∈ range (N+1), Q.coeff n * z ^ n := eval_eq_sum_range' (by omega) z
      rw [this]
      exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [vanish n hn, zero_mul]
    have hneg : HasSum (fun m : ℕ => c (-((m:ℤ)+1)) * Complex.exp (((-((m:ℤ)+1) : ℤ) : ℂ) * θ * I))
        (H z⁻¹) := by
      simp only [eneg]
      have hs := (hasSum_nat_add_iff' 1).mpr (taylor_hasSum_disc h.analytic hzi)
      simpa [h.zero] using hs
    rw [h.split z hze]
    exact (HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => c n * Complex.exp ((n:ℂ) * θ * I))
      hpos hneg).tsum_eq.symm
  · have boundc : ∀ m : ℕ, ‖c (-((m:ℤ)+1))‖ ≤ B := by
      intro m
      rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      refine (decay (m+1)).trans (mul_le_of_le_one_right hB0 ?_)
      exact pow_le_one₀ (div_nonneg hρ0.le hρ'0.le) hq.le
    have negsq : Summable fun m : ℕ => ((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (fun m => ?_) (negnorm.mul_right B)
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (boundc m)
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    set f : ℤ → ℝ := fun n => (n:ℝ) * ‖c n‖ ^ 2 with hf
    have fpos : Summable fun n : ℕ => f (n:ℤ) := by
      refine summable_of_ne_finset_zero (s := range (N+1)) fun n hn => ?_
      simp only [hf, cnat, vanish n hn, zero_mul, norm_zero]
      ring
    have fneg : ∀ m : ℕ, f (-((m:ℤ)+1)) = -(((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ ^ 2) := by
      intro m
      simp only [hf]
      push_cast
      ring
    have fnegs : Summable fun m : ℕ => f (-((m:ℤ)+1)) := negsq.neg.congr fun m => (fneg m).symm
    rw [tsum_of_nat_of_neg_add_one fpos fnegs]
    have e1 : ∑' n : ℕ, f (n:ℤ) = ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * R ^ (2*n) := by
      rw [tsum_eq_sum (s := range (N+1)) (fun n hn => by
        simp only [hf, cnat, vanish n hn, zero_mul, norm_zero]
        ring)]
      refine sum_congr rfl fun n _ => ?_
      simp only [hf, cnat, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        Int.cast_natCast]
      ring
    have e2 : ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * ρ ^ (2*k)
        ≤ ∑' m : ℕ, ((m+1 : ℕ):ℝ) * ‖c (-((m:ℤ)+1))‖ ^ 2 := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_))
        (negsq.sum_le_tsum (range M) fun m _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      ring
    rw [e1, tsum_congr fneg, tsum_neg, ← sub_eq_add_neg]
    exact sub_le_sub_left e2 _

/-- The inequality at radius `r > 1`. -/
theorem area_inequality_radius (hg : Sigma g) (h : LaurentSplit g P Q H) {N : ℕ} (hN : Q.natDegree ≤ N)
    (hN1 : 1 ≤ N) (M : ℕ) {r : ℝ} (hr : 1 < r) :
    ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2*k)
      ≤ ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2*n) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn
    (hg.analytic.continuousOn.mono fun z (hz : z ∈ Metric.sphere (0:ℂ) r) => by
      change 1 < ‖z‖
      rw [mem_sphere_zero_iff_norm.mp hz]
      exact hr)
  obtain ⟨R, hGood, hrR, hbigR⟩ := ((eventually_goodRadius hg).and
    ((eventually_gt_atTop r).and (eventually_ge_atTop (2 * C)))).exists
  have hbig : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ R / 2 := fun z hz =>
    (hC z (mem_sphere_zero_iff_norm.mpr hz)).trans (by linarith)
  have lower := weighted_annulus_lower hg h hN hN1 hr hrR M
  have mono := lintegral_mono_set (μ := volume)
    (f := fun w => ENNReal.ofReal (‖P.derivative.eval w‖ ^ 2)) (annulus_subset_swept hg hGood hr hbig)
  have upper := weighted_swept_le hg hGood P
  have total := lower.trans (mono.trans upper)
  set U : ℝ := ∫ θ in (-π)..π,
    (∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * outerCurve g R θ)‖ ^ 2)
      * (conj (outerCurve g R θ) * outerVelocity g R θ).im with hU
  have hU0 : 0 ≤ U := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
    mul_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x hx => mul_nonneg hx.1 (sq_nonneg _))
      (hGood.turning θ).le
  rw [ENNReal.ofReal_le_ofReal_iff hU0] at total
  obtain ⟨s1, s2, hF, hbound⟩ := splitFourier_facts h hGood.one_lt hN M
  set c := splitFourier Q H R with hc
  have hper : outerCurve g R π = outerCurve g R (-π) := by
    have := outerCurve_periodic (g := g) R (-π)
    rwa [show -π + 2 * π = π by ring] at this
  have green := polar_green P (outerCurve g R) (outerVelocity g R)
    (outerCurve_hasDerivAt hg hGood.one_lt) (outerVelocity_continuous hg hGood.one_lt) hper
  have hfun : (fun θ => P.eval (outerCurve g R θ))
      = fun θ : ℝ => ∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I) := funext hF
  have hder : ∀ θ : ℝ, P.derivative.eval (outerCurve g R θ) * outerVelocity g R θ
      = ∑' n : ℤ, ((n:ℂ) * c n * I) * Complex.exp ((n:ℂ) * θ * I) := by
    intro θ
    have d1 : HasDerivAt (fun x => P.eval (outerCurve g R x))
        (P.derivative.eval (outerCurve g R θ) * outerVelocity g R θ) θ :=
      (P.hasDerivAt _).comp θ (outerCurve_hasDerivAt hg hGood.one_lt θ)
    rw [hfun] at d1
    exact d1.unique (fourier_hasDerivAt c s1 s2 θ)
  have value : U = π * ∑' n : ℤ, (n:ℝ) * ‖c n‖ ^ 2 := by
    have e : ∀ θ : ℝ, (P.derivative.eval (outerCurve g R θ) * outerVelocity g R θ)
          * conj (P.eval (outerCurve g R θ))
        = (∑' n : ℤ, ((n:ℂ) * c n * I) * Complex.exp ((n:ℂ) * θ * I))
          * conj (∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I)) := by
      intro θ
      rw [hder, congrFun hfun θ]
    simp only [e] at green
    rw [fourier_green c s1 s2] at green
    have h2I : (2:ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have : (U:ℂ) = ((π * ∑' n : ℤ, (n:ℝ) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [green, div_eq_iff h2I, ofReal_mul]
      ring
    exact_mod_cast this
  rw [value] at total
  have key := total.trans (mul_le_mul_of_nonneg_left hbound Real.pi_pos.le)
  have key' := le_of_mul_le_mul_left key Real.pi_pos
  simp only [mul_sub, sum_sub_distrib] at key'
  linarith

/-- The area inequality: if `P(g(z)) = Q(z) + H(1/z)` then `Σ k |h_k|² ≤ Σ n |q_n|²`. -/
theorem area_inequality (hg : Sigma g) (h : LaurentSplit g P Q H) {N : ℕ} (hN : Q.natDegree ≤ N)
    (hN1 : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2
      ≤ ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 := by
  have left : Tendsto (fun r : ℝ => ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2*k))
      (𝓝[>] 1) (𝓝 (∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2)) := by
    have hc : ContinuousAt (fun r : ℝ => ∑ k ∈ range (M+1),
        (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2*k)) 1 :=
      tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((tendsto_inv₀ one_ne_zero).pow _)
    have := hc.tendsto
    simp only [inv_one, one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have right : Tendsto (fun r : ℝ => ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2*n))
      (𝓝[>] 1) (𝓝 (∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2)) := by
    have hc : Continuous fun r : ℝ => ∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2*n) := by
      fun_prop
    have := hc.tendsto 1
    simp only [one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto left right ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact area_inequality_radius hg h hN hN1 M hr

/-- A function analytic in the disk whose first `m` coefficients vanish is `t^m` times an analytic one. -/
theorem divide_pow {V : ℂ → ℂ} (hV : AnalyticOnNhd ℂ V disc) (m : ℕ) (h0 : ∀ n < m, taylorCoeff V n = 0) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W disc ∧ (∀ t, V t = t ^ m * W t) ∧
      ∀ k, taylorCoeff W k = taylorCoeff V (k + m) := by
  induction m generalizing V with
  | zero => exact ⟨V, hV, fun t => by rw [pow_zero, one_mul], fun k => by rw [add_zero]⟩
  | succ m ih =>
    have hd : disc ∈ 𝓝 (0:ℂ) := isOpen_disc'.mem_nhds (mem_disc_of_norm_lt (by simp))
    have hV0 : V 0 = 0 := by
      have := h0 0 (by omega)
      rwa [taylorCoeff_zero] at this
    have hat : AnalyticAt ℂ V 0 := hV 0 (mem_of_mem_nhds hd)
    have h1 : AnalyticOnNhd ℂ (dslope V 0) disc :=
      ((Complex.differentiableOn_dslope hd).mpr hV.differentiableOn).analyticOnNhd isOpen_disc'
    obtain ⟨W, hW, hfac, hcoef⟩ := ih h1 (fun n hn => by
      rw [taylorCoeff_dslope hat]
      exact h0 _ (by omega))
    refine ⟨W, hW, fun t => ?_, fun k => ?_⟩
    · have e := sub_smul_dslope V 0 t
      rw [sub_zero, smul_eq_mul, hV0, sub_zero, hfac] at e
      rw [← e, pow_succ']
      ring
    · rw [hcoef, taylorCoeff_dslope hat, add_assoc]

/-- The splitting of `P(g)` read off from `V(t) = t^n P(g(1/t))`, when `V - 1` starts after the order `n`. -/
theorem faber_split (g : ℂ → ℂ) (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) {V : ℂ → ℂ}
    (hV : AnalyticOnNhd ℂ V disc) (hrep : ∀ t ∈ disc, t ≠ 0 → t ^ n * P.eval (g t⁻¹) = V t)
    (h0 : taylorCoeff V 0 = 1) (hlow : ∀ k, 1 ≤ k → k ≤ n → taylorCoeff V k = 0) :
    ∃ W : ℂ → ℂ, LaurentSplit g P (X ^ n) W ∧ (∀ k, 1 ≤ k → taylorCoeff W k = taylorCoeff V (k + n)) ∧
      ∀ t ∈ disc, V t = t ^ n * W t + 1 := by
  have h0m : (0:ℂ) ∈ disc := mem_disc_of_norm_lt (by simp)
  have hat : AnalyticAt ℂ V 0 := hV 0 h0m
  have hU : AnalyticOnNhd ℂ (fun t => V t - 1) disc := fun t ht => (hV t ht).sub analyticAt_const
  have hone : ∀ k, taylorCoeff (fun _ : ℂ => (1:ℂ)) k = if k = 0 then 1 else 0 := by
    intro k
    have := taylorCoeff_pow k 0
    simpa only [pow_zero] using this
  have hUc : ∀ k, taylorCoeff (fun t => V t - 1) k = taylorCoeff V k - if k = 0 then 1 else 0 := by
    intro k
    rw [taylorCoeff_sub hat analyticAt_const, hone]
  obtain ⟨W, hW, hfac, hcoef⟩ := divide_pow hU n (fun k hk => by
    rw [hUc]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [ite_eq_left hk0, hk0, h0, sub_self]
    · rw [ite_eq_right (by omega), sub_zero, hlow k hk0 hk.le])
  have hWc : ∀ k, 1 ≤ k → taylorCoeff W k = taylorCoeff V (k + n) := by
    intro k hk
    rw [hcoef, hUc, ite_eq_right (by omega), sub_zero]
  have hW0 : W 0 = 0 := by
    rw [← taylorCoeff_zero W, hcoef, zero_add, hUc, ite_eq_right (by omega), sub_zero,
      hlow n hn le_rfl]
  have split : LaurentSplit g P (X ^ n) W := by
    refine ⟨hW, hW0, fun z hz => ?_⟩
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
    have ht : z⁻¹ ∈ disc := mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz1)
    have e := hrep z⁻¹ ht (inv_ne_zero hz0)
    rw [inv_inv] at e
    have e2 : V z⁻¹ = (z⁻¹) ^ n * W z⁻¹ + 1 := by
      rw [← hfac]
      ring
    rw [e2] at e
    rw [eval_pow, eval_X]
    have hp : z ^ n * (z⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    calc P.eval (g z) = (z ^ n * (z⁻¹) ^ n) * P.eval (g z) := by rw [hp, one_mul]
      _ = z ^ n * ((z⁻¹) ^ n * P.eval (g z)) := by ring
      _ = z ^ n * ((z⁻¹) ^ n * W z⁻¹ + 1) := by rw [e]
      _ = z ^ n + (z ^ n * (z⁻¹) ^ n) * W z⁻¹ := by ring
      _ = z ^ n + W z⁻¹ := by rw [hp, one_mul]
  refine ⟨W, split, hWc, fun t _ => ?_⟩
  rw [← hfac]
  ring

/-- The area inequality for a Faber polynomial: if `t^n P(g(1/t)) = 1 + O(t^(n+1))` then the coefficient of
`t^(2n)` has modulus at most 1. -/
theorem faber_coefficient_le (hg : Sigma g) (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) {V : ℂ → ℂ}
    (hV : AnalyticOnNhd ℂ V disc) (hrep : ∀ t ∈ disc, t ≠ 0 → t ^ n * P.eval (g t⁻¹) = V t)
    (h0 : taylorCoeff V 0 = 1) (hlow : ∀ k, 1 ≤ k → k ≤ n → taylorCoeff V k = 0) :
    ‖taylorCoeff V (2*n)‖ ≤ 1 := by
  obtain ⟨W, split, hWc, _⟩ := faber_split g P hn hV hrep h0 hlow
  have key := area_inequality hg split (N := n) (by rw [natDegree_X_pow]) hn n
  have rhs : ∑ k ∈ range (n+1), (k:ℝ) * ‖(X ^ n : ℂ[X]).coeff k‖ ^ 2 = n := by
    rw [sum_eq_single n]
    · rw [coeff_X_pow_self, norm_one, one_pow, mul_one]
    · intro k _ hk
      rw [coeff_X_pow, ite_eq_right hk, norm_zero]
      ring
    · intro h
      exact (h (self_mem_range_succ n)).elim
  have lhs : (n:ℝ) * ‖taylorCoeff W n‖ ^ 2 ≤ ∑ k ∈ range (n+1), (k:ℝ) * ‖taylorCoeff W k‖ ^ 2 :=
    single_le_sum (f := fun k : ℕ => (k:ℝ) * ‖taylorCoeff W k‖ ^ 2)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (self_mem_range_succ n)
  rw [hWc n hn, ← two_mul] at lhs
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have : ‖taylorCoeff V (2*n)‖ ^ 2 ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hnr
    rw [mul_one]
    exact lhs.trans (key.trans_eq rhs)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp this

/-- Equality in the Faber coefficient bound determines `V`. -/
theorem faber_coefficient_eq (hg : Sigma g) (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) {V : ℂ → ℂ}
    (hV : AnalyticOnNhd ℂ V disc) (hrep : ∀ t ∈ disc, t ≠ 0 → t ^ n * P.eval (g t⁻¹) = V t)
    (h0 : taylorCoeff V 0 = 1) (hlow : ∀ k, 1 ≤ k → k ≤ n → taylorCoeff V k = 0)
    (heq : ‖taylorCoeff V (2*n)‖ = 1) :
    ∀ t ∈ disc, V t = 1 + taylorCoeff V (2*n) * t ^ (2*n) := by
  obtain ⟨W, split, hWc, hfac⟩ := faber_split g P hn hV hrep h0 hlow
  have rhs : ∑ k ∈ range (n+1), (k:ℝ) * ‖(X ^ n : ℂ[X]).coeff k‖ ^ 2 = n := by
    rw [sum_eq_single n]
    · rw [coeff_X_pow_self, norm_one, one_pow, mul_one]
    · intro k _ hk
      rw [coeff_X_pow, ite_eq_right hk, norm_zero]
      ring
    · intro h
      exact (h (self_mem_range_succ n)).elim
  have hWn : ‖taylorCoeff W n‖ = 1 := by rw [hWc n hn, ← two_mul, heq]
  have zero : ∀ k, k ≠ n → taylorCoeff W k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0, taylorCoeff_zero, split.zero]
    have key := area_inequality hg split (N := n) (by rw [natDegree_X_pow]) hn (max k n)
    rw [rhs] at key
    have two : ∑ j ∈ ({k, n} : Finset ℕ), (j:ℝ) * ‖taylorCoeff W j‖ ^ 2
        ≤ ∑ j ∈ range (max k n + 1), (j:ℝ) * ‖taylorCoeff W j‖ ^ 2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      rcases hj with rfl | rfl <;> omega
    rw [sum_pair hk, hWn, one_pow, mul_one] at two
    have hkr : (0:ℝ) < k := by exact_mod_cast hk0
    have h0' : (k:ℝ) * ‖taylorCoeff W k‖ ^ 2 ≤ 0 := by linarith
    have hsq : ‖taylorCoeff W k‖ ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by rwa [mul_zero]) hkr
    have : ‖taylorCoeff W k‖ = 0 := by
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
    exact norm_eq_zero.mp this
  have mono : ∀ t ∈ disc, W t = taylorCoeff W n * t ^ n := by
    intro t ht
    have hs := Complex.hasSum_taylorSeries_on_ball (f := W) (r := 1) (c := 0) (z := t)
      split.analytic.differentiableOn (by simpa [disc] using ht)
    have hone : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (t - 0) ^ k • iteratedDeriv k W 0)
        (taylorCoeff W n * t ^ n) := by
      have e : (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (t - 0) ^ k • iteratedDeriv k W 0)
          = fun k => taylorCoeff W k * t ^ k := by
        funext k
        simp only [taylorCoeff, sub_zero, smul_eq_mul]
        ring
      rw [e]
      exact hasSum_single n fun k hk => by rw [zero k hk, zero_mul]
    exact hs.unique hone
  intro t ht
  rw [hfac t ht, mono t ht, hWc n hn, ← two_mul, two_mul n, pow_add]
  ring

end Springer
