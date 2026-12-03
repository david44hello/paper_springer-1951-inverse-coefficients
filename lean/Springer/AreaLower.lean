module

public import Springer.AreaLaurent

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Finset MeasureTheory
open scoped Topology ENNReal Real InnerProductSpace
namespace Springer

/-- Bessel's inequality for the Taylor coefficients on a circle inside the unit disk. -/
theorem circle_bessel {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (M : ℕ) :
    2 * π * ∑ n ∈ range M, ‖taylorCoeff f n‖ ^ 2 * s ^ (2*n) ≤
      ∫ θ in (-π)..π, ‖f (s * Complex.exp (θ * I))‖ ^ 2 := by
  have hT : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hsn : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  set c : ℕ → ℂ := fun n => taylorCoeff f n * (s:ℂ) ^ n with hc
  have hsum : Summable (fun n => ‖c n‖) :=
    (taylor_hasSum_disc hf (t := (s:ℂ)) (by rw [hsn]; exact hs1)).summable.norm
  set F : C(AddCircle (2*π), ℂ) := ∑' n : ℕ, c n • fourier (n:ℤ) with hF
  have hFs : HasSum (fun n : ℕ => c n • (fourier (n:ℤ) : C(AddCircle (2*π), ℂ))) F := by
    refine (Summable.of_norm ?_).hasSum
    simpa only [norm_smul, fourier_norm, mul_one] using hsum
  set Φ := ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2*π) hT) ℂ with hΦ
  have hL : HasSum (fun n : ℕ => c n • fourierLp (T := 2*π) 2 (n:ℤ)) (Φ F) := by
    have H := hFs.mapL Φ
    simpa only [map_smul] using H
  have hcoef (m : ℕ) : fourierCoeff (Φ F) (m:ℤ) = c m := by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
    have H := hL.mapL (innerSL ℂ (fourierLp (T := 2*π) 2 (m:ℤ)))
    have K : HasSum (fun n : ℕ => if n = m then c m else 0) (c m) := hasSum_ite_eq m (c m)
    refine H.unique (K.congr_fun fun n => ?_)
    rw [innerSL_apply_apply, inner_smul_right,
      orthonormal_iff_ite.mp (orthonormal_fourier (T := 2*π))]
    by_cases h : n = m
    · subst h; simp
    · have h' : (m:ℤ) ≠ (n:ℤ) := by exact_mod_cast Ne.symm h
      simp [h, h']
  have hbessel := sum_le_hasSum ((range M).map Nat.castEmbedding) (fun _ _ => by positivity)
    (hasSum_sq_fourierCoeff (Φ F))
  rw [sum_map] at hbessel
  simp only [Nat.castEmbedding_apply, hcoef] at hbessel
  have hval (θ : ℝ) : F (θ : AddCircle (2*π)) = f (s * Complex.exp (θ * I)) := by
    have H := hFs.mapL (ContinuousMap.evalCLM ℂ (θ : AddCircle (2*π)))
    have hn : ‖(s:ℂ) * Complex.exp (θ * I)‖ < 1 := by
      rw [norm_mul, hsn, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs1
    refine H.unique ((taylor_hasSum_disc hf hn).congr_fun fun n => ?_)
    change c n * fourier (n:ℤ) (θ : AddCircle (2*π)) = _
    have he : fourier (n:ℤ) (θ : AddCircle (2*π)) = Complex.exp (θ * I) ^ n := by
      rw [fourier_coe_apply, ← Complex.exp_nat_mul]
      congr 1
      have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    rw [he, mul_pow, hc]
    ring
  have hint : ∫ t : AddCircle (2*π), ‖(Φ F) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      (2*π)⁻¹ * ∫ θ in (-π)..π, ‖f (s * Complex.exp (θ * I))‖ ^ 2 := by
    have h1 : ∫ t : AddCircle (2*π), ‖(Φ F) t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (2*π), ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (@AddCircle.haarAddCircle (2*π) hT) F] with t ht
      rw [hΦ, ht]
    have h2 := AddCircle.intervalIntegral_preimage (2*π) (-π) (fun t => ‖F t‖ ^ 2)
    rw [show -π + 2*π = π by ring] at h2
    simp only [hval] at h2
    rw [h1, AddCircle.integral_haarAddCircle, smul_eq_mul, ← h2]
  rw [hint] at hbessel
  have hterm (n : ℕ) : ‖c n‖ ^ 2 = ‖taylorCoeff f n‖ ^ 2 * s ^ (2*n) := by
    rw [hc]
    simp only [norm_mul, norm_pow, hsn]
    ring
  simp only [hterm] at hbessel
  have h2π : 0 < 2 * π := Real.two_pi_pos
  have H := mul_le_mul_of_nonneg_left hbessel h2π.le
  rwa [mul_inv_cancel_left₀ h2π.ne'] at H

/-- The area of the image of a set on which a holomorphic map is injective. -/
theorem volume_image_holomorphic {g g' : ℂ → ℂ} {A : Set ℂ} (hA : MeasurableSet A)
    (hd : ∀ z ∈ A, HasDerivAt g (g' z) z) (hi : InjOn g A) :
    volume (g '' A) = ∫⁻ z in A, ENNReal.ofReal (‖g' z‖ ^ 2) := by
  set L : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (g' z)).restrictScalars ℝ with hLdef
  have hL : ∀ z ∈ A, HasFDerivWithinAt g (L z) A z := fun z hz =>
    ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA hL hi]
  refine setLIntegral_congr_fun hA (fun z _ => ?_)
  have hdet : (L z).det = Complex.normSq (g' z) := by
    change LinearMap.det (LinearMap.restrictScalars ℝ
      ((ContinuousLinearMap.toSpanSingleton ℂ (g' z)) : ℂ →ₗ[ℂ] ℂ)) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
    simp
  rw [hdet, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- A lower integral over an open interval of a continuous nonnegative function. -/
theorem lintegral_Ioo_ofReal {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h0)

/-- The primitive of the radial integrand: the lower bound for the area up to radius `x`. -/
private theorem radial_hasDerivAt (B : ℕ → ℝ) (s : Finset ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun x : ℝ => π * x ^ 2 - π * ∑ k ∈ s, (k:ℝ) * B k * (x⁻¹) ^ (2*k))
      (2 * π * ρ * (1 + ∑ k ∈ s, (k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2))) ρ := by
  have h1 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ
  have hk (k : ℕ) : HasDerivAt (fun x : ℝ => (k:ℝ) * B k * (x⁻¹) ^ (2*k))
      (-(2 * ρ * ((k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2)))) ρ := by
    have H := ((hasDerivAt_inv hρ).pow (2*k)).const_mul ((k:ℝ) * B k)
    refine H.congr_deriv ?_
    cases k with
    | zero => simp
    | succ j =>
      rw [show 2*(j+1)-1 = 2*j+1 by omega, ← inv_pow ρ 2]
      push_cast
      linear_combination (2 * ((j:ℝ)+1)^2 * B (j+1) * (ρ⁻¹) ^ (2*j+3)) * h1
  have H := ((hasDerivAt_pow 2 ρ).const_mul π).sub
    ((HasDerivAt.fun_sum (u := s) fun k _ => hk k).const_mul π)
  refine H.congr_deriv ?_
  rw [sum_neg_distrib, ← mul_sum]
  push_cast
  ring

/-- The area of the image of an annulus is at least what the first Laurent coefficients give. -/
theorem area_annulus_lower {g : ℂ → ℂ} (hg : Sigma g) {r R : ℝ} (hr : 1 < r) (hrR : r < R) (N : ℕ) :
    ENNReal.ofReal (π * (R^2 - r^2) + π * ∑ k ∈ range (N+1),
        (k:ℝ) * ‖forwardCoeff g k‖^2 * ((r⁻¹)^(2*k) - (R⁻¹)^(2*k)))
      ≤ volume (g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set B : ℕ → ℝ := fun k => ‖forwardCoeff g k‖^2 with hB
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  set H := areaDerivative g with hH
  have hAm : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet).inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet)
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hHc : ContinuousOn H disc := (areaDerivative_analytic hg).continuousOn
  have hdisc {w : ℂ} (hw : ‖w‖ < 1) : w ∈ disc := by
    change w ∈ Metric.ball (0:ℂ) 1
    simpa using hw
  rw [volume_image_holomorphic hAm (g' := fun z => H z⁻¹)
    (fun z hz => exterior_hasDerivAt hg (hAe hz)) (hg.univalent.mono hAe),
    ← lintegral_indicator hAm, ← Complex.lintegral_comp_polarCoord_symm]
  set S : Set (ℝ × ℝ) := Ioo r R ×ˢ Ioo (-π) π with hS
  set G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 * ENNReal.ofReal (‖H (Complex.polarCoord.symm p)⁻¹‖^2) with hG
  have hnorm {p : ℝ × ℝ} (hp : p ∈ S) : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos (hr0.trans hp.1.1)]
  have hsub : S ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono (fun x hx => hr0.trans hx.1) Subset.rfl
  have hstep : ∫⁻ p in S, G p ≤ ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • A.indicator (fun z => ENNReal.ofReal (‖H z⁻¹‖^2))
        (Complex.polarCoord.symm p) := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_)
    have hm : Complex.polarCoord.symm p ∈ A := by
      change r < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < R
      rw [hnorm hp]; exact hp.1
    simp only [hG, indicator_of_mem hm, smul_eq_mul]
  refine le_trans ?_ hstep
  -- Fubini on the rectangle
  have hGc : ContinuousOn G S := by
    have hsymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have hne : ∀ p ∈ S, Complex.polarCoord.symm p ≠ 0 := fun p hp =>
      norm_pos_iff.mp (by rw [hnorm hp]; exact hr0.trans hp.1.1)
    have hmaps : MapsTo (fun p => (Complex.polarCoord.symm p)⁻¹) S disc := fun p hp => by
      refine hdisc ?_
      rw [norm_inv, hnorm hp]
      exact inv_lt_one_of_one_lt₀ (hr.trans hp.1.1)
    have h1 : ContinuousOn (fun p => ‖H (Complex.polarCoord.symm p)⁻¹‖^2) S :=
      ((hHc.comp (hsymm.continuousOn.inv₀ hne) hmaps).norm).pow 2
    exact ((ENNReal.continuous_ofReal.comp continuous_fst).continuousOn.ennreal_mul
      (ENNReal.continuous_ofReal.comp_continuousOn h1)
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) (fun _ _ => Or.inr ENNReal.ofReal_ne_top))
  rw [hS, Measure.volume_eq_prod, setLIntegral_prod G
    (by rw [← Measure.volume_eq_prod]; exact hGc.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))]
  -- each circle
  set W : ℝ → ℝ := fun ρ => 2 * π * ρ * (1 + ∑ k ∈ range (N+1), (k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2))
    with hW
  have hcircle : ∀ ρ ∈ Ioo r R, ENNReal.ofReal (W ρ) ≤ ∫⁻ θ in Ioo (-π) π, G (ρ, θ) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    have hs1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hr.trans hρ.1)
    set φ : ℝ → ℝ := fun θ => ‖H ((ρ⁻¹ : ℝ) * Complex.exp (θ * I))‖^2 with hφ
    have hφc : Continuous φ := by
      have hm : ∀ θ : ℝ, ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (θ * I) ∈ disc := fun θ => by
        refine hdisc ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
        exact hs1
      have hin : Continuous (fun θ : ℝ => ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (θ * I)) := by fun_prop
      exact ((hHc.comp_continuous hin hm).norm).pow 2
    have hinv (θ : ℝ) : (Complex.polarCoord.symm (ρ, θ))⁻¹ =
        ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
      have he : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I = Complex.exp (θ * I) := by
        rw [Complex.exp_mul_I]; push_cast; ring
      rw [Complex.polarCoord_symm_apply]
      dsimp only
      rw [he, mul_inv, ← Complex.exp_neg]
      push_cast
      rw [neg_mul]
    have hGθ (θ : ℝ) : G (ρ, θ) = ENNReal.ofReal (ρ * φ (-θ)) := by
      simp only [hG, hinv, hφ, ENNReal.ofReal_mul hρ0.le]
    have hcont : Continuous (fun θ => ρ * φ (-θ)) := continuous_const.mul (hφc.comp continuous_neg)
    simp only [hGθ]
    rw [lintegral_Ioo_ofReal (by linarith [Real.pi_pos]) hcont.continuousOn
      (fun θ _ => mul_nonneg hρ0.le (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, neg_neg]
    have hb := circle_bessel (areaDerivative_analytic hg) (inv_nonneg.mpr hρ0.le) hs1 (N+2)
    have hsumeq : ∑ n ∈ range (N+2), ‖taylorCoeff (areaDerivative g) n‖ ^ 2 * (ρ⁻¹) ^ (2*n) =
        1 + ∑ k ∈ range (N+1), (k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2) := by
      rw [sum_range_succ', add_comm]
      congr 1
      · simp [taylorCoeff_areaDerivative hg]
      · refine sum_congr rfl (fun k _ => ?_)
        have hc : (1 - ((k+1 : ℕ):ℂ)) = -(k:ℂ) := by push_cast; ring
        rw [taylorCoeff_areaDerivative hg, hc, norm_mul, norm_neg, Complex.norm_natCast, hB]
        simp only [forwardCoeff]
        ring
    rw [hsumeq] at hb
    have := mul_le_mul_of_nonneg_left hb hρ0.le
    calc W ρ = ρ * (2 * π * (1 + ∑ k ∈ range (N+1), (k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2))) := by
          rw [hW]; ring
      _ ≤ ρ * ∫ θ in (-π)..π, φ θ := this
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hcircle)
  have hWc : ContinuousOn W (Icc r R) := by
    have hi : ContinuousOn (fun ρ : ℝ => ρ⁻¹) (Icc r R) :=
      continuousOn_id.inv₀ (fun x hx => (hr0.trans_le hx.1).ne')
    refine (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add ?_)
    exact continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (hi.pow _))
  have hW0 : ∀ ρ ∈ Ioo r R, 0 ≤ W ρ := fun ρ hρ => by
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    have : 0 ≤ ∑ k ∈ range (N+1), (k:ℝ)^2 * B k * (ρ⁻¹) ^ (2*k+2) :=
      sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (pow_nonneg (inv_nonneg.mpr hρ0.le) _))
    have hπ := Real.pi_pos
    simp only [hW]
    positivity
  rw [lintegral_Ioo_ofReal hrR.le hWc hW0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => π * x ^ 2 - π * ∑ k ∈ range (N+1), (k:ℝ) * B k * (x⁻¹) ^ (2*k))
    (f' := W) (a := r) (b := R)
    (fun x hx => by
      rw [uIcc_of_le hrR.le] at hx
      exact radial_hasDerivAt B _ (hr0.trans_le hx.1).ne')
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hrR.le])
  rw [hFTC]
  simp only [hB, mul_sub, sum_sub_distrib]
  ring

end Springer
