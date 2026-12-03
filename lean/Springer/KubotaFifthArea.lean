/-
The area inequality for an odd Laurent polynomial of a shifted univalent map whose image is disjoint from its
inversion in a circle: if `U(z) = z + E(1/z)` is analytic and univalent in the exterior, avoids `0`, and satisfies
`U(z₁) * U(z₂) ≠ -v²/4`, and `Φ` is a Laurent polynomial of degree at most 3 with `Φ(-v²/(4w)) = -Φ(w)` such that
`Φ(U(z)) = Q(z) + H(1/z)`, then `Σ k |h_k|² ≤ Σ n |q_n|²`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaFinal

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer
namespace KubotaFifthArea

/-! ### Odd Laurent polynomials under `w ↦ -v² / (4w)` -/

/-- The six nonzero exponents `{-3, -2, -1, 1, 2, 3}`. -/
def laurentExps : Finset ℤ := {-3, -2, -1, 1, 2, 3}

/-- The coefficient of `w^k` in `∑_{m=1}^3 c_m (w^m - (-v²/4)^m w^{-m})`. -/
def oddCoeff (v : ℝ) (c₁ c₂ c₃ : ℂ) (k : ℤ) : ℂ :=
  let α : ℂ := -(((v : ℂ) ^ 2) / 4)
  if k = 1 then c₁
  else if k = 2 then c₂
  else if k = 3 then c₃
  else if k = -1 then -(c₁ * α)
  else if k = -2 then -(c₂ * α ^ 2)
  else if k = -3 then -(c₃ * α ^ 3)
  else 0

/-- The odd Laurent polynomial `Φ(w) = ∑_{k ∈ S} a_k w^k`. -/
def oddEval (v : ℝ) (c₁ c₂ c₃ : ℂ) (w : ℂ) : ℂ :=
  ∑ k ∈ laurentExps, oddCoeff v c₁ c₂ c₃ k * w ^ k

/-- The derivative `Φ'(w) = ∑_{k ∈ S} k a_k w^{k-1}`. -/
def oddDeriv (v : ℝ) (c₁ c₂ c₃ : ℂ) (w : ℂ) : ℂ :=
  ∑ k ∈ laurentExps, (k : ℂ) * oddCoeff v c₁ c₂ c₃ k * w ^ (k - 1)

/-- The inversion `τ(w) = -v² / (4w)`. -/
def invMap (v : ℝ) (w : ℂ) : ℂ := -(((v : ℂ) ^ 2) / 4) / w

theorem oddEval_explicit (v : ℝ) (c₁ c₂ c₃ w : ℂ) :
    oddEval v c₁ c₂ c₃ w =
      c₁ * (w - (-(v : ℂ) ^ 2 / 4) * w⁻¹)
      + c₂ * (w ^ 2 - (-(v : ℂ) ^ 2 / 4) ^ 2 * (w ^ 2)⁻¹)
      + c₃ * (w ^ 3 - (-(v : ℂ) ^ 2 / 4) ^ 3 * (w ^ 3)⁻¹) := by
  simp only [oddEval, laurentExps, oddCoeff, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton]
  norm_num
  ring

theorem oddEval_hasDerivAt (v : ℝ) (c₁ c₂ c₃ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (oddEval v c₁ c₂ c₃) (oddDeriv v c₁ c₂ c₃ w) w := by
  unfold oddEval oddDeriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hasDerivAt_zpow k w (Or.inl hw)).const_mul (oddCoeff v c₁ c₂ c₃ k)
  refine h.congr_deriv ?_
  ring

theorem oddDeriv_continuousOn (v : ℝ) (c₁ c₂ c₃ : ℂ) :
    ContinuousOn (oddDeriv v c₁ c₂ c₃) {w : ℂ | w ≠ 0} := by
  unfold oddDeriv
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact continuousOn_const.mul (continuousOn_id.zpow₀ (k - 1) fun w hw => Or.inl hw)

theorem oddEval_invMap {v : ℝ} (hv : 0 < v) (c₁ c₂ c₃ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    oddEval v c₁ c₂ c₃ (invMap v w) = -oddEval v c₁ c₂ c₃ w := by
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h1 := oddEval_explicit v c₁ c₂ c₃ w
  have h2 := oddEval_explicit v c₁ c₂ c₃ (invMap v w)
  rw [h1, h2]
  unfold invMap
  field_simp [hvc, hw]
  ring

theorem invMap_hasDerivAt (v : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (invMap v) (-(-(((v : ℂ) ^ 2) / 4) / w ^ 2)) w := by
  have h := (hasDerivAt_inv hw).const_mul (-(((v : ℂ) ^ 2) / 4))
  have e : invMap v = fun z => (-(((v : ℂ) ^ 2) / 4)) * z⁻¹ := by
    funext z; simp [invMap, div_eq_mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  ring

theorem oddDeriv_invMap_norm {v : ℝ} (hv : 0 < v) (c₁ c₂ c₃ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ‖oddDeriv v c₁ c₂ c₃ (invMap v w)‖ * ‖-(-(((v : ℂ) ^ 2) / 4) / w ^ 2)‖
      = ‖oddDeriv v c₁ c₂ c₃ w‖ := by
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hi0 : invMap v w ≠ 0 := by
    simp only [invMap]
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hvc) (by norm_num))) hw
  have h1 : HasDerivAt (fun z => oddEval v c₁ c₂ c₃ (invMap v z))
      (oddDeriv v c₁ c₂ c₃ (invMap v w) * (-(-(((v : ℂ) ^ 2) / 4) / w ^ 2))) w :=
    (oddEval_hasDerivAt v c₁ c₂ c₃ hi0).comp w (invMap_hasDerivAt v hw)
  have h2 : HasDerivAt (fun z => -oddEval v c₁ c₂ c₃ z) (-oddDeriv v c₁ c₂ c₃ w) w :=
    (oddEval_hasDerivAt v c₁ c₂ c₃ hw).neg
  have heq : (fun z => oddEval v c₁ c₂ c₃ (invMap v z)) =ᶠ[𝓝 w] (fun z => -oddEval v c₁ c₂ c₃ z) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact oddEval_invMap hv c₁ c₂ c₃ hz
  have hder := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [← norm_mul, hder, norm_neg]

/-! ### Lower bound on an annulus from the Laurent splitting -/

/-- A shifted exterior map `U(z) = z + E(1/z)` that avoids `0` and whose image is disjoint from its `τ`-image. -/
structure ShiftedUnivalent (U E : ℂ → ℂ) (v : ℝ) : Prop where
  vpos : 0 < v
  analytic : AnalyticOnNhd ℂ U exterior
  univalent : InjOn U exterior
  rem_analytic : AnalyticOnNhd ℂ E disc
  eq_add : ∀ z ∈ exterior, U z = z + E z⁻¹
  nonzero : ∀ z ∈ exterior, U z ≠ 0
  disjoint_inv : ∀ z₁ ∈ exterior, ∀ z₂ ∈ exterior, U z₁ * U z₂ ≠ -(((v : ℂ) ^ 2) / 4)

/-- The Laurent splitting of `Φ(U(z)) = Q(z) + H(1/z)`. -/
structure OddLaurentSplit (U : ℂ → ℂ) (v : ℝ) (c₁ c₂ c₃ : ℂ) (Q : ℂ[X]) (H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H disc
  zero : H 0 = 0
  split : ∀ z ∈ exterior, oddEval v c₁ c₂ c₃ (U z) = Q.eval z + H z⁻¹

private theorem odd_split_hasDerivAt {U E : ℂ → ℂ} {v : ℝ} {c₁ c₂ c₃ : ℂ} {Q : ℂ[X]} {H : ℂ → ℂ}
    (hU : ShiftedUnivalent U E v) (h : OddLaurentSplit U v c₁ c₂ c₃ Q H)
    {N : ℕ} (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    oddDeriv v c₁ c₂ c₃ (U z) * deriv U z = z ^ (N - 1) * splitDerivative Q H N z⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hzi : z⁻¹ ∈ disc := mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have h1 : HasDerivAt (fun x => oddEval v c₁ c₂ c₃ (U x)) (oddDeriv v c₁ c₂ c₃ (U z) * deriv U z) z :=
    (oddEval_hasDerivAt v c₁ c₂ c₃ (hU.nonzero z hz)).comp z (hU.analytic z hz).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun x => Q.eval x + H x⁻¹)
      (Q.derivative.eval z + deriv H z⁻¹ * (-(z ^ 2)⁻¹)) z :=
    (Q.hasDerivAt z).add ((h.analytic _ hzi).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz0))
  have heq : (fun x => oddEval v c₁ c₂ c₃ (U x)) =ᶠ[𝓝 z] fun x => Q.eval x + H x⁻¹ :=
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
        rw [mul_pow]; ring
      rw [this, mul_inv_cancel₀ hz0, one_pow, one_mul, pow_two, mul_inv]
    rw [← e]
    ring

private theorem odd_annulus_lower {U E : ℂ → ℂ} {v : ℝ} {c₁ c₂ c₃ : ℂ} {Q : ℂ[X]} {H : ℂ → ℂ}
    (hU : ShiftedUnivalent U E v) (h : OddLaurentSplit U v c₁ c₂ c₃ Q H)
    {N : ℕ} (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) {r R : ℝ} (hr : 1 < r) (hrR : r < R) (M : ℕ) :
    ENNReal.ofReal (π * ((∑ n ∈ range (N+1), (n:ℝ) * ‖Q.coeff n‖ ^ 2 * (R ^ (2*n) - r ^ (2*n)))
        + ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * ((r⁻¹) ^ (2*k) - (R⁻¹) ^ (2*k))))
      ≤ ∫⁻ w in U '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R},
          ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  set V := splitDerivative Q H N with hV
  have hAm : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet).inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet)
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hVc : ContinuousOn V disc := (splitDerivative_analytic h.analytic Q N).continuousOn
  set L : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv U z)).restrictScalars ℝ with hLdef
  have hL : ∀ z ∈ A, HasFDerivWithinAt U (L z) A z := fun z hz =>
    ((hU.analytic z (hAe hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have cov : ∫⁻ w in U '' A, ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2)
      = ∫⁻ z in A, ENNReal.ofReal (‖z ^ (N - 1) * V z⁻¹‖ ^ 2) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm hL (hU.univalent.mono hAe)]
    refine setLIntegral_congr_fun hAm (fun z hz => ?_)
    have hdet : (L z).det = Complex.normSq (deriv U z) := by
      change LinearMap.det (LinearMap.restrictScalars ℝ
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv U z)) : ℂ →ₗ[ℂ] ℂ)) = _
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
      simp
    rw [hdet, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← mul_pow, ← norm_mul, mul_comm (deriv U z), odd_split_hasDerivAt hU h hN hN1 (hAe hz)]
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
      simp only [Complex.polarCoord_symm_apply]; fun_prop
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
      congr 1; ring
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
      rw [eq_div_iff hρ0.ne', ← pow_succ]; congr 1; omega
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
      have e : ρ ^ (2*n) = ρ ^ (2*n - 1) * ρ := by rw [← pow_succ]; congr 1; omega
      rw [e]; push_cast; field_simp
    have d2 : HasDerivAt (fun x : ℝ => ∑ k ∈ range (M+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 * (x⁻¹) ^ (2*k))
        (∑ k ∈ range (M+1), -(2 / ρ) * ((k:ℝ)^2 * ‖taylorCoeff H k‖ ^ 2 * (ρ⁻¹) ^ (2*k))) ρ := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := ((hasDerivAt_inv hρ0).pow (2*k)).const_mul ((k:ℝ) * ‖taylorCoeff H k‖ ^ 2)
      refine this.congr_deriv ?_
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      have e : (ρ⁻¹) ^ (2*k) = (ρ⁻¹) ^ (2*k - 1) * ρ⁻¹ := by rw [← pow_succ]; congr 1; omega
      rw [e]; push_cast; field_simp
    have := (d1.sub d2).const_mul π
    refine this.congr_deriv ?_
    simp only [hW, ← mul_sum]; ring
  have hint : IntervalIntegrable W volume r R := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hrR.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [hΦ, mul_sub, sum_sub_distrib]
  ring

/-! ### Symmetry under inversion `τ(w) = -v² / (4w)` -/

private theorem invMap_invol {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : w ≠ 0) :
    invMap v (invMap v w) = w := by
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [invMap]
  field_simp [hvc, hw]

private theorem invMap_norm {v : ℝ} (hv : 0 < v) (w : ℂ) :
    ‖invMap v w‖ = v ^ 2 / (4 * ‖w‖) := by
  simp only [invMap, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le,
    RCLike.norm_ofNat]
  ring

private theorem invMap_area_eq {v : ℝ} (hv : 0 < v) (c₁ c₂ c₃ : ℂ) {S : Set ℂ}
    (hSm : MeasurableSet S) (hS0 : ∀ w ∈ S, w ≠ 0) :
    ∫⁻ w in invMap v '' S, ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2)
      = ∫⁻ w in S, ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2) := by
  set L : ℂ → (ℂ →L[ℝ] ℂ) := fun w =>
    (ContinuousLinearMap.toSpanSingleton ℂ (-(-(((v : ℂ) ^ 2) / 4) / w ^ 2))).restrictScalars ℝ with hLdef
  have hL : ∀ w ∈ S, HasFDerivWithinAt (invMap v) (L w) S w := fun w hw =>
    ((invMap_hasDerivAt v (hS0 w hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn (invMap v) S := by
    intro w₁ hw₁ w₂ hw₂ h
    have e := congrArg (invMap v) h
    rwa [invMap_invol hv (hS0 w₁ hw₁), invMap_invol hv (hS0 w₂ hw₂)] at e
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hL hinj]
  refine setLIntegral_congr_fun hSm fun w hw => ?_
  have hdet : (L w).det = Complex.normSq (-(-(((v : ℂ) ^ 2) / 4) / w ^ 2)) := by
    change LinearMap.det (LinearMap.restrictScalars ℝ
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(-(((v : ℂ) ^ 2) / 4) / w ^ 2))) : ℂ →ₗ[ℂ] ℂ)) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
    simp
  rw [hdet, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, mul_comm ‖-(-(((v : ℂ) ^ 2) / 4) / w ^ 2)‖, oddDeriv_invMap_norm hv c₁ c₂ c₃ (hS0 w hw)]

private theorem area_eq_outer_half {v : ℝ} (hv : 0 < v) (c₁ c₂ c₃ : ℂ) {A₁ : Set ℂ}
    (hA₁o : IsOpen A₁) (hA₁0 : ∀ w ∈ A₁, w ≠ 0)
    (hdisj : Disjoint A₁ (invMap v '' A₁)) :
    ∫⁻ w in A₁, ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2)
      = ∫⁻ w in (A₁ ∪ invMap v '' A₁) ∩ {w : ℂ | v / 2 < ‖w‖},
          ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2) := by
  set f : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2) with hf
  set A₂ := invMap v '' A₁ with hA₂
  set W := A₁ ∪ A₂ with hW
  set Wp := W ∩ {w : ℂ | v / 2 < ‖w‖} with hWp
  set Wm := W ∩ {w : ℂ | ‖w‖ < v / 2} with hWm
  have hA₁m : MeasurableSet A₁ := hA₁o.measurableSet
  have hA₂o : IsOpen A₂ := by
    have hcont : ContinuousOn (invMap v) {w : ℂ | w ≠ 0} := by
      unfold invMap
      exact continuousOn_const.div continuousOn_id fun w hw => hw
    have heq : A₂ = {w : ℂ | w ≠ 0} ∩ invMap v ⁻¹' A₁ := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
        have hx0 := hA₁0 x hx
        have hw0 : invMap v x ≠ 0 := by
          simp only [invMap]
          exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hvc) (by norm_num))) hx0
        exact ⟨hw0, by rw [Set.mem_preimage, invMap_invol hv hx0]; exact hx⟩
      · rintro ⟨hw0, hw⟩
        exact ⟨invMap v w, hw, invMap_invol hv hw0⟩
    rw [heq]
    exact hcont.isOpen_inter_preimage isOpen_ne hA₁o
  have hA₂m : MeasurableSet A₂ := hA₂o.measurableSet
  have hW0 : ∀ w ∈ W, w ≠ 0 := by
    rintro w (hw | ⟨x, hx, rfl⟩)
    · exact hA₁0 w hw
    · have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      simp only [invMap]
      exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hvc) (by norm_num))) (hA₁0 x hx)
  have hWpm : MeasurableSet Wp := (hA₁m.union hA₂m).inter (isOpen_lt continuous_const continuous_norm).measurableSet
  have hWmm : MeasurableSet Wm := (hA₁m.union hA₂m).inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hAeq : ∫⁻ w in A₂, f w = ∫⁻ w in A₁, f w := invMap_area_eq hv c₁ c₂ c₃ hA₁m hA₁0
  have hWsum : ∫⁻ w in W, f w = 2 * ∫⁻ w in A₁, f w := by
    rw [hW, lintegral_union hA₂m hdisj, hAeq, two_mul]
  have him : invMap v '' Wp = Wm := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxW, hxnorm⟩, rfl⟩
      have hx0 := hW0 x hxW
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxn : v / 2 < ‖x‖ := hxnorm
      refine ⟨?_, ?_⟩
      · rcases hxW with hx1 | ⟨y, hy1, rfl⟩
        · exact Or.inr ⟨x, hx1, rfl⟩
        · rw [invMap_invol hv (hA₁0 y hy1)]; exact Or.inl hy1
      · change ‖invMap v x‖ < v / 2
        rw [invMap_norm hv, div_lt_iff₀ (by positivity)]
        nlinarith
    · rintro ⟨hwW, hwnorm⟩
      have hw0 := hW0 w hwW
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwn : ‖w‖ < v / 2 := hwnorm
      refine ⟨invMap v w, ⟨?_, ?_⟩, invMap_invol hv hw0⟩
      · rcases hwW with hw1 | ⟨y, hy1, rfl⟩
        · exact Or.inr ⟨w, hw1, rfl⟩
        · rw [invMap_invol hv (hA₁0 y hy1)]; exact Or.inl hy1
      · change v / 2 < ‖invMap v w‖
        rw [invMap_norm hv, lt_div_iff₀ (by positivity)]
        nlinarith
  have hWmeq : ∫⁻ w in Wm, f w = ∫⁻ w in Wp, f w := by
    rw [← him]
    exact invMap_area_eq hv c₁ c₂ c₃ hWpm fun w hw => hW0 w hw.1
  have hsph : volume {w : ℂ | ‖w‖ = v / 2} = 0 := by
    have e : {w : ℂ | ‖w‖ = v / 2} = Metric.sphere (0 : ℂ) (v / 2) := by
      ext w; simp [Metric.mem_sphere]
    rw [e]
    exact Measure.addHaar_sphere volume (0 : ℂ) (v / 2)
  have hWae : (W : Set ℂ) =ᵐ[volume] (Wp ∪ Wm : Set ℂ) := by
    have hns : ∀ᵐ w : ℂ, ‖w‖ ≠ v / 2 := (measure_eq_zero_iff_ae_notMem.mp hsph).mono fun w hw => hw
    filter_upwards [hns] with w hw
    simp only [hWp, hWm, Set.mem_union, mem_inter_iff, Set.mem_ofPred_eq, eq_iff_iff]
    constructor
    · intro hwW
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · exact Or.inr ⟨hwW, hlt⟩
      · exact Or.inl ⟨hwW, hgt⟩
    · rintro (⟨hwW, _⟩ | ⟨hwW, _⟩) <;> exact hwW
  have hdisjpm : Disjoint Wp Wm := by
    rw [Set.disjoint_left]
    intro w h1 h2
    have ha : v / 2 < ‖w‖ := h1.2
    have hb : ‖w‖ < v / 2 := h2.2
    linarith
  have hWsum2 : ∫⁻ w in W, f w = 2 * ∫⁻ w in Wp, f w := by
    rw [setLIntegral_congr hWae, lintegral_union hWmm hdisjpm, hWmeq, two_mul]
  have h2eq : 2 * ∫⁻ w in A₁, f w = 2 * ∫⁻ w in Wp, f w := hWsum.symm.trans hWsum2
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2eq

/-! ### Swept region for a shifted map `U(z) = z + E(1/z)` -/

private structure ShiftedGoodRadius (U E : ℂ → ℂ) (v R : ℝ) : Prop where
  one_lt : 1 < R
  v_lt : v < R
  small : ∀ θ : ℝ, ‖E (((R : ℂ) * Complex.exp (θ * I))⁻¹)‖ ≤ R / 2
  turning : ∀ θ : ℝ, 0 < (conj (U ((R : ℂ) * Complex.exp (θ * I)))
    * (deriv U ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I) * I))).im

private theorem eventually_shiftedGoodRadius {U E : ℂ → ℂ} {v : ℝ}
    (hU : ShiftedUnivalent U E v) : ∀ᶠ R : ℝ in atTop, ShiftedGoodRadius U E v R := by
  have hball : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ disc := fun w hw =>
    mem_disc_of_norm_lt (by linarith [mem_closedBall_zero_iff.mp hw])
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hU.rem_analytic.continuousOn.mono hball)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hU.rem_analytic.deriv.continuousOn.mono hball)
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := Metric.mem_closedBall_self (by norm_num)
  have p1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 h0)
  have p2 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 h0)
  filter_upwards [eventually_ge_atTop (max (v + 1) (2 + 2 * M1 + M2 + M1 * M2))] with R hR
  have hRv : v < R := by linarith [le_of_max_le_left hR]
  have hRM : 2 + 2 * M1 + M2 + M1 * M2 ≤ R := le_of_max_le_right hR
  have p3 : 0 ≤ M1 * M2 := mul_nonneg p1 p2
  have hR1 : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have mem : ∀ θ : ℝ, ((R : ℂ) * Complex.exp (θ * I))⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    intro θ
    rw [mem_closedBall_zero_iff, norm_inv, norm_circle hR0, one_div]
    exact inv_anti₀ two_pos (by linarith)
  refine ⟨hR1, hRv, fun θ => (hM1 _ (mem θ)).trans (by linarith), fun θ => ?_⟩
  set z : ℂ := (R : ℂ) * Complex.exp (θ * I) with hz
  have hzn : ‖z‖ = R := norm_circle hR0 θ
  have hz1 : 1 < ‖z‖ := by rw [hzn]; exact hR1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  set e := E z⁻¹ with he
  have hUeq : U z = z + e := hU.eq_add z hz1
  have hUd : deriv U z = 1 - deriv E z⁻¹ / z ^ 2 := by
    have d1 : HasDerivAt (fun x => x + E x⁻¹) (1 + deriv E z⁻¹ * (-(z ^ 2)⁻¹)) z :=
      (hasDerivAt_id z).add ((hU.rem_analytic _ (hball (mem θ))).differentiableAt.hasDerivAt.comp z
        (hasDerivAt_inv hz0))
    have heq : U =ᶠ[𝓝 z] fun x => x + E x⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_exterior.mem_nhds hz1) fun x hx => hU.eq_add x hx
    rw [(d1.congr_of_eventuallyEq heq).deriv]
    ring
  have h1 : ‖e‖ ≤ M1 := hM1 _ (mem θ)
  have h2 : ‖deriv E z⁻¹‖ ≤ M2 := hM2 _ (mem θ)
  set q : ℂ := conj e * z - conj z * (deriv E z⁻¹ / z) - conj e * (deriv E z⁻¹ / z) with hq
  have hmain : conj (U z) * (deriv U z * (z * I)) = ((R ^ 2 : ℝ) : ℂ) * I + q * I := by
    have hzz : conj z * z = ((R ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', hzn, Complex.ofReal_pow]
    rw [hUeq, hUd, map_add]
    have hcalc : (conj z + conj e) * ((1 - deriv E z⁻¹ / z ^ 2) * (z * I))
        = (conj z * z) * I + (conj e * z - conj z * (deriv E z⁻¹ / z) - conj e * (deriv E z⁻¹ / z)) * I := by
      field_simp [hz0]; ring
    rw [hcalc, hzz, hq]
  have him : (conj (U z) * (deriv U z * (z * I))).im = R ^ 2 + q.re := by
    rw [hmain, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hqn : ‖q‖ ≤ M1 * R + M2 + M1 * M2 / R := by
    have hn1 : ‖conj e * z‖ ≤ M1 * R := by
      rw [norm_mul, Complex.norm_conj, hzn]
      exact mul_le_mul_of_nonneg_right h1 hR0.le
    have hn2 : ‖conj z * (deriv E z⁻¹ / z)‖ ≤ M2 := by
      rw [norm_mul, Complex.norm_conj, norm_div, hzn, mul_div_cancel₀ _ hR0.ne']
      exact h2
    have hn3 : ‖conj e * (deriv E z⁻¹ / z)‖ ≤ M1 * M2 / R := by
      rw [norm_mul, Complex.norm_conj, norm_div, hzn, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) p1) hR0.le
    have t1 := norm_sub_le (conj e * z - conj z * (deriv E z⁻¹ / z)) (conj e * (deriv E z⁻¹ / z))
    have t2 := norm_sub_le (conj e * z) (conj z * (deriv E z⁻¹ / z))
    linarith
  have hqre : -‖q‖ ≤ q.re := (abs_le.mp (Complex.abs_re_le_norm q)).1
  have hdiv : M1 * M2 / R ≤ M1 * M2 := div_le_self p3 hR1.le
  rw [him]
  nlinarith

private def sCurve (U : ℂ → ℂ) (R θ : ℝ) : ℂ := U ((R : ℂ) * Complex.exp (θ * I))

private def sVel (U : ℂ → ℂ) (R θ : ℝ) : ℂ :=
  deriv U ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I) * I)

private def sArg (E : ℂ → ℂ) (R θ : ℝ) : ℝ :=
  θ + (Complex.log (1 + E (((R : ℂ) * Complex.exp (θ * I))⁻¹)
    * (((R : ℂ) * Complex.exp (θ * I))⁻¹))).im

private theorem sCurve_hasDerivAt {U E : ℂ → ℂ} {v : ℝ} (hU : ShiftedUnivalent U E v)
    {R : ℝ} (hR : 1 < R) (θ : ℝ) : HasDerivAt (sCurve U R) (sVel U R θ) θ := by
  have hm : (R : ℂ) * Complex.exp (θ * I) ∈ exterior := by
    change 1 < ‖(R : ℂ) * Complex.exp (θ * I)‖
    rwa [norm_circle (zero_lt_one.trans hR)]
  exact (hU.analytic _ hm).differentiableAt.hasDerivAt.comp θ (circle_hasDerivAt R θ)

private theorem sVel_continuous {U E : ℂ → ℂ} {v : ℝ} (hU : ShiftedUnivalent U E v)
    {R : ℝ} (hR : 1 < R) : Continuous (sVel U R) := by
  have hm : ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) ∈ exterior := fun θ => by
    change 1 < ‖(R : ℂ) * Complex.exp (θ * I)‖
    rwa [norm_circle (zero_lt_one.trans hR)]
  have hc : Continuous fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I) := by fun_prop
  exact (hU.analytic.deriv.continuousOn.comp_continuous hc hm).mul (hc.mul continuous_const)

private theorem sCurve_periodic (U : ℂ → ℂ) (R θ : ℝ) : sCurve U R (θ + 2 * π) = sCurve U R θ := by
  unfold sCurve; congr 2; push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem s_factor {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) (θ : ℝ) :
    sCurve U R θ = (R : ℂ) * Complex.exp (θ * I)
        * (1 + E (((R : ℂ) * Complex.exp (θ * I))⁻¹) * (((R : ℂ) * Complex.exp (θ * I))⁻¹))
      ∧ 0 < (1 + E (((R : ℂ) * Complex.exp (θ * I))⁻¹)
          * (((R : ℂ) * Complex.exp (θ * I))⁻¹)).re
      ∧ R / 2 ≤ ‖sCurve U R θ‖ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set z : ℂ := (R : ℂ) * Complex.exp (θ * I) with hz
  have hzn : ‖z‖ = R := norm_circle hR0 θ
  have hz1 : 1 < ‖z‖ := by rw [hzn]; exact h.one_lt
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  set e := E z⁻¹ with he
  have hU' : sCurve U R θ = z + e := hU.eq_add z hz1
  have small : ‖e‖ ≤ R / 2 := h.small θ
  have hw : ‖e * z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_inv, hzn, ← div_eq_mul_inv, div_le_iff₀ hR0]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hU']; field_simp
  · rw [Complex.add_re, Complex.one_re]
    have := (abs_le.mp ((Complex.abs_re_le_norm (e * z⁻¹)).trans hw)).1; linarith
  · rw [hU']
    have := norm_sub_norm_le z (-e)
    rw [sub_neg_eq_add, norm_neg, hzn] at this; linarith

private theorem s_polar {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) (θ : ℝ) :
    sCurve U R θ = (‖sCurve U R θ‖ : ℂ) * Complex.exp ((sArg E R θ : ℂ) * I) := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  obtain ⟨hf, hre, _⟩ := s_factor hU h θ
  set w : ℂ := E (((R : ℂ) * Complex.exp (θ * I))⁻¹) * (((R : ℂ) * Complex.exp (θ * I))⁻¹) with hw
  have h1 : (1 : ℂ) + w = (‖1 + w‖ : ℂ) * Complex.exp (((Complex.log (1 + w)).im : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 + w)]
    rw [Complex.log_im]
  have hn : ‖sCurve U R θ‖ = R * ‖1 + w‖ := by rw [hf, norm_mul, norm_circle hR0]
  rw [hn]
  conv_lhs => rw [hf, h1]
  have : sArg E R θ = θ + (Complex.log (1 + w)).im := rfl
  rw [this]; push_cast; rw [add_mul, Complex.exp_add]; ring

private theorem sArg_hasDerivAt {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) (θ : ℝ) :
    HasDerivAt (sArg E R) (sVel U R θ / sCurve U R θ).im θ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set w : ℝ → ℂ := fun x => sCurve U R x / ((R : ℂ) * Complex.exp (x * I)) - 1 with hw
  have hne : ∀ x : ℝ, (R : ℂ) * Complex.exp (x * I) ≠ 0 := fun x =>
    mul_ne_zero (by exact_mod_cast hR0.ne') (Complex.exp_ne_zero _)
  have hww : ∀ x : ℝ, E (((R : ℂ) * Complex.exp (x * I))⁻¹)
      * (((R : ℂ) * Complex.exp (x * I))⁻¹) = w x := by
    intro x
    have := (s_factor hU h x).1
    simp only [hw]
    rw [this, mul_div_cancel_left₀ _ (hne x), add_sub_cancel_left]
  have hre : 0 < (1 + w θ).re := by rw [← hww]; exact (s_factor hU h θ).2.1
  have hγ0 : sCurve U R θ ≠ 0 := norm_pos_iff.mp (by linarith [(s_factor hU h θ).2.2])
  have dw : HasDerivAt (fun x => 1 + w x)
      ((sVel U R θ - sCurve U R θ * I) / ((R : ℂ) * Complex.exp (θ * I))) θ := by
    have d := (((sCurve_hasDerivAt hU h.one_lt θ).div (circle_hasDerivAt R θ) (hne θ)).sub_const
      1).const_add 1
    refine d.congr_deriv ?_
    have := hne θ; field_simp
  have dl := dw.clog_real (Or.inl hre)
  have di : HasDerivAt (fun x => (Complex.log (1 + w x)).im)
      (sVel U R θ / sCurve U R θ - I).im θ := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ dl
    refine this.congr_deriv ?_
    change ((_ / ((R : ℂ) * Complex.exp (θ * I))) / (1 + w θ)).im = _
    congr 1
    have e : 1 + w θ = sCurve U R θ / ((R : ℂ) * Complex.exp (θ * I)) := by simp only [hw]; ring
    have := hne θ; rw [e]; field_simp
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    exact mul_div_cancel_right₀ _ hRc
  have := (hasDerivAt_id θ).add di
  have hfun : sArg E R = fun x => x + (Complex.log (1 + w x)).im := by funext x; simp only [sArg, hww]
  rw [hfun]
  refine this.congr_deriv ?_
  rw [Complex.sub_im, Complex.I_im]; ring

private theorem sArg_strictMono {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) : StrictMono (sArg E R) := by
  refine strictMono_of_deriv_pos fun θ => ?_
  rw [(sArg_hasDerivAt hU h θ).deriv, Complex.div_im]
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  have hγ0 : sCurve U R θ ≠ 0 := norm_pos_iff.mp (by linarith [(s_factor hU h θ).2.2])
  have hn := Complex.normSq_pos.mpr hγ0
  have ht : 0 < (conj (sCurve U R θ) * sVel U R θ).im := h.turning θ
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at ht
  rw [div_sub_div_same]
  refine div_pos ?_ hn; linarith

private theorem sArg_add (E : ℂ → ℂ) (R θ : ℝ) : sArg E R (θ + 2 * π) = sArg E R θ + 2 * π := by
  have e : (R : ℂ) * Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = (R : ℂ) * Complex.exp (θ * I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold sArg; rw [e]; ring

private def sSweep (U : ℂ → ℂ) (R : ℝ) (p : ℂ) : ℂ := (p.re : ℂ) * sCurve U R p.im
private def sSwept (U : ℂ → ℂ) (R : ℝ) : Set ℂ := insert 0 (sSweep U R '' sweepDomain)

private theorem s_ray {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) {w : ℂ} (hw : w ≠ 0) :
    ∃ θ ∈ Ioc (-π) π, w = ((‖w‖ / ‖sCurve U R θ‖ : ℝ) : ℂ) * sCurve U R θ := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  set φ := sArg E R with hφ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun θ => (sArg_hasDerivAt hU h θ).continuousAt
  have h2 : φ π = φ (-π) + 2 * π := by
    have := sArg_add E R (-π); rwa [show -π + 2 * π = π by ring] at this
  set α := toIocMod Real.two_pi_pos (φ (-π)) w.arg with hα
  have hmem : α ∈ Ioc (φ (-π)) (φ π) := by rw [h2]; exact toIocMod_mem_Ioc _ _ _
  obtain ⟨θ, hθ, hθα⟩ := intermediate_value_Ioc (by linarith [Real.pi_pos]) hc.continuousOn hmem
  refine ⟨θ, hθ, ?_⟩
  have hn : ‖sCurve U R θ‖ ≠ 0 := by linarith [(s_factor hU h θ).2.2]
  have hexp : Complex.exp ((φ θ : ℂ) * I) = Complex.exp ((w.arg : ℂ) * I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIocDiv Real.two_pi_pos (φ (-π)) w.arg, ?_⟩
    have e : φ θ = w.arg - toIocDiv Real.two_pi_pos (φ (-π)) w.arg • (2 * π) := by
      rw [hθα, hα, ← self_sub_toIocDiv_zsmul]
    rw [e, zsmul_eq_mul]; push_cast; ring
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  conv_rhs => arg 2; rw [s_polar hU h θ]
  rw [← hexp]
  have hnc : (‖sCurve U R θ‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hnc]

private theorem s_small_mem_swept {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) {w : ℂ} (hw : ‖w‖ ≤ R / 2) : w ∈ sSwept U R := by
  by_cases h0 : w = 0
  · exact h0 ▸ mem_insert _ _
  obtain ⟨θ, hθ, e⟩ := s_ray hU h h0
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  have hn : 0 < ‖sCurve U R θ‖ := by linarith [(s_factor hU h θ).2.2]
  set x : ℝ := ‖w‖ / ‖sCurve U R θ‖ with hx
  refine mem_insert_of_mem _ ⟨(x : ℂ) + (θ : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : ((x : ℂ) + (θ : ℂ) * I).re = x := by simp
    rw [this]
    exact ⟨div_pos (norm_pos_iff.mpr h0) hn, (div_le_one hn).mpr (hw.trans (s_factor hU h θ).2.2)⟩
  · have : ((x : ℂ) + (θ : ℂ) * I).im = θ := by simp
    rwa [this]
  · have h1 : ((x : ℂ) + (θ : ℂ) * I).re = x := by simp
    have h2 : ((x : ℂ) + (θ : ℂ) * I).im = θ := by simp
    rw [sSweep, h1, h2]; exact e.symm

private theorem s_swept_star {U : ℂ → ℂ} {R : ℝ} {w : ℂ} {s : ℝ} (hs : 1 ≤ s)
    (h : (s : ℂ) * w ∈ sSwept U R) : w ∈ sSwept U R := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  rcases h with h | ⟨p, ⟨hp1, hp2⟩, e⟩
  · exact (mul_eq_zero.mp h).resolve_left hsc ▸ mem_insert _ _
  refine mem_insert_of_mem _ ⟨((p.re / s : ℝ) : ℂ) + (p.im : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : (((p.re / s : ℝ) : ℂ) + (p.im : ℂ) * I).re = p.re / s := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [this]
    exact ⟨div_pos hp1.1 hs0, (div_le_one hs0).mpr (hp1.2.trans hs)⟩
  · have : (((p.re / s : ℝ) : ℂ) + (p.im : ℂ) * I).im = p.im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rwa [this]
  · have h1 : (((p.re / s : ℝ) : ℂ) + (p.im : ℂ) * I).re = p.re / s := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have h2 : (((p.re / s : ℝ) : ℂ) + (p.im : ℂ) * I).im = p.im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [sSweep, h1, h2]
    unfold sSweep at e; push_cast; field_simp; rw [e]

private theorem s_circle_mem_swept {U : ℂ → ℂ} {R : ℝ} {z : ℂ} (hz : ‖z‖ = R) :
    U z ∈ sSwept U R := by
  refine mem_insert_of_mem _ ⟨1 + (z.arg : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have : (1 + (z.arg : ℂ) * I).re = 1 := by simp
    rw [this]; exact ⟨one_pos, le_rfl⟩
  · have : (1 + (z.arg : ℂ) * I).im = z.arg := by simp
    rw [this]; exact Complex.arg_mem_Ioc z
  · have h1 : (1 + (z.arg : ℂ) * I).re = 1 := by simp
    have h2 : (1 + (z.arg : ℂ) * I).im = z.arg := by simp
    rw [sSweep, h1, h2, Complex.ofReal_one, one_mul, sCurve, ← hz, Complex.norm_mul_exp_arg_mul_I]

private theorem s_isOpen_image {U E : ℂ → ℂ} {v : ℝ} (hU : ShiftedUnivalent U E v)
    {A : Set ℂ} (hA : IsOpen A) (hAe : A ⊆ exterior) : IsOpen (U '' A) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  rcases (hU.analytic z (hAe hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ x in 𝓝[≠] z, U x = U z ∧ x ∈ exterior :=
      (h.and (isOpen_exterior.eventually_mem (hAe hz))).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, ⟨hx, hxe⟩, hne⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hne (hU.univalent hxe (hAe hz) hx)
  · exact h (image_mem_map (hA.mem_nhds hz))

private theorem s_annulus_subset_swept {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) {r : ℝ} (hr : 1 < r)
    (hbig : ∀ z : ℂ, ‖z‖ = r → ‖U z‖ ≤ R / 2) :
    U '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ⊆ sSwept U R := by
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  set K := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} with hK
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hKe : K ⊆ exterior := fun z hz => hr.trans_le hz.1
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hKi : IsCompact (U '' K) := hKc.image_of_continuousOn (hU.analytic.continuousOn.mono hKe)
  have hAK : U '' A ⊆ U '' K := image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩
  rintro w ⟨z, hz, rfl⟩
  by_contra hw
  have hw0 : U z ≠ 0 := hU.nonzero z (hAe hz)
  set T : Set ℝ := Ici 1 ∩ (fun s : ℝ => (s : ℂ) * U z) ⁻¹' (U '' A)ᶜ with hT
  have hTc : IsClosed T := isClosed_Ici.inter
    ((s_isOpen_image hU hAo hAe).isClosed_compl.preimage (by fun_prop))
  have hTne : T.Nonempty := by
    obtain ⟨B, hB⟩ := hKi.isBounded.exists_norm_le
    have hpos : 0 < ‖U z‖ := norm_pos_iff.mpr hw0
    refine ⟨max 1 ((B + 1) / ‖U z‖), Set.mem_Ici.mpr (le_max_left _ _), fun hmem => ?_⟩
    have h1 := hB _ (hAK hmem)
    have h2 : (B + 1) / ‖U z‖ ≤ max 1 ((B + 1) / ‖U z‖) := le_max_right _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
    rw [div_le_iff₀ hpos] at h2
    linarith
  have hTb : BddBelow T := ⟨1, fun s hs => hs.1⟩
  set s0 := sInf T with hs0
  have hmem : s0 ∈ T := hTc.csInf_mem hTne hTb
  have h1T : (1 : ℝ) ∉ T := fun h1 => h1.2 (by
    change ((1 : ℝ) : ℂ) * U z ∈ U '' A
    rw [Complex.ofReal_one, one_mul]; exact ⟨z, hz, rfl⟩)
  have hs1 : 1 < s0 := lt_of_le_of_ne hmem.1 fun e => h1T (e ▸ hmem)
  have hbelow : ∀ s ∈ Ico 1 s0, (s : ℂ) * U z ∈ U '' A := by
    intro s hs; by_contra hn; exact absurd hs.2 (not_lt.mpr (csInf_le hTb ⟨hs.1, hn⟩))
  have hclos : (s0 : ℂ) * U z ∈ closure (U '' A) :=
    map_mem_closure (f := fun s : ℝ => (s : ℂ) * U z) (by fun_prop)
      (by rw [closure_Ico hs1.ne]; exact right_mem_Icc.mpr hs1.le) hbelow
  obtain ⟨z0, hz0, e⟩ := closure_minimal hAK hKi.isClosed hclos
  have hnA : z0 ∉ A := fun hmemA => hmem.2 ⟨z0, hmemA, e⟩
  have hnot : (s0 : ℂ) * U z ∉ sSwept U R := fun hc => hw (s_swept_star hs1.le hc)
  apply hnot
  rw [← e]
  rcases hz0.1.eq_or_lt with h1 | h1
  · exact s_small_mem_swept hU h (hbig z0 h1.symm)
  rcases hz0.2.eq_or_lt with h2 | h2
  · exact s_circle_mem_swept h2
  exact (hnA ⟨h1, h2⟩).elim

private theorem sSweep_injOn {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) : InjOn (sSweep U R) sweepDomain := by
  have hR0 : 0 < R := zero_lt_one.trans h.one_lt
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ e
  have npos : ∀ θ : ℝ, 0 < ‖sCurve U R θ‖ := fun θ => by linarith [(s_factor hU h θ).2.2]
  have hm := sArg_strictMono hU h
  have e' : ((p.re * ‖sCurve U R p.im‖ : ℝ) : ℂ) * Complex.exp ((sArg E R p.im : ℂ) * I)
      = ((q.re * ‖sCurve U R q.im‖ : ℝ) : ℂ) * Complex.exp ((sArg E R q.im : ℂ) * I) := by
    unfold sSweep at e
    rw [s_polar hU h p.im, s_polar hU h q.im] at e
    push_cast; simpa only [mul_assoc] using e
  have hnorm := congrArg (‖·‖) e'
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  rw [Real.norm_of_nonneg hp1.1.le, Real.norm_of_nonneg hq1.1.le, norm_norm, norm_norm] at hnorm
  have hne : ((q.re * ‖sCurve U R q.im‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hq1.1 (npos q.im)).ne'
  rw [hnorm] at e'
  have hexp := mul_left_cancel₀ hne e'
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk' : sArg E R p.im = sArg E R q.im + k * (2 * π) := by
    have := congrArg Complex.im hk; simpa [Complex.mul_im, Complex.add_im] using this
  have h2 : sArg E R π = sArg E R (-π) + 2 * π := by
    have := sArg_add E R (-π); rwa [show -π + 2 * π = π by ring] at this
  have range : ∀ θ ∈ Ioc (-π) π, sArg E R θ ∈ Ioc (sArg E R (-π)) (sArg E R π) :=
    fun θ hθ => ⟨hm hθ.1, hm.monotone hθ.2⟩
  have r1 := range _ hp2
  have r2 := range _ hq2
  have hk0 : k = 0 := by
    have hpi := Real.two_pi_pos
    have a : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [r1.2, r2.1]
    have b : (-1) * (2 * π) < (k : ℝ) * (2 * π) := by linarith [r1.1, r2.2]
    have a' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right a hpi.le
    have b' : (-1 : ℝ) < k := lt_of_mul_lt_mul_right b hpi.le
    have a'' : k < 1 := by exact_mod_cast a'
    have b'' : -1 < k := by exact_mod_cast b'
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk'
  have him : p.im = q.im := hm.injective hk'
  have hre : p.re = q.re := by rw [him] at hnorm; exact mul_right_cancel₀ (npos q.im).ne' hnorm
  exact Complex.ext hre him

/-! ### Polar Green identity on `sSwept U R ∩ {w | v/2 < ‖w‖}` -/

private theorem zpow_hasDerivAt_curve {γ γ' : ℝ → ℂ} (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ)
    (hγ0 : ∀ θ, γ θ ≠ 0) (j : ℤ) (θ : ℝ) :
    HasDerivAt (fun x => γ x ^ j) ((j : ℂ) * γ θ ^ (j - 1) * γ' θ) θ := by
  have h := (hasDerivAt_zpow j (γ θ) (Or.inl (hγ0 θ))).comp θ (hγ θ)
  exact h

private theorem conj_zpow_hasDerivAt_curve {γ γ' : ℝ → ℂ} (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ)
    (hγ0 : ∀ θ, γ θ ≠ 0) (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun x => conj (γ x) ^ k) ((k : ℂ) * conj (γ θ) ^ (k - 1) * conj (γ' θ)) θ := by
  have hc : HasDerivAt (fun x => conj (γ x)) (conj (γ' θ)) θ := by
    have h1 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hγ θ)
    simpa [Complex.conjCLE_apply, Function.comp_def] using h1
  have hne : conj (γ θ) ≠ 0 := by simp [hγ0 θ]
  exact (hasDerivAt_zpow k (conj (γ θ)) (Or.inl hne)).comp θ hc

private theorem norm_log_hasDerivAt {γ γ' : ℝ → ℂ} (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ)
    (hγ0 : ∀ θ, γ θ ≠ 0) (θ : ℝ) :
    HasDerivAt (fun x => ((Real.log ‖γ x‖ : ℝ) : ℂ))
      ((conj (γ θ) * γ' θ + γ θ * conj (γ' θ)) / (2 * (γ θ * conj (γ θ)))) θ := by
  have hns : ∀ x, ‖γ x‖ ^ 2 = (γ x).re ^ 2 + (γ x).im ^ 2 := fun x => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hpos : 0 < (γ θ).re ^ 2 + (γ θ).im ^ 2 := by
    rw [← hns]; exact sq_pos_of_pos (norm_pos_iff.mpr (hγ0 θ))
  have dre : HasDerivAt (fun x => (γ x).re) (γ' θ).re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hγ θ)
  have dim : HasDerivAt (fun x => (γ x).im) (γ' θ).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hγ θ)
  have dsq : HasDerivAt (fun x => (γ x).re ^ 2 + (γ x).im ^ 2)
      (2 * (γ θ).re * (γ' θ).re + 2 * (γ θ).im * (γ' θ).im) θ := by
    have h1 := (dre.pow 2).add (dim.pow 2)
    refine h1.congr_deriv ?_; ring
  have dlog : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log ((γ x).re ^ 2 + (γ x).im ^ 2))
      ((1 / 2 : ℝ) * ((2 * (γ θ).re * (γ' θ).re + 2 * (γ θ).im * (γ' θ).im) / ((γ θ).re ^ 2 + (γ θ).im ^ 2))) θ :=
    (dsq.log hpos.ne').const_mul (1 / 2 : ℝ)
  have heq : (fun x => Real.log ‖γ x‖) = fun x => (1 / 2 : ℝ) * Real.log ((γ x).re ^ 2 + (γ x).im ^ 2) := by
    funext x
    rw [← hns, Real.log_pow]; ring
  have hreal : HasDerivAt (fun x => Real.log ‖γ x‖)
      (((γ θ).re * (γ' θ).re + (γ θ).im * (γ' θ).im) / ‖γ θ‖ ^ 2) θ := by
    rw [heq]
    refine dlog.congr_deriv ?_
    rw [← hns]; ring
  have hcomp := hreal.ofReal_comp
  refine hcomp.congr_deriv ?_
  have hden : γ θ * conj (γ θ) = ((‖γ θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hnum : conj (γ θ) * γ' θ + γ θ * conj (γ' θ)
      = ((2 * ((γ θ).re * (γ' θ).re + (γ θ).im * (γ' θ).im) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hden, hnum]
  have hne : ((‖γ θ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr (hγ0 θ))).ne'
  push_cast
  field_simp [hne]

private theorem laurent_polar_green {v : ℝ} (hv : 0 < v) (c₁ c₂ c₃ : ℂ)
    (γ γ' : ℝ → ℂ) (φ : ℝ → ℝ)
    (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ) (hc : Continuous γ') (hper : γ π = γ (-π))
    (hbig : ∀ θ, v / 2 < ‖γ θ‖)
    (hpol : ∀ θ, γ θ = (‖γ θ‖ : ℂ) * Complex.exp ((φ θ : ℂ) * I))
    (hφd : ∀ θ, HasDerivAt φ (γ' θ / γ θ).im θ)
    (hφ2 : φ π = φ (-π) + 2 * π) :
    ((∫ θ in (-π)..π,
        (∫ x in (v / 2 / ‖γ θ‖)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2)
          * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
      = (∫ θ in (-π)..π, (oddDeriv v c₁ c₂ c₃ (γ θ) * γ' θ) * conj (oddEval v c₁ c₂ c₃ (γ θ))) / (2 * I) := by
  set r0 : ℝ := v / 2 with hr0
  have hr0pos : 0 < r0 := by rw [hr0]; positivity
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hγ θ).continuousAt
  have hγ0 : ∀ θ, γ θ ≠ 0 := fun θ => norm_pos_iff.mp (hr0pos.trans (hbig θ))
  have hγn0 : ∀ θ, ‖γ θ‖ ≠ 0 := fun θ => (hr0pos.trans (hbig θ)).ne'
  set s0 : ℝ → ℝ := fun θ => r0 / ‖γ θ‖ with hs0
  have hs0pos : ∀ θ, 0 < s0 θ := fun θ => div_pos hr0pos (hr0pos.trans (hbig θ))
  have hs0lt1 : ∀ θ, s0 θ < 1 := fun θ => (div_lt_one (hr0pos.trans (hbig θ))).mpr (hbig θ)
  have hs0c : Continuous s0 := continuous_const.div hγc.norm hγn0
  set a := oddCoeff v c₁ c₂ c₃ with ha
  set S := laurentExps with hS
  have hSne : ∀ k ∈ S, k ≠ 0 := by intro k hk; fin_cases hk <;> norm_num
  set u : ℤ → ℝ → ℂ := fun j θ => γ θ ^ j with hu
  set u' : ℤ → ℝ → ℂ := fun j θ => (j : ℂ) * γ θ ^ (j - 1) * γ' θ with hu'
  set wv : ℤ → ℝ → ℂ := fun k θ => conj (γ θ) ^ k with hwv
  set wv' : ℤ → ℝ → ℂ := fun k θ => (k : ℂ) * conj (γ θ) ^ (k - 1) * conj (γ' θ) with hwv'
  have cu : ∀ j, Continuous (u j) := fun j => hγc.zpow₀ j fun θ => Or.inl (hγ0 θ)
  have cu' : ∀ j, Continuous (u' j) := fun j =>
    (continuous_const.mul (hγc.zpow₀ (j - 1) fun θ => Or.inl (hγ0 θ))).mul hc
  have cv : ∀ k, Continuous (wv k) := fun k =>
    (Complex.continuous_conj.comp hγc).zpow₀ k fun θ => Or.inl (by simp [hγ0 θ])
  have cv' : ∀ k, Continuous (wv' k) := fun k =>
    (continuous_const.mul ((Complex.continuous_conj.comp hγc).zpow₀ (k - 1)
      fun θ => Or.inl (by simp [hγ0 θ]))).mul (Complex.continuous_conj.comp hc)
  -- integration by parts on periodic curves: ∫ u_j wv'_k = -∫ u'_j wv_k
  set J : ℤ → ℤ → ℂ := fun j k => ∫ θ in (-π)..π, u' j θ * wv k θ with hJ
  have parts : ∀ j k : ℤ, ∫ θ in (-π)..π, u j θ * wv' k θ = -J j k := by
    intro j k
    have hd : ∀ θ ∈ uIcc (-π) π, HasDerivAt (fun x => u j x * wv k x)
        (u' j θ * wv k θ + u j θ * wv' k θ) θ := fun θ _ =>
      (zpow_hasDerivAt_curve hγ hγ0 j θ).mul (conj_zpow_hasDerivAt_curve hγ hγ0 k θ)
    have h1 : IntervalIntegrable (fun θ => u' j θ * wv k θ) volume (-π) π :=
      ((cu' j).mul (cv k)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => u j θ * wv' k θ) volume (-π) π :=
      ((cu j).mul (cv' k)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    have h0 : u j π * wv k π - u j (-π) * wv k (-π) = 0 := by simp [hu, hwv, hper]
    rw [h0] at hftc
    exact eq_neg_of_add_eq_zero_right hftc
  -- helper: φ' θ = (conj(γ θ) * γ' θ).im / ‖γ θ‖^2
  have hφ' : ∀ θ, (γ' θ / γ θ).im = (conj (γ θ) * γ' θ).im / ‖γ θ‖ ^ 2 := by
    intro θ
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      div_sub_div_same]
    congr 1; ring
  have hφc : Continuous (fun θ => (γ' θ / γ θ).im) :=
    Complex.continuous_im.comp (hc.div hγc hγ0)
  -- helper: ∫ exp(i m φ θ) * φ' θ dθ = 0 for m ≠ 0
  have hint_exp : ∀ m : ℤ, m ≠ 0 →
      ∫ θ in (-π)..π, Complex.exp (((m : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ) = 0 := by
    intro m hm
    have hmc : ((m : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hm) I_ne_zero
    have hd : ∀ θ ∈ uIcc (-π) π,
        HasDerivAt (fun x => Complex.exp (((m : ℂ) * (φ x : ℂ)) * I) / ((m : ℂ) * I))
          (Complex.exp (((m : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x => ((m : ℂ) * (φ x : ℂ)) * I)
          ((m : ℂ) * (((γ' θ / γ θ).im : ℝ) : ℂ) * I) θ :=
        (((hφd θ).ofReal_comp).const_mul (m : ℂ)).mul_const I
      have h2 := (h1.cexp).div_const ((m : ℂ) * I)
      refine h2.congr_deriv ?_
      field_simp [hmc]
    have hcont : Continuous fun θ =>
        Complex.exp (((m : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ) := by
      have hφcont : Continuous φ := continuous_iff_continuousAt.mpr fun θ => (hφd θ).continuousAt
      exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hφcont)).mul
        continuous_const)).mul (Complex.continuous_ofReal.comp hφc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have he : Complex.exp (((m : ℂ) * (φ π : ℂ)) * I) = Complex.exp (((m : ℂ) * (φ (-π) : ℂ)) * I) := by
      rw [hφ2]; push_cast
      have e : ((m : ℂ) * ((φ (-π) : ℂ) + 2 * (π : ℂ))) * I
          = ((m : ℂ) * (φ (-π) : ℂ)) * I + (m : ℂ) * (2 * (π : ℂ) * I) := by ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, sub_self]
  -- radial integral for each (j, k) ∈ S × S
  set Rint : ℤ → ℤ → ℝ → ℝ := fun j k θ => ∫ x in (s0 θ)..1, x ^ (j + k - 1) with hRint
  have radial_eval : ∀ θ,
      ((∫ x in (s0 θ)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ j ∈ S, ∑ k ∈ S, (j : ℂ) * (k : ℂ) * a j * conj (a k) * ((Rint j k θ : ℝ) : ℂ)
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by
    intro θ
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ x ∈ uIcc (s0 θ) 1,
        (((x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ))
          = ∑ j ∈ S, ∑ k ∈ S, (j : ℂ) * (k : ℂ) * a j * conj (a k)
              * (((x ^ (j + k - 1) : ℝ) : ℂ)) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by
      intro x hx
      rw [uIcc_of_le (hs0lt1 θ).le] at hx
      have hxpos : 0 < x := (hs0pos θ).trans_le hx.1
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
      have hsq : ((‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
          = oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ) * conj (oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [ofReal_mul, hsq]
      unfold oddDeriv
      rw [map_sum, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_intCast, Complex.conj_ofReal, map_zpow₀, mul_zpow]
      have hxp : (x : ℂ) * ((x : ℂ) ^ (j - 1) * (x : ℂ) ^ (k - 1)) = ((x ^ (j + k - 1) : ℝ) : ℂ) := by
        rw [ofReal_zpow, ← mul_assoc, ← zpow_one_add₀ hxc, ← zpow_add₀ hxc]
        congr 1; omega
      have : (x : ℂ) * ((j : ℂ) * a j * ((x : ℂ) ^ (j - 1) * γ θ ^ (j - 1))
          * ((k : ℂ) * conj (a k) * ((x : ℂ) ^ (k - 1) * conj (γ θ) ^ (k - 1))))
          = (j : ℂ) * (k : ℂ) * a j * conj (a k)
            * ((x : ℂ) * ((x : ℂ) ^ (j - 1) * (x : ℂ) ^ (k - 1)))
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by ring
      rw [this, hxp]
    rw [intervalIntegral.integral_congr hpt]
    have hci_cont : ∀ j k : ℤ, ContinuousOn
        (fun x : ℝ => (j : ℂ) * (k : ℂ) * a j * conj (a k)
          * (((x ^ (j + k - 1) : ℝ) : ℂ)) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)))
        (uIcc (s0 θ) 1) := fun j k => by
      have hc1 : ContinuousOn (fun x : ℝ => x ^ (j + k - 1)) (uIcc (s0 θ) 1) := by
        rw [uIcc_of_le (hs0lt1 θ).le]
        exact continuousOn_id.zpow₀ _ fun x hx => Or.inl ((hs0pos θ).trans_le hx.1).ne'
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc1)).mul continuousOn_const
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuousOn_finsetSum _ fun k _ => hci_cont j k).intervalIntegrable)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hci_cont j k).intervalIntegrable)]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  -- evaluate Rint j k θ explicitly
  have hRint_ne : ∀ j k : ℤ, j + k ≠ 0 → ∀ θ,
      Rint j k θ = (1 - (s0 θ) ^ (j + k)) / ((j + k : ℤ) : ℝ) := by
    intro j k hjk θ
    have h0 : (0 : ℝ) ∉ uIcc (s0 θ) 1 := by
      rw [uIcc_of_le (hs0lt1 θ).le]; intro h; linarith [h.1, hs0pos θ]
    have h1 : j + k - 1 ≠ -1 := by omega
    simp only [hRint]
    rw [integral_zpow (Or.inr ⟨h1, h0⟩)]
    have e : j + k - 1 + 1 = j + k := by omega
    rw [e, one_zpow]
    push_cast; ring
  have hRint_eq : ∀ j : ℤ, ∀ θ, Rint j (-j) θ = Real.log ‖γ θ‖ - Real.log r0 := by
    intro j θ
    have e : j + (-j) - 1 = -1 := by omega
    simp only [hRint]
    rw [e]
    simp only [zpow_neg_one]
    have hder : ∀ x ∈ uIcc (s0 θ) 1, HasDerivAt Real.log x⁻¹ x := fun x hx => by
      rw [uIcc_of_le (hs0lt1 θ).le] at hx
      exact Real.hasDerivAt_log ((hs0pos θ).trans_le hx.1).ne'
    have hci : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (s0 θ) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (hs0lt1 θ).le]
      exact continuousOn_id.inv₀ fun x hx => ((hs0pos θ).trans_le hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci, Real.log_one, zero_sub, hs0,
      Real.log_div hr0pos.ne' (hγn0 θ)]
    ring
  -- helper for s0^(j+k) * γ^(j-1) * conj(γ)^(k-1) * (conj(γ) * γ').im
  have hinner_pt : ∀ j k : ℤ, ∀ θ,
      (((s0 θ ^ (j + k) : ℝ) : ℂ)) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
          * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
        = ((r0 ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
            * (((γ' θ / γ θ).im : ℝ) : ℂ) := by
    intro j k θ
    have hn0 : ((‖γ θ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hγn0 θ
    have hpol' := hpol θ
    have hconj : conj (γ θ) = ((‖γ θ‖ : ℝ) : ℂ) * Complex.exp (-((φ θ : ℂ) * I)) := by
      rw [hpol', map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have h1 : γ θ ^ (j - 1) = ((‖γ θ‖ : ℝ) : ℂ) ^ (j - 1) * Complex.exp ((((j - 1 : ℤ) : ℂ) * (φ θ : ℂ)) * I) := by
      conv_lhs => rw [hpol']
      rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring
    have h2 : conj (γ θ) ^ (k - 1) = ((‖γ θ‖ : ℝ) : ℂ) ^ (k - 1) * Complex.exp ((-(((k - 1 : ℤ) : ℂ) * (φ θ : ℂ))) * I) := by
      conv_lhs => rw [hconj]
      rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring
    have him2 : ((conj (γ θ) * γ' θ).im : ℝ) = ‖γ θ‖ ^ 2 * (γ' θ / γ θ).im := by
      rw [hφ', mul_div_cancel₀ _ (pow_ne_zero 2 (hγn0 θ))]
    rw [hs0, div_zpow, ofReal_div, ofReal_zpow, ofReal_zpow, h1, h2, him2, ofReal_mul, ofReal_pow]
    have hexp : Complex.exp ((((j - 1 : ℤ) : ℂ) * (φ θ : ℂ)) * I)
          * Complex.exp ((-(((k - 1 : ℤ) : ℂ) * (φ θ : ℂ))) * I)
        = Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hpow : ((‖γ θ‖ : ℝ) : ℂ) ^ (j - 1) * ((‖γ θ‖ : ℝ) : ℂ) ^ (k - 1) * ((‖γ θ‖ : ℝ) : ℂ) ^ 2
        = ((‖γ θ‖ : ℝ) : ℂ) ^ (j + k) := by
      have h2' : ((‖γ θ‖ : ℝ) : ℂ) ^ (2 : ℕ) = ((‖γ θ‖ : ℝ) : ℂ) ^ (2 : ℤ) := rfl
      rw [h2', ← zpow_add₀ hn0, ← zpow_add₀ hn0]
      congr 1; omega
    have hden0 : ((‖γ θ‖ : ℝ) : ℂ) ^ (j + k) ≠ 0 := zpow_ne_zero _ hn0
    calc ((r0 : ℂ) ^ (j + k) / ((‖γ θ‖ : ℝ) : ℂ) ^ (j + k))
          * ((((‖γ θ‖ : ℝ) : ℂ) ^ (j - 1) * Complex.exp ((((j - 1 : ℤ) : ℂ) * (φ θ : ℂ)) * I))
            * (((‖γ θ‖ : ℝ) : ℂ) ^ (k - 1) * Complex.exp ((-(((k - 1 : ℤ) : ℂ) * (φ θ : ℂ))) * I)))
          * (((‖γ θ‖ : ℝ) : ℂ) ^ 2 * (((γ' θ / γ θ).im : ℝ) : ℂ))
        = (r0 : ℂ) ^ (j + k)
          * ((((‖γ θ‖ : ℝ) : ℂ) ^ (j - 1) * ((‖γ θ‖ : ℝ) : ℂ) ^ (k - 1) * ((‖γ θ‖ : ℝ) : ℂ) ^ 2)
              / ((‖γ θ‖ : ℝ) : ℂ) ^ (j + k))
          * (Complex.exp ((((j - 1 : ℤ) : ℂ) * (φ θ : ℂ)) * I)
              * Complex.exp ((-(((k - 1 : ℤ) : ℂ) * (φ θ : ℂ))) * I))
          * (((γ' θ / γ θ).im : ℝ) : ℂ) := by ring
      _ = (r0 : ℂ) ^ (j + k) * 1 * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
          * (((γ' θ / γ θ).im : ℝ) : ℂ) := by rw [hpow, div_self hden0, hexp]
      _ = (r0 : ℂ) ^ (j + k) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
          * (((γ' θ / γ θ).im : ℝ) : ℂ) := by ring
  -- term integral for each (j, k) ∈ S × S
  set T : ℤ → ℤ → ℝ → ℂ := fun j k θ =>
    (j : ℂ) * (k : ℂ) * a j * conj (a k) * ((Rint j k θ : ℝ) : ℂ)
      * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) with hT
  have hTcont : ∀ j k : ℤ, Continuous (T j k) := by
    intro j k
    have hRcont : Continuous (Rint j k) := by
      by_cases hjk : j + k = 0
      · have hk : k = -j := by omega
        subst hk
        have e : Rint j (-j) = fun θ => Real.log ‖γ θ‖ - Real.log r0 := funext (hRint_eq j)
        rw [e]
        exact (hγc.norm.log hγn0).sub continuous_const
      · have e : Rint j k = fun θ => (1 - (s0 θ) ^ (j + k)) / ((j + k : ℤ) : ℝ) :=
          funext (hRint_ne j k hjk)
        rw [e]
        exact (continuous_const.sub (hs0c.zpow₀ _ fun θ => Or.inl (hs0pos θ).ne')).div_const _
    have hc1 : Continuous fun θ => γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1) :=
      (hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
        ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ]))
    have hc2 : Continuous fun θ => (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((Complex.continuous_conj.comp hγc).mul hc))
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp hRcont)).mul hc1).mul hc2
  -- evaluate ∫ T j k for j + k ≠ 0
  have hpair_ne : ∀ j k : ℤ, j + k ≠ 0 →
      ∫ θ in (-π)..π, T j k θ =
        a j * conj (a k) * J j k / (2 * I)
        - (if j = k then a j * conj (a j) * (j : ℂ) * ((r0 ^ (2 * j) : ℝ) : ℂ) * ((π : ℝ) : ℂ) else 0) := by
    intro j k hjk
    have hjkc : (j : ℂ) + k ≠ 0 := by exact_mod_cast hjk
    have h1 : ∀ θ, T j k θ =
        a j * conj (a k) / ((j : ℂ) + k) / (2 * I)
          * ((k : ℂ) * (u' j θ * wv k θ) - (j : ℂ) * (u j θ * wv' k θ))
        - (j : ℂ) * (k : ℂ) * a j * conj (a k) / ((j : ℂ) + k)
          * (((r0 ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
              * (((γ' θ / γ θ).im : ℝ) : ℂ)) := by
      intro θ
      have him : (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
          = (conj (γ θ) * γ' θ - γ θ * conj (γ' θ)) / (2 * I) := by
        rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_conj]
      have hkey : (j : ℂ) * k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
            * (conj (γ θ) * γ' θ - γ θ * conj (γ' θ))
          = (k : ℂ) * (u' j θ * wv k θ) - (j : ℂ) * (u j θ * wv' k θ) := by
        have hg1 : γ θ ^ (j - 1) * γ θ = γ θ ^ j := by
          rw [← zpow_add_one₀ (hγ0 θ)]; congr 1; omega
        have hc1 : conj (γ θ) ^ (k - 1) * conj (γ θ) = conj (γ θ) ^ k := by
          rw [← zpow_add_one₀ (by simp [hγ0 θ] : conj (γ θ) ≠ 0)]; congr 1; omega
        simp only [hu, hu', hwv, hwv']
        calc (j : ℂ) * k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
              * (conj (γ θ) * γ' θ - γ θ * conj (γ' θ))
            = (k : ℂ) * ((j : ℂ) * γ θ ^ (j - 1) * γ' θ * (conj (γ θ) ^ (k - 1) * conj (γ θ)))
              - (j : ℂ) * ((γ θ ^ (j - 1) * γ θ) * ((k : ℂ) * conj (γ θ) ^ (k - 1) * conj (γ' θ))) := by ring
          _ = (k : ℂ) * ((j : ℂ) * γ θ ^ (j - 1) * γ' θ * conj (γ θ) ^ k)
              - (j : ℂ) * (γ θ ^ j * ((k : ℂ) * conj (γ θ) ^ (k - 1) * conj (γ' θ))) := by rw [hg1, hc1]
      have hR' : ((Rint j k θ : ℝ) : ℂ) = (1 - ((s0 θ ^ (j + k) : ℝ) : ℂ)) / ((j : ℂ) + k) := by
        rw [hRint_ne j k hjk θ]; push_cast; ring
      simp only [hT, hR']
      rw [← hinner_pt j k θ]
      calc (j : ℂ) * k * a j * conj (a k) * ((1 - ((s0 θ ^ (j + k) : ℝ) : ℂ)) / ((j : ℂ) + k))
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
          = a j * conj (a k) / ((j : ℂ) + k) / (2 * I)
              * ((j : ℂ) * k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
                * (conj (γ θ) * γ' θ - γ θ * conj (γ' θ)))
            - (j : ℂ) * k * a j * conj (a k) / ((j : ℂ) + k)
              * (((s0 θ ^ (j + k) : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
                  * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)) := by rw [him]; ring
        _ = _ := by rw [hkey]
    simp only [h1]
    have hcontA : Continuous fun θ =>
        a j * conj (a k) / ((j : ℂ) + k) / (2 * I)
          * ((k : ℂ) * (u' j θ * wv k θ) - (j : ℂ) * (u j θ * wv' k θ)) :=
      continuous_const.mul ((continuous_const.mul ((cu' j).mul (cv k))).sub
        (continuous_const.mul ((cu j).mul (cv' k))))
    have hφcont : Continuous φ := continuous_iff_continuousAt.mpr fun θ => (hφd θ).continuousAt
    have hcontB : Continuous fun θ =>
        (j : ℂ) * (k : ℂ) * a j * conj (a k) / ((j : ℂ) + k)
          * (((r0 ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
              * (((γ' θ / γ θ).im : ℝ) : ℂ)) :=
      continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hφcont)).mul continuous_const))).mul
        (Complex.continuous_ofReal.comp hφc))
    rw [intervalIntegral.integral_sub (hcontA.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)]
    have hintA : ∫ θ in (-π)..π, a j * conj (a k) / ((j : ℂ) + k) / (2 * I)
          * ((k : ℂ) * (u' j θ * wv k θ) - (j : ℂ) * (u j θ * wv' k θ))
        = a j * conj (a k) * J j k / (2 * I) := by
      have c1 : Continuous fun θ => (k : ℂ) * (u' j θ * wv k θ) := continuous_const.mul ((cu' j).mul (cv k))
      have c2 : Continuous fun θ => (j : ℂ) * (u j θ * wv' k θ) := continuous_const.mul ((cu j).mul (cv' k))
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, parts]
      change a j * conj (a k) / ((j : ℂ) + k) / (2 * I) * ((k : ℂ) * J j k - (j : ℂ) * -J j k) = _
      field_simp [hjkc]
      ring
    have hintB : ∫ θ in (-π)..π, (j : ℂ) * (k : ℂ) * a j * conj (a k) / ((j : ℂ) + k)
          * (((r0 ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
              * (((γ' θ / γ θ).im : ℝ) : ℂ))
        = if j = k then a j * conj (a j) * (j : ℂ) * ((r0 ^ (2 * j) : ℝ) : ℂ) * ((π : ℝ) : ℂ) else 0 := by
      have efun : (fun θ => (j : ℂ) * (k : ℂ) * a j * conj (a k) / ((j : ℂ) + k)
            * (((r0 ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I)
                * (((γ' θ / γ θ).im : ℝ) : ℂ)))
          = fun θ => ((j : ℂ) * (k : ℂ) * a j * conj (a k) / ((j : ℂ) + k) * ((r0 ^ (j + k) : ℝ) : ℂ))
              * (Complex.exp ((((j - k : ℤ) : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ)) := by
        funext θ; ring
      rw [efun, intervalIntegral.integral_const_mul]
      by_cases hjeq : j = k
      · subst hjeq
        simp only [ite_eq_left rfl, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
        rw [intervalIntegral.integral_ofReal,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hφd θ) (hφc.intervalIntegrable _ _),
          hφ2]
        have hsub : φ (-π) + 2 * π - φ (-π) = 2 * π := by ring
        rw [hsub]
        have h2j : j + j = 2 * j := by omega
        rw [h2j]
        have hj0 : (j : ℂ) ≠ 0 := by
          intro h0; apply hjk; exact_mod_cast (by simp [h0] : (j : ℂ) + j = 0)
        push_cast
        field_simp [hj0]
        ring
      · rw [ite_eq_right hjeq, hint_exp (j - k) (sub_ne_zero.mpr hjeq), mul_zero]
    rw [hintA, hintB]
  -- evaluate ∫ T j (-j) for j ∈ S (so j ≠ 0)
  have hpair_eq : ∀ j ∈ S, ∫ θ in (-π)..π, T j (-j) θ = a j * conj (a (-j)) * J j (-j) / (2 * I) := by
    intro j hjS
    have hj0 : j ≠ 0 := hSne j hjS
    have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    have h2j0 : 2 * j ≠ 0 := by omega
    -- Rewrite log r0 part using hinner_pt with j + (-j) = 0
    have hlogr0 : ∫ θ in (-π)..π,
        (j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)) * (-(Real.log r0 : ℂ))
          * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) = 0 := by
      have hpt : ∀ θ,
          (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
            = Complex.exp ((((2 * j : ℤ) : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ) := by
        intro θ
        have h := hinner_pt j (-j) θ
        have h0 : j + (-j) = 0 := by omega
        have h2 : j - (-j) = 2 * j := by omega
        rw [h0, h2, zpow_zero, zpow_zero, ofReal_one, one_mul, one_mul] at h
        exact h
      have efun : (fun θ =>
            (j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)) * (-(Real.log r0 : ℂ))
              * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))
          = fun θ => ((j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)) * (-(Real.log r0 : ℂ)))
              * (Complex.exp ((((2 * j : ℤ) : ℂ) * (φ θ : ℂ)) * I) * (((γ' θ / γ θ).im : ℝ) : ℂ)) := by
        funext θ; rw [mul_assoc, hpt θ]
      rw [efun, intervalIntegral.integral_const_mul, hint_exp (2 * j) h2j0, mul_zero]
    -- Rewrite log ‖γ θ‖ part via FTC on F(θ) = u j θ * wv (-j) θ * log ‖γ θ‖
    have hFftc : ∫ θ in (-π)..π,
        (2 * I * (j : ℂ) * ((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
            * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
          + (1 / (2 * (j : ℂ))) * (u' j θ * wv (-j) θ - u j θ * wv' (-j) θ)) = 0 := by
      have hd : ∀ θ ∈ uIcc (-π) π,
          HasDerivAt (fun x => u j x * wv (-j) x * ((Real.log ‖γ x‖ : ℝ) : ℂ))
            (2 * I * (j : ℂ) * ((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
                * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
              + (1 / (2 * (j : ℂ))) * (u' j θ * wv (-j) θ - u j θ * wv' (-j) θ)) θ := by
        intro θ _
        have h1 := ((zpow_hasDerivAt_curve hγ hγ0 j θ).mul (conj_zpow_hasDerivAt_curve hγ hγ0 (-j) θ)).mul
          (norm_log_hasDerivAt hγ hγ0 θ)
        refine h1.congr_deriv ?_
        have him : (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
            = (conj (γ θ) * γ' θ - γ θ * conj (γ' θ)) / (2 * I) := by
          rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_conj]
        have hg1 : γ θ ^ (j - 1) * γ θ = γ θ ^ j := by rw [← zpow_add_one₀ (hγ0 θ)]; congr 1; omega
        have hc1 : conj (γ θ) ^ (-j - 1) * conj (γ θ) = conj (γ θ) ^ (-j) := by
          rw [← zpow_add_one₀ (by simp [hγ0 θ] : conj (γ θ) ≠ 0)]; congr 1; omega
        have hgc0 : γ θ * conj (γ θ) ≠ 0 := mul_ne_zero (hγ0 θ) (by simp [hγ0 θ])
        simp only [hu, hu', hwv, hwv', Int.cast_neg, Pi.mul_apply]
        rw [him, ← hg1, ← hc1]
        have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        have hcg0 : conj (γ θ) ≠ 0 := by simp [hγ0 θ]
        field_simp [h2I, hjc, hγ0 θ, hcg0]
        ring
      have hcont : Continuous fun θ =>
          2 * I * (j : ℂ) * ((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
              * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
            + (1 / (2 * (j : ℂ))) * (u' j θ * wv (-j) θ - u j θ * wv' (-j) θ) := by
        have h1 : Continuous fun θ => ((Real.log ‖γ θ‖ : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (hγc.norm.log hγn0)
        have h2 : Continuous fun θ => γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1) :=
          (hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
            ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ]))
        have h3 : Continuous fun θ => (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((Complex.continuous_conj.comp hγc).mul hc))
        exact (((continuous_const.mul h1).mul h2).mul h3).add
          (continuous_const.mul (((cu' j).mul (cv (-j))).sub ((cu j).mul (cv' (-j)))))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      simp [hu, hwv, hper]
    have hcLog : Continuous fun θ =>
        2 * I * (j : ℂ) * ((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
          * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) := by
      have h1 : Continuous fun θ => ((Real.log ‖γ θ‖ : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (hγc.norm.log hγn0)
      have h2 : Continuous fun θ => γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1) :=
        (hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
          ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ]))
      have h3 : Continuous fun θ => (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((Complex.continuous_conj.comp hγc).mul hc))
      exact ((continuous_const.mul h1).mul h2).mul h3
    have hcParts : Continuous fun θ => (1 / (2 * (j : ℂ))) * (u' j θ * wv (-j) θ - u j θ * wv' (-j) θ) :=
      continuous_const.mul (((cu' j).mul (cv (-j))).sub ((cu j).mul (cv' (-j))))
    have hparts_int : ∫ θ in (-π)..π, (u' j θ * wv (-j) θ - u j θ * wv' (-j) θ) = J j (-j) - (-J j (-j)) := by
      have hi1 : IntervalIntegrable (fun θ => u' j θ * wv (-j) θ) volume (-π) π :=
        ((cu' j).mul (cv (-j))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => u j θ * wv' (-j) θ) volume (-π) π :=
        ((cu j).mul (cv' (-j))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2, parts j (-j)]
    rw [intervalIntegral.integral_add (hcLog.intervalIntegrable _ _) (hcParts.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hparts_int] at hFftc
    have hlog_val : ∫ θ in (-π)..π,
        ((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
          * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
        = -J j (-j) / (2 * I * (j : ℂ) ^ 2) := by
      have efun : (fun θ => 2 * I * (j : ℂ) * ((Real.log ‖γ θ‖ : ℝ) : ℂ)
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))
          = fun θ => (2 * I * (j : ℂ)) * (((Real.log ‖γ θ‖ : ℝ) : ℂ)
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)) := by
        funext θ; ring
      rw [efun, intervalIntegral.integral_const_mul] at hFftc
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      have hlin : (2 * I * (j : ℂ)) * (∫ θ in (-π)..π, ((Real.log ‖γ θ‖ : ℝ) : ℂ)
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))
          = -J j (-j) / (j : ℂ) := by
        have hstep : 1 / (2 * (j : ℂ)) * (J j (-j) - -J j (-j)) = J j (-j) / (j : ℂ) := by
          field_simp [hjc]; ring
        rw [hstep] at hFftc
        linear_combination hFftc
      have hden : 2 * I * (j : ℂ) ≠ 0 := mul_ne_zero h2I hjc
      rw [eq_div_iff (mul_ne_zero h2I (pow_ne_zero 2 hjc))]
      calc (∫ θ in (-π)..π, ((Real.log ‖γ θ‖ : ℝ) : ℂ)
            * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))
            * (2 * I * (j : ℂ) ^ 2)
          = (j : ℂ) * ((2 * I * (j : ℂ)) * (∫ θ in (-π)..π, ((Real.log ‖γ θ‖ : ℝ) : ℂ)
              * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))) := by ring
        _ = (j : ℂ) * (-J j (-j) / (j : ℂ)) := by rw [hlin]
        _ = -J j (-j) := mul_div_cancel₀ _ hjc
    have hTsplit : ∀ θ, T j (-j) θ =
        ((j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)))
          * (((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
              * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ))
        + (j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)) * (-(Real.log r0 : ℂ))
          * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) := by
      intro θ
      simp only [hT, hRint_eq j θ, ofReal_sub]
      ring
    simp only [hTsplit]
    have hcA : Continuous fun θ =>
        ((j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)))
          * (((Real.log ‖γ θ‖ : ℝ) : ℂ) * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1))
              * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)) := by
      have h1 : Continuous fun θ => ((Real.log ‖γ θ‖ : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (hγc.norm.log hγn0)
      have h2 : Continuous fun θ => γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1) :=
        (hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
          ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ]))
      have h3 : Continuous fun θ => (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((Complex.continuous_conj.comp hγc).mul hc))
      exact continuous_const.mul ((h1.mul h2).mul h3)
    have hcB : Continuous fun θ =>
        (j : ℂ) * ((-j : ℤ) : ℂ) * a j * conj (a (-j)) * (-(Real.log r0 : ℂ))
          * (γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) := by
      have h2 : Continuous fun θ => γ θ ^ (j - 1) * conj (γ θ) ^ (-j - 1) :=
        (hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
          ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ]))
      have h3 : Continuous fun θ => (((conj (γ θ) * γ' θ).im : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((Complex.continuous_conj.comp hγc).mul hc))
      exact (continuous_const.mul h2).mul h3
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
      hlogr0, add_zero, intervalIntegral.integral_const_mul, hlog_val]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    push_cast
    field_simp [h2I, hjc]
  -- Combine all (j, k) ∈ S × S
  have hdiag_cancel :
      ∑ j ∈ S, a j * conj (a j) * (j : ℂ) * ((r0 ^ (2 * j) : ℝ) : ℂ) * ((π : ℝ) : ℂ) = 0 := by
    have hr0c : (r0 : ℂ) ≠ 0 := by exact_mod_cast hr0pos.ne'
    simp only [hS, laurentExps, ha, oddCoeff, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton]
    norm_num
    simp only [map_neg, map_mul, map_pow, map_div₀, Complex.conj_ofReal, map_ofNat, hr0]
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    push_cast
    field_simp [hvc]
    ring
  have lhs : ((∫ θ in (-π)..π,
        (∫ x in (s0 θ)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2)
          * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
      = ∑ j ∈ S, ∑ k ∈ S, a j * conj (a k) * J j k / (2 * I) := by
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ θ,
        (((∫ x in (s0 θ)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2)
            * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
          = ∑ j ∈ S, ∑ k ∈ S, T j k θ := by
      intro θ
      rw [ofReal_mul, radial_eval θ, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
    simp only [e]
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ fun k _ => hTcont j k).intervalIntegrable _ _)]
    have hsum_eval : ∑ j ∈ S, ∫ θ in (-π)..π, ∑ k ∈ S, T j k θ
        = (∑ j ∈ S, ∑ k ∈ S, a j * conj (a k) * J j k / (2 * I))
          - ∑ j ∈ S, a j * conj (a j) * (j : ℂ) * ((r0 ^ (2 * j) : ℝ) : ℂ) * ((π : ℝ) : ℂ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum (fun k _ => (hTcont j k).intervalIntegrable _ _)]
      have hterm : ∀ k ∈ S, ∫ θ in (-π)..π, T j k θ =
          a j * conj (a k) * J j k / (2 * I)
          - (if j = k then a j * conj (a j) * (j : ℂ) * ((r0 ^ (2 * j) : ℝ) : ℂ) * ((π : ℝ) : ℂ) else 0) := by
        intro k hk
        by_cases hjk : j + k = 0
        · have hk' : k = -j := by omega
          subst hk'
          have hne : j ≠ -j := by have := hSne j hj; omega
          rw [ite_eq_right hne, sub_zero]
          exact hpair_eq j hj
        · exact hpair_ne j k hjk
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq S j, ite_eq_left hj]
    rw [hsum_eval, hdiag_cancel, sub_zero]
  have rhs : ∫ θ in (-π)..π, (oddDeriv v c₁ c₂ c₃ (γ θ) * γ' θ) * conj (oddEval v c₁ c₂ c₃ (γ θ))
      = ∑ j ∈ S, ∑ k ∈ S, a j * conj (a k) * J j k := by
    have e : ∀ θ, (oddDeriv v c₁ c₂ c₃ (γ θ) * γ' θ) * conj (oddEval v c₁ c₂ c₃ (γ θ))
        = ∑ j ∈ S, ∑ k ∈ S, a j * conj (a k) * (u' j θ * wv k θ) := by
      intro θ
      unfold oddDeriv oddEval
      rw [sum_mul, map_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [hu', hwv, ha, map_mul, map_zpow₀]; ring
    simp only [e]
    have cont : ∀ j k : ℤ, Continuous fun θ => a j * conj (a k) * (u' j θ * wv k θ) := fun j k =>
      continuous_const.mul ((cu' j).mul (cv k))
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ fun k _ => cont j k).intervalIntegrable _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ => (cont j k).intervalIntegrable _ _)]
    exact sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul]
  rw [lhs, rhs, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div]

/-! ### Upper bound on `sSwept U R ∩ {w | v/2 < ‖w‖}` and the odd-Laurent area inequality -/

private theorem odd_weighted_swept_le {U E : ℂ → ℂ} {v R : ℝ} (hU : ShiftedUnivalent U E v)
    (h : ShiftedGoodRadius U E v R) (c₁ c₂ c₃ : ℂ) :
    ∫⁻ w in sSwept U R ∩ {w : ℂ | v / 2 < ‖w‖}, ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2)
      ≤ ENNReal.ofReal (∫ θ in (-π)..π,
          (∫ x in (v / 2 / ‖sCurve U R θ‖)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * sCurve U R θ)‖ ^ 2)
            * (conj (sCurve U R θ) * sVel U R θ).im) := by
  set γ := sCurve U R with hγ
  set J : ℝ → ℝ := fun θ => (conj (γ θ) * sVel U R θ).im with hJ
  set r0 : ℝ := v / 2 with hr0
  have hr0pos : 0 < r0 := by rw [hr0]; positivity [hU.vpos]
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun θ =>
    (sCurve_hasDerivAt hU h.one_lt θ).continuousAt
  have hJc : Continuous J := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hγc).mul (sVel_continuous hU h.one_lt))
  have hJ0 : ∀ θ, 0 < J θ := fun θ => h.turning θ
  have hbig : ∀ θ, r0 < ‖γ θ‖ := fun θ => by linarith [(s_factor hU h θ).2.2, h.v_lt]
  have hγn0 : ∀ θ, ‖γ θ‖ ≠ 0 := fun θ => (hr0pos.trans (hbig θ)).ne'
  set s0 : ℝ → ℝ := fun θ => r0 / ‖γ θ‖ with hs0
  have hs0pos : ∀ θ, 0 < s0 θ := fun θ => div_pos hr0pos (hr0pos.trans (hbig θ))
  have hs0lt1 : ∀ θ, s0 θ < 1 := fun θ => (div_lt_one (hr0pos.trans (hbig θ))).mpr (hbig θ)
  have hs0c : Continuous s0 := continuous_const.div hγc.norm hγn0
  set capDomain : Set ℂ := {p ∈ sweepDomain | s0 p.im < p.re} with hcapDom
  have hSm : MeasurableSet sweepDomain :=
    (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioc)
  have hCm : MeasurableSet capDomain :=
    hSm.inter (isOpen_lt (hs0c.comp Complex.continuous_im) Complex.continuous_re).measurableSet
  have hsub : sSwept U R ∩ {w : ℂ | r0 < ‖w‖} ⊆ sSweep U R '' capDomain := by
    rintro w ⟨hwS, hwnorm⟩
    rcases hwS with rfl | ⟨p, hp, rfl⟩
    · simp at hwnorm; linarith
    · refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      change r0 < ‖sSweep U R p‖ at hwnorm
      simp only [sSweep, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1.le] at hwnorm
      rw [hs0, div_lt_iff₀ (hr0pos.trans (hbig p.im))]
      exact hwnorm
  set D : ℂ → (ℂ →L[ℝ] ℂ) := fun p => Complex.reCLM.smulRight (γ p.im)
    + Complex.imCLM.smulRight ((p.re : ℂ) * sVel U R p.im) with hD
  have hDer : ∀ p ∈ capDomain, HasFDerivWithinAt (sSweep U R) (D p) capDomain p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℂ => (q.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) p :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℂ => γ q.im)
        (Complex.imCLM.smulRight (sVel U R p.im)) p := by
      have := (sCurve_hasDerivAt hU h.one_lt p.im).hasFDerivAt.comp p Complex.imCLM.hasFDerivAt
      refine this.congr_fderiv ?_; ext1 v'; simp
    refine ((h1.mul h2).congr_fderiv ?_).hasFDerivWithinAt
    ext1 v'; simp [hD, Complex.real_smul]; ring
  have hdet : ∀ p ∈ capDomain, |(D p).det| = p.re * J p.im := by
    intro p hp
    have e : (conj (γ p.im) * ((p.re : ℂ) * sVel U R p.im)).im = p.re * J p.im := by
      rw [hJ, mul_left_comm, Complex.im_ofReal_mul]
    rw [hD, det_re_im, e, abs_of_pos (mul_pos hp.1.1.1 (hJ0 _))]
  refine (lintegral_mono_set hsub).trans (le_of_eq ?_)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hCm hDer
    ((sSweep_injOn hU h).mono fun _ hp => hp.1)]
  set T : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (-π) π with hT
  set C : Set (ℝ × ℝ) := {q : ℝ × ℝ | s0 q.2 < q.1} with hC
  have hCo : IsOpen C := isOpen_lt (hs0c.comp continuous_snd) continuous_fst
  set F : ℝ × ℝ → ℝ≥0∞ := C.indicator fun q =>
    ENNReal.ofReal (q.1 * J q.2 * ‖oddDeriv v c₁ c₂ c₃ ((q.1 : ℂ) * γ q.2)‖ ^ 2) with hF
  have hFm : Measurable F := by
    have h1 : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) * γ q.2 :=
      (Complex.continuous_ofReal.comp continuous_fst).measurable.mul (hγc.comp continuous_snd).measurable
    have hderiv_m : Measurable (oddDeriv v c₁ c₂ c₃) := by
      unfold oddDeriv
      refine Finset.measurable_sum _ fun k _ => ?_
      refine measurable_const.mul ?_
      cases hkm : k - 1 with
      | ofNat n =>
        have e : (fun w : ℂ => w ^ (Int.ofNat n)) = fun w => w ^ n := by funext w; rfl
        rw [e]; exact measurable_id.pow_const n
      | negSucc n =>
        have e : (fun w : ℂ => w ^ (Int.negSucc n)) = fun w => (w ^ (n + 1))⁻¹ := by
          funext w; exact zpow_negSucc w n
        rw [e]; exact (measurable_id.pow_const (n + 1)).inv
    have hg_m : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (q.1 * J q.2 * ‖oddDeriv v c₁ c₂ c₃ ((q.1 : ℂ) * γ q.2)‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_fst.mul (hJc.comp continuous_snd)).measurable.mul
          (((hderiv_m.comp h1).norm).pow_const 2))
    exact hg_m.indicator hCo.measurableSet
  have step1 : ∫⁻ p in capDomain, ENNReal.ofReal |(D p).det|
        * ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ (sSweep U R p)‖ ^ 2)
      = ∫⁻ p in sweepDomain, F (Complex.measurableEquivRealProd p) := by
    rw [← lintegral_indicator hCm, ← lintegral_indicator hSm]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ sweepDomain
    · by_cases hpc : s0 p.im < p.re
      · have hpm : p ∈ capDomain := ⟨hp, hpc⟩
        rw [indicator_of_mem hpm, indicator_of_mem hp, hdet p hpm,
          ← ENNReal.ofReal_mul (mul_pos hp.1.1 (hJ0 _)).le]
        simp only [hF, indicator_of_mem (show Complex.measurableEquivRealProd p ∈ C from hpc)]
        rfl
      · have hpm : p ∉ capDomain := fun h' => hpc h'.2
        rw [indicator_of_notMem hpm, indicator_of_mem hp]
        simp only [hF, indicator_of_notMem (show Complex.measurableEquivRealProd p ∉ C from hpc)]
    · have hpm : p ∉ capDomain := fun h' => hp h'.1
      rw [indicator_of_notMem hpm, indicator_of_notMem hp]
  have step2 : ∫⁻ p in sweepDomain, F (Complex.measurableEquivRealProd p) = ∫⁻ q in T, F q :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding F T
  rw [step1, step2, hT, Measure.volume_eq_prod, setLIntegral_prod_symm F hFm.aemeasurable]
  set G : ℝ → ℝ := fun θ =>
    (∫ x in (s0 θ)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2) * J θ with hG
  have inner : ∀ θ : ℝ, ∫⁻ x in Ioc (0 : ℝ) 1, F (x, θ) = ENNReal.ofReal (G θ) := by
    intro θ
    have hsplit : ∫⁻ x in Ioc (0 : ℝ) 1, F (x, θ)
        = ∫⁻ x in Ioc (s0 θ) 1, ENNReal.ofReal (x * J θ * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun x => ?_
      by_cases hx1 : x ∈ Ioc (s0 θ) 1
      · have hx0 : x ∈ Ioc (0 : ℝ) 1 := ⟨(hs0pos θ).trans hx1.1, hx1.2⟩
        rw [indicator_of_mem hx0, indicator_of_mem hx1]
        simp only [hF, indicator_of_mem (show (x, θ) ∈ C from hx1.1)]
      · rw [indicator_of_notMem hx1]
        by_cases hx0 : x ∈ Ioc (0 : ℝ) 1
        · have hnot : ¬ (s0 θ < x) := fun hlt => hx1 ⟨hlt, hx0.2⟩
          rw [indicator_of_mem hx0]
          simp only [hF, indicator_of_notMem (show (x, θ) ∉ C from hnot)]
        · rw [indicator_of_notMem hx0]
    rw [hsplit]
    have hcontx : ContinuousOn (fun x : ℝ => x * J θ * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2)
        (Icc (s0 θ) 1) := by
      have h1 : Continuous fun x : ℝ => (x : ℂ) * γ θ := Complex.continuous_ofReal.mul continuous_const
      have hne : ∀ x ∈ Icc (s0 θ) 1, (x : ℂ) * γ θ ≠ 0 := fun x hx =>
        mul_ne_zero (by exact_mod_cast ((hs0pos θ).trans_le hx.1).ne')
          (norm_pos_iff.mp (hr0pos.trans (hbig θ)))
      exact (continuousOn_id.mul continuousOn_const).mul
        ((((oddDeriv_continuousOn v c₁ c₂ c₃).comp h1.continuousOn hne).norm).pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal (hcontx.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx =>
          mul_nonneg (mul_nonneg ((hs0pos θ).trans hx.1).le (hJ0 θ).le) (sq_nonneg _))),
      ← intervalIntegral.integral_of_le (hs0lt1 θ).le]
    simp only [hG]
    congr 1
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_; ring
  simp only [inner]
  -- Continuity of G via explicit radial expansion
  have hGc : Continuous G := by
    set S := laurentExps
    set a := oddCoeff v c₁ c₂ c₃
    have hGeq : G = fun θ => (∑ j ∈ S, ∑ k ∈ S,
        (j : ℂ) * (k : ℂ) * a j * conj (a k)
          * ((if j + k = 0 then Real.log ‖γ θ‖ - Real.log r0
              else (1 - (s0 θ) ^ (j + k)) / ((j + k : ℤ) : ℝ) : ℝ) : ℂ)
          * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))).re * J θ := by
      funext θ
      simp only [hG]
      congr 1
      have hcx : ((∫ x in (s0 θ)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
          = ∑ j ∈ S, ∑ k ∈ S, (j : ℂ) * (k : ℂ) * a j * conj (a k)
              * ((if j + k = 0 then Real.log ‖γ θ‖ - Real.log r0
                  else (1 - (s0 θ) ^ (j + k)) / ((j + k : ℤ) : ℝ) : ℝ) : ℂ)
              * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by
        rw [← intervalIntegral.integral_ofReal]
        have hpt : ∀ x ∈ uIcc (s0 θ) 1,
            (((x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ))
              = ∑ j ∈ S, ∑ k ∈ S, (j : ℂ) * (k : ℂ) * a j * conj (a k)
                  * (((x ^ (j + k - 1) : ℝ) : ℂ)) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by
          intro x hx
          rw [uIcc_of_le (hs0lt1 θ).le] at hx
          have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast ((hs0pos θ).trans_le hx.1).ne'
          have hsq : ((‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
              = oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ) * conj (oddDeriv v c₁ c₂ c₃ ((x : ℂ) * γ θ)) := by
            rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
          rw [ofReal_mul, hsq]
          unfold oddDeriv
          rw [map_sum, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [map_mul, map_intCast, Complex.conj_ofReal, map_zpow₀, mul_zpow]
          have hxp : (x : ℂ) * ((x : ℂ) ^ (j - 1) * (x : ℂ) ^ (k - 1)) = ((x ^ (j + k - 1) : ℝ) : ℂ) := by
            rw [ofReal_zpow, ← mul_assoc, ← zpow_one_add₀ hxc, ← zpow_add₀ hxc]; congr 1; omega
          calc (x : ℂ) * ((j : ℂ) * a j * ((x : ℂ) ^ (j - 1) * γ θ ^ (j - 1))
                * ((k : ℂ) * conj (a k) * ((x : ℂ) ^ (k - 1) * conj (γ θ) ^ (k - 1))))
              = (j : ℂ) * (k : ℂ) * a j * conj (a k)
                * ((x : ℂ) * ((x : ℂ) ^ (j - 1) * (x : ℂ) ^ (k - 1)))
                * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by ring
            _ = _ := by rw [hxp]
        rw [intervalIntegral.integral_congr hpt]
        have hci_cont : ∀ j k : ℤ, ContinuousOn
            (fun x : ℝ => (j : ℂ) * (k : ℂ) * a j * conj (a k)
              * (((x ^ (j + k - 1) : ℝ) : ℂ)) * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)))
            (uIcc (s0 θ) 1) := fun j k => by
          have hc1 : ContinuousOn (fun x : ℝ => x ^ (j + k - 1)) (uIcc (s0 θ) 1) := by
            rw [uIcc_of_le (hs0lt1 θ).le]
            exact continuousOn_id.zpow₀ _ fun x hx => Or.inl ((hs0pos θ).trans_le hx.1).ne'
          exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc1)).mul continuousOn_const
        rw [intervalIntegral.integral_finsetSum (fun j _ =>
          (continuousOn_finsetSum _ fun k _ => hci_cont j k).intervalIntegrable)]
        refine sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun k _ => (hci_cont j k).intervalIntegrable)]
        refine sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal]
        congr 2
        have h0 : (0 : ℝ) ∉ uIcc (s0 θ) 1 := by
          rw [uIcc_of_le (hs0lt1 θ).le]; intro hm; linarith [hm.1, hs0pos θ]
        by_cases hjk : j + k = 0
        · rw [ite_eq_left hjk, show j + k - 1 = -1 by omega]
          simp only [zpow_neg_one]
          have hder : ∀ x ∈ uIcc (s0 θ) 1, HasDerivAt Real.log x⁻¹ x := fun x hx => by
            rw [uIcc_of_le (hs0lt1 θ).le] at hx
            exact Real.hasDerivAt_log ((hs0pos θ).trans_le hx.1).ne'
          have hci : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (s0 θ) 1 := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le (hs0lt1 θ).le]
            exact continuousOn_id.inv₀ fun x hx => ((hs0pos θ).trans_le hx.1).ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci, Real.log_one, zero_sub, hs0,
            Real.log_div hr0pos.ne' (hγn0 θ)]
          ring
        · rw [ite_eq_right hjk, integral_zpow (Or.inr ⟨by omega, h0⟩), show j + k - 1 + 1 = j + k by omega, one_zpow]
          push_cast; ring
      have hre := congrArg Complex.re hcx
      simpa only [Complex.ofReal_re] using hre
    rw [hGeq]
    have hγ0 : ∀ θ, γ θ ≠ 0 := fun θ => norm_pos_iff.mp (hr0pos.trans (hbig θ))
    refine (Complex.continuous_re.comp (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_)).mul hJc
    have hmid : Continuous fun θ =>
        ((if j + k = 0 then Real.log ‖γ θ‖ - Real.log r0
          else (1 - (s0 θ) ^ (j + k)) / ((j + k : ℤ) : ℝ) : ℝ) : ℂ) := by
      by_cases hjk : j + k = 0
      · simp only [ite_eq_left hjk]
        exact Complex.continuous_ofReal.comp ((hγc.norm.log hγn0).sub continuous_const)
      · simp only [ite_eq_right hjk]
        exact Complex.continuous_ofReal.comp
          ((continuous_const.sub (hs0c.zpow₀ _ fun θ => Or.inl (hs0pos θ).ne')).div_const _)
    exact (continuous_const.mul hmid).mul
      ((hγc.zpow₀ _ fun θ => Or.inl (hγ0 θ)).mul
        ((Complex.continuous_conj.comp hγc).zpow₀ _ fun θ => Or.inl (by simp [hγ0 θ])))
  have hG0 : ∀ θ, 0 ≤ G θ := fun θ => mul_nonneg
    (intervalIntegral.integral_nonneg (hs0lt1 θ).le fun x hx =>
      mul_nonneg ((hs0pos θ).trans_le hx.1).le (sq_nonneg _)) (hJ0 θ).le
  rw [← ofReal_integral_eq_lintegral_ofReal hGc.integrableOn_Ioc (Eventually.of_forall hG0),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private theorem odd_splitFourier_facts {U : ℂ → ℂ} {v : ℝ} {c₁ c₂ c₃ : ℂ} {Q : ℂ[X]} {H : ℂ → ℂ}
    (h : OddLaurentSplit U v c₁ c₂ c₃ Q H) {R : ℝ} (hR : 1 < R) {N : ℕ} (hN : Q.natDegree ≤ N) (M : ℕ) :
    ∃ (_ : Summable fun n => ‖splitFourier Q H R n‖)
      (_ : Summable fun n : ℤ => ‖(n : ℂ) * splitFourier Q H R n‖),
      (∀ θ : ℝ, oddEval v c₁ c₂ c₃ (U ((R : ℂ) * Complex.exp (θ * I)))
        = ∑' n : ℤ, splitFourier Q H R n * Complex.exp ((n : ℂ) * θ * I)) ∧
      ∑' n : ℤ, (n : ℝ) * ‖splitFourier Q H R n‖ ^ 2
        ≤ (∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * R ^ (2 * n))
          - ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * (R⁻¹) ^ (2 * k) := by
  -- Reuse splitFourier_facts via a dummy polynomial split? Even cleaner: direct 50 lines using exact same proof!
  have hR0 : 0 < R := zero_lt_one.trans hR
  set ρ : ℝ := R⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.mpr hR0
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hR
  set c := splitFourier Q H R with hc
  have cnat : ∀ n : ℕ, c (n : ℤ) = Q.coeff n * (R : ℂ) ^ n := fun _ => rfl
  have cneg : ∀ m : ℕ, c (-((m : ℤ) + 1)) = taylorCoeff H (m + 1) * (ρ : ℂ) ^ (m + 1) := by
    intro m; rw [← Int.negSucc_eq]; rfl
  have vanish : ∀ n : ℕ, n ∉ range (N + 1) → Q.coeff n = 0 := fun n hn => by
    rw [Finset.mem_range] at hn; exact coeff_eq_zero_of_natDegree_lt (by omega)
  set ρ' : ℝ := (ρ + 1) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hρ'1 : ρ' < 1 := by rw [hρ']; linarith
  have hq : ρ / ρ' < 1 := by rw [div_lt_one hρ'0, hρ']; linarith
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖taylorCoeff H n‖ * ρ' ^ n ≤ B := by
    have hn : ‖(ρ' : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hρ'0.le]
    obtain ⟨B, hB⟩ := (taylor_hasSum_disc h.analytic hn).summable.tendsto_atTop_zero.norm.bddAbove_range
    refine ⟨max B 0, le_max_right _ _, fun n => le_trans ?_ (le_max_left _ _)⟩
    have := hB (mem_range_self n)
    rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ'0.le] at this
  have decay : ∀ n, ‖taylorCoeff H n‖ * ρ ^ n ≤ B * (ρ / ρ') ^ n := fun n => by
    have e : ρ ^ n = ρ' ^ n * (ρ / ρ') ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hρ'0.ne']
    rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg (div_nonneg hρ0.le hρ'0.le) _)
  have geo : Summable fun m : ℕ => B * (((m + 1 : ℕ) : ℝ) * (ρ / ρ') ^ (m + 1)) := by
    have hq' : ‖ρ / ρ'‖ < 1 := by rwa [Real.norm_of_nonneg (div_nonneg hρ0.le hρ'0.le)]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq'
    simp only [pow_one] at h1
    exact (h1.comp_injective (add_left_injective 1)).mul_left B
  have negbound : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖
      ≤ B * (((m + 1 : ℕ) : ℝ) * (ρ / ρ') ^ (m + 1)) := fun m => by
    rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (decay (m + 1)) (Nat.cast_nonneg _)
  have one_le : ∀ m : ℕ, (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := fun m => by exact_mod_cast Nat.succ_pos m
  have negnorm : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖ :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) negbound geo
  have s1 : Summable fun n => ‖c n‖ :=
    Summable.of_nat_of_neg_add_one
      (summable_of_ne_finset_zero (s := range (N + 1)) fun n hn => by rw [cnat, vanish n hn, zero_mul, norm_zero])
      (Summable.of_nonneg_of_le (fun m => norm_nonneg _)
        (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le m)) negnorm)
  have nneg : ∀ m : ℕ, ‖((-((m : ℤ) + 1) : ℤ) : ℂ) * c (-((m : ℤ) + 1))‖
      = ((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖ := fun m => by
    have e : ((-((m : ℤ) + 1) : ℤ) : ℂ) = -(((m + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [norm_mul, e, norm_neg, Complex.norm_natCast]
  have s2 : Summable fun n : ℤ => ‖(n : ℂ) * c n‖ :=
    Summable.of_nat_of_neg_add_one
      (summable_of_ne_finset_zero (s := range (N + 1)) fun n hn => by
        rw [cnat, vanish n hn, zero_mul, mul_zero, norm_zero])
      (negnorm.congr fun m => (nneg m).symm)
  refine ⟨s1, s2, fun θ => ?_, ?_⟩
  · set z : ℂ := (R : ℂ) * Complex.exp (θ * I) with hz
    have hzn : ‖z‖ = R := norm_circle hR0 θ
    have hze : z ∈ exterior := by change 1 < ‖z‖; rwa [hzn]
    have hzi : ‖z⁻¹‖ < 1 := by rw [norm_inv, hzn]; exact inv_lt_one_of_one_lt₀ hR
    have epos : ∀ n : ℕ, c (n : ℤ) * Complex.exp (((n : ℤ) : ℂ) * θ * I) = Q.coeff n * z ^ n := fun n => by
      rw [cnat, hz, mul_pow, ← Complex.exp_nat_mul, mul_assoc]; push_cast; ring_nf
    have zinv : z⁻¹ = (ρ : ℂ) * Complex.exp (-(θ * I)) := by
      rw [hz, mul_inv, ← Complex.exp_neg, hρ, Complex.ofReal_inv]
    have eneg : ∀ m : ℕ, c (-((m : ℤ) + 1)) * Complex.exp (((-((m : ℤ) + 1) : ℤ) : ℂ) * θ * I)
        = taylorCoeff H (m + 1) * (z⁻¹) ^ (m + 1) := fun m => by
      rw [cneg, zinv, mul_pow, ← Complex.exp_nat_mul, mul_assoc]; push_cast; ring_nf
    have hpos : HasSum (fun n : ℕ => c (n : ℤ) * Complex.exp (((n : ℤ) : ℂ) * θ * I)) (Q.eval z) := by
      simp only [epos]
      rw [eval_eq_sum_range' (by omega : Q.natDegree < N + 1) z]
      exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [vanish n hn, zero_mul]
    have hneg : HasSum (fun m : ℕ => c (-((m : ℤ) + 1)) * Complex.exp (((-((m : ℤ) + 1) : ℤ) : ℂ) * θ * I))
        (H z⁻¹) := by
      simp only [eneg]
      simpa [h.zero] using (hasSum_nat_add_iff' 1).mpr (taylor_hasSum_disc h.analytic hzi)
    rw [h.split z hze]
    exact (HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => c n * Complex.exp ((n : ℂ) * θ * I))
      hpos hneg).tsum_eq.symm
  · have boundc : ∀ m : ℕ, ‖c (-((m : ℤ) + 1))‖ ≤ B := fun m => by
      rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact (decay (m + 1)).trans (mul_le_of_le_one_right hB0 (pow_le_one₀ (div_nonneg hρ0.le hρ'0.le) hq.le))
    have negsq : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (fun m => ?_) (negnorm.mul_right B)
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (boundc m) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    set f : ℤ → ℝ := fun n => (n : ℝ) * ‖c n‖ ^ 2 with hf
    have fpos : Summable fun n : ℕ => f (n : ℤ) :=
      summable_of_ne_finset_zero (s := range (N + 1)) fun n hn => by simp [hf, cnat, vanish n hn]
    have fneg : ∀ m : ℕ, f (-((m : ℤ) + 1)) = -(((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖ ^ 2) := fun m => by
      simp only [hf]; push_cast; ring
    rw [tsum_of_nat_of_neg_add_one fpos (negsq.neg.congr fun m => (fneg m).symm)]
    have e1 : ∑' n : ℕ, f (n : ℤ) = ∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * R ^ (2 * n) := by
      rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => by simp [hf, cnat, vanish n hn])]
      refine sum_congr rfl fun n _ => ?_
      simp only [hf, cnat, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        Int.cast_natCast]; ring
    have e2 : ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * ρ ^ (2 * k)
        ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖c (-((m : ℤ) + 1))‖ ^ 2 := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_))
        (negsq.sum_le_tsum (range M) fun m _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      rw [cneg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; ring
    rw [e1, tsum_congr fneg, tsum_neg, ← sub_eq_add_neg]
    exact sub_le_sub_left e2 _

private theorem odd_laurent_area_radius {U E : ℂ → ℂ} {v : ℝ} {c₁ c₂ c₃ : ℂ} {Q : ℂ[X]} {H : ℂ → ℂ}
    (hU : ShiftedUnivalent U E v) (h : OddLaurentSplit U v c₁ c₂ c₃ Q H)
    {N : ℕ} (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) (M : ℕ) {r : ℝ} (hr : 1 < r) :
    ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2 * k)
      ≤ ∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2 * n) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  -- upper bound on ‖U z‖ on ‖z‖ = r
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hU.analytic.continuousOn.mono fun z (hz : z ∈ Metric.sphere (0 : ℂ) r) => by
      change 1 < ‖z‖; rwa [mem_sphere_zero_iff_norm.mp hz])
  -- uniform positive lower bound δ on ‖U z‖ for ‖z‖ ≥ r (so ‖invMap v (U z)‖ ≤ v²/(4δ) ≤ R/2)
  have hball_r : Metric.closedBall (0 : ℂ) r⁻¹ ⊆ disc := fun w hw =>
    mem_disc_of_norm_lt ((mem_closedBall_zero_iff.mp hw).trans_lt (inv_lt_one_of_one_lt₀ hr))
  obtain ⟨ME, hME⟩ := (isCompact_closedBall (0 : ℂ) r⁻¹).exists_bound_of_continuousOn
    (hU.rem_analytic.continuousOn.mono hball_r)
  have hME0 : 0 ≤ ME := (norm_nonneg _).trans (hME 0 (Metric.mem_closedBall_self (inv_nonneg.mpr hr0.le)))
  set R0 : ℝ := max (r + 1) (ME + 1) with hR0
  set K0 : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R0} with hK0
  have hK0c : IsCompact K0 :=
    (isCompact_closedBall (0 : ℂ) R0).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hK0ne : K0.Nonempty := ⟨(r : ℂ), by
    simp only [hK0, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact ⟨le_rfl, le_trans (by linarith) (le_max_left _ _)⟩⟩
  have hK0e : K0 ⊆ exterior := fun z hz => hr.trans_le hz.1
  obtain ⟨zmin, hzmin, hmin⟩ := hK0c.exists_isMinOn hK0ne (hU.analytic.continuousOn.mono hK0e).norm
  set δ : ℝ := min 1 ‖U zmin‖ with hδ
  have hδpos : 0 < δ := lt_min one_pos (norm_pos_iff.mpr (hU.nonzero zmin (hK0e hzmin)))
  have hUlow : ∀ z : ℂ, r ≤ ‖z‖ → δ ≤ ‖U z‖ := by
    intro z hz
    by_cases hle : ‖z‖ ≤ R0
    · exact (min_le_right _ _).trans (hmin ⟨hz, hle⟩)
    · push Not at hle
      have hze : z ∈ exterior := hr.trans_le hz
      have hzi : z⁻¹ ∈ Metric.closedBall (0 : ℂ) r⁻¹ := by
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_anti₀ hr0 hz
      have h1 := norm_sub_norm_le z (-E z⁻¹)
      rw [sub_neg_eq_add, norm_neg, ← hU.eq_add z hze] at h1
      have h2 := hME z⁻¹ hzi
      have h3 : ME + 1 ≤ R0 := le_max_right _ _
      exact (min_le_left _ _).trans (by linarith)
  obtain ⟨R, hGood, hrR, hbigR, hinvR⟩ := ((eventually_shiftedGoodRadius hU).and
    ((eventually_gt_atTop r).and
      ((eventually_ge_atTop (2 * C)).and
        (eventually_ge_atTop (v ^ 2 / (2 * δ)))))).exists
  have hbig : ∀ z : ℂ, ‖z‖ = r → ‖U z‖ ≤ R / 2 := fun z hz =>
    (hC z (mem_sphere_zero_iff_norm.mpr hz)).trans (by linarith)
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAe : A ⊆ exterior := fun z hz => hr.trans hz.1
  have hA₁o : IsOpen (U '' A) := s_isOpen_image hU hAo hAe
  have hA₁0 : ∀ w ∈ U '' A, w ≠ 0 := by rintro w ⟨z, hz, rfl⟩; exact hU.nonzero z (hAe hz)
  have hdisj : Disjoint (U '' A) (invMap v '' (U '' A)) := by
    rw [Set.disjoint_left]
    rintro w ⟨z₁, hz₁, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, h⟩
    have h2 : U z₁ * U z₂ = -(((v : ℂ) ^ 2) / 4) := by
      simp only [invMap] at h
      have hne := hU.nonzero z₂ (hAe hz₂)
      rw [← h, div_mul_cancel₀ _ hne]
    exact hU.disjoint_inv z₁ (hAe hz₁) z₂ (hAe hz₂) h2
  have hA₁sub : U '' A ⊆ sSwept U R := s_annulus_subset_swept hU hGood hr hbig
  have hA₂sub : invMap v '' (U '' A) ⊆ sSwept U R := by
    rintro w ⟨w₁, ⟨z, hz, rfl⟩, rfl⟩
    refine s_small_mem_swept hU hGood ?_
    rw [invMap_norm hU.vpos]
    have hlow : δ ≤ ‖U z‖ := hUlow z hz.1.le
    have h1 : v ^ 2 / (4 * ‖U z‖) ≤ v ^ 2 / (4 * δ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h2 : v ^ 2 / (4 * δ) ≤ R / 2 := by
      have : v ^ 2 / (2 * δ) ≤ R := hinvR
      linarith [show v ^ 2 / (4 * δ) = (v ^ 2 / (2 * δ)) / 2 by ring]
    exact h1.trans h2
  have hWsub : (U '' A ∪ invMap v '' (U '' A)) ∩ {w : ℂ | v / 2 < ‖w‖}
      ⊆ sSwept U R ∩ {w : ℂ | v / 2 < ‖w‖} :=
    inter_subset_inter_left _ (union_subset hA₁sub hA₂sub)
  have lower := odd_annulus_lower hU h hN hN1 hr hrR M
  have eqhalf := area_eq_outer_half hU.vpos c₁ c₂ c₃ hA₁o hA₁0 hdisj
  have mono := lintegral_mono_set (μ := volume)
    (f := fun w => ENNReal.ofReal (‖oddDeriv v c₁ c₂ c₃ w‖ ^ 2)) hWsub
  have upper := odd_weighted_swept_le hU hGood c₁ c₂ c₃
  have total : ENNReal.ofReal (π * ((∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * (R ^ (2 * n) - r ^ (2 * n)))
        + ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * ((r⁻¹) ^ (2 * k) - (R⁻¹) ^ (2 * k))))
      ≤ ENNReal.ofReal (∫ θ in (-π)..π,
          (∫ x in (v / 2 / ‖sCurve U R θ‖)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * sCurve U R θ)‖ ^ 2)
            * (conj (sCurve U R θ) * sVel U R θ).im) :=
    lower.trans (eqhalf.le.trans (mono.trans upper))
  set Ival : ℝ := ∫ θ in (-π)..π,
    (∫ x in (v / 2 / ‖sCurve U R θ‖)..1, x * ‖oddDeriv v c₁ c₂ c₃ ((x : ℂ) * sCurve U R θ)‖ ^ 2)
      * (conj (sCurve U R θ) * sVel U R θ).im with hIval
  have hIval0 : 0 ≤ Ival := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => ?_
    have hbigθ : v / 2 < ‖sCurve U R θ‖ := by linarith [(s_factor hU hGood θ).2.2, hGood.v_lt]
    have hs0pos : 0 < v / 2 / ‖sCurve U R θ‖ := div_pos (by positivity [hU.vpos]) (by linarith [hU.vpos])
    have hs0lt1 : v / 2 / ‖sCurve U R θ‖ ≤ 1 := (div_le_one (by linarith [hU.vpos])).mpr hbigθ.le
    exact mul_nonneg (intervalIntegral.integral_nonneg hs0lt1 fun x hx =>
      mul_nonneg (hs0pos.le.trans hx.1) (sq_nonneg _)) (hGood.turning θ).le
  rw [ENNReal.ofReal_le_ofReal_iff hIval0] at total
  obtain ⟨s1, s2, hF, hbound⟩ := odd_splitFourier_facts h hGood.one_lt hN M
  set c := splitFourier Q H R with hc
  have hper : sCurve U R π = sCurve U R (-π) := by
    have := sCurve_periodic U R (-π); rwa [show -π + 2 * π = π by ring] at this
  have hφ2 : sArg E R π = sArg E R (-π) + 2 * π := by
    have := sArg_add E R (-π); rwa [show -π + 2 * π = π by ring] at this
  have green := laurent_polar_green hU.vpos c₁ c₂ c₃ (sCurve U R) (sVel U R) (sArg E R)
    (sCurve_hasDerivAt hU hGood.one_lt) (sVel_continuous hU hGood.one_lt) hper
    (fun θ => by linarith [(s_factor hU hGood θ).2.2, hGood.v_lt])
    (s_polar hU hGood) (sArg_hasDerivAt hU hGood) hφ2
  have hfun : (fun θ => oddEval v c₁ c₂ c₃ (sCurve U R θ))
      = fun θ : ℝ => ∑' n : ℤ, c n * Complex.exp ((n : ℂ) * θ * I) := funext hF
  have hder : ∀ θ : ℝ, oddDeriv v c₁ c₂ c₃ (sCurve U R θ) * sVel U R θ
      = ∑' n : ℤ, ((n : ℂ) * c n * I) * Complex.exp ((n : ℂ) * θ * I) := by
    intro θ
    have hγ0 : sCurve U R θ ≠ 0 := norm_pos_iff.mp (by linarith [(s_factor hU hGood θ).2.2, hGood.one_lt])
    have d1 : HasDerivAt (fun x => oddEval v c₁ c₂ c₃ (sCurve U R x))
        (oddDeriv v c₁ c₂ c₃ (sCurve U R θ) * sVel U R θ) θ :=
      (oddEval_hasDerivAt v c₁ c₂ c₃ hγ0).comp θ (sCurve_hasDerivAt hU hGood.one_lt θ)
    rw [hfun] at d1
    exact d1.unique (fourier_hasDerivAt c s1 s2 θ)
  have value : Ival = π * ∑' n : ℤ, (n : ℝ) * ‖c n‖ ^ 2 := by
    have e : ∀ θ : ℝ, (oddDeriv v c₁ c₂ c₃ (sCurve U R θ) * sVel U R θ)
          * conj (oddEval v c₁ c₂ c₃ (sCurve U R θ))
        = (∑' n : ℤ, ((n : ℂ) * c n * I) * Complex.exp ((n : ℂ) * θ * I))
          * conj (∑' n : ℤ, c n * Complex.exp ((n : ℂ) * θ * I)) := fun θ => by
      rw [hder, congrFun hfun θ]
    simp only [e] at green
    rw [fourier_green c s1 s2] at green
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have : (Ival : ℂ) = ((π * ∑' n : ℤ, (n : ℝ) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hIval, green, div_eq_iff h2I, ofReal_mul]; ring
    exact_mod_cast this
  rw [value] at total
  have key := total.trans (mul_le_mul_of_nonneg_left hbound Real.pi_pos.le)
  have key' := le_of_mul_le_mul_left key Real.pi_pos
  simp only [mul_sub, sum_sub_distrib] at key'
  linarith

/-- **Odd-Laurent area inequality:** for a shifted univalent map `U(z) = z + E(1/z)` avoiding `0` with
`U(z₁) U(z₂) ≠ -v²/4`, and an odd Laurent polynomial `Φ` under `w ↦ -v²/(4w)` with `Φ(U(z)) = Q(z) + H(1/z)`,
we have `Σ k |h_k|² ≤ Σ n |q_n|²`. -/
theorem odd_laurent_area {U E : ℂ → ℂ} {v : ℝ} {c₁ c₂ c₃ : ℂ} {Q : ℂ[X]} {H : ℂ → ℂ}
    (hU : ShiftedUnivalent U E v) (h : OddLaurentSplit U v c₁ c₂ c₃ Q H)
    {N : ℕ} (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2
      ≤ ∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 := by
  have left : Tendsto (fun r : ℝ => ∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2 * k))
      (𝓝[>] 1) (𝓝 (∑ k ∈ range (M + 1), (k : ℝ) * ‖taylorCoeff H k‖ ^ 2)) := by
    have hc : ContinuousAt (fun r : ℝ => ∑ k ∈ range (M + 1),
        (k : ℝ) * ‖taylorCoeff H k‖ ^ 2 * (r⁻¹) ^ (2 * k)) 1 :=
      tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((tendsto_inv₀ one_ne_zero).pow _)
    have := hc.tendsto
    simp only [inv_one, one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have right : Tendsto (fun r : ℝ => ∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2 * n))
      (𝓝[>] 1) (𝓝 (∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2)) := by
    have hc : Continuous fun r : ℝ => ∑ n ∈ range (N + 1), (n : ℝ) * ‖Q.coeff n‖ ^ 2 * r ^ (2 * n) := by
      fun_prop
    have := hc.tendsto 1
    simp only [one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto left right ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact odd_laurent_area_radius hU h hN hN1 M hr

end KubotaFifthArea
end Springer

