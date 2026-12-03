/-
The maps `z (1 + z^(-q))^(2/q)`: membership in the class, the image, and all inverse coefficients. At the least prime
divisor of `n + 1` the `n`th inverse coefficient has the modulus of the conjectured bound.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.Residue
public import Springer.PolynomialCoeff
public import Springer.LowCoefficients

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset
open scoped Topology Nat
namespace Springer

/-- The map `z (1 + z^(-q))^(2/q)`, with the principal power. -/
def slitFamily (q : ℕ) (z : ℂ) := z * (1 + (z⁻¹)^q) ^ ((2:ℂ)/q)

private theorem one_add_pow_slit {q : ℕ} (hq : q≠0) {t : ℂ} (ht : ‖t‖<1) : 1 + t^q ∈ slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg t) ht hq

private theorem inv_norm_lt {z : ℂ} (hz : z∈exterior) : ‖z⁻¹‖<1 := by
  have h : 1<‖z‖ := hz
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ h

private theorem factor_ne {q : ℕ} (hq : q≠0) {t : ℂ} (ht : ‖t‖<1) : (1 + t^q) ^ ((2:ℂ)/q) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => slitPlane_ne_zero (one_add_pow_slit hq ht) h.1

private theorem factor_analytic {q : ℕ} (hq : q≠0) {t : ℂ} (ht : ‖t‖<1) (α : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (1 + s^q) ^ α) t :=
  (analyticAt_const.add (analyticAt_id.pow q)).cpow analyticAt_const (one_add_pow_slit hq ht)

private theorem slitFamily_pow {q : ℕ} (hq : q≠0) {z : ℂ} (hz : z≠0) :
    slitFamily q z ^ q = z^q + 2 + (z^q)⁻¹ := by
  have hqc : (q:ℂ)≠0 := by exact_mod_cast hq
  have h : ((1 + (z⁻¹)^q) ^ ((2:ℂ)/q)) ^ q = (1 + (z⁻¹)^q)^2 := by
    rw [← Complex.cpow_nat_mul, show (q:ℂ)*((2:ℂ)/q) = ((2:ℕ):ℂ) by push_cast; field_simp, Complex.cpow_natCast]
  unfold slitFamily
  rw [mul_pow, h, inv_pow]
  have : z^q ≠ 0 := pow_ne_zero q hz
  field_simp
  ring

/-- `u + 1/u` takes each value once outside the closed unit disk. -/
theorem joukowski_injective {a b : ℂ} (ha : 1<‖a‖) (hb : 1<‖b‖) (h : a + a⁻¹ = b + b⁻¹) : a = b := by
  have ha0 : a≠0 := norm_pos_iff.mp (lt_trans zero_lt_one ha)
  have hb0 : b≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hb)
  have hprod : (a-b)*(a*b-1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · exact sub_eq_zero.mp h1
  · have h2 : ‖a‖*‖b‖ = 1 := by rw [← norm_mul, sub_eq_zero.mp h1, norm_one]
    nlinarith

private theorem one_lt_norm_pow {q : ℕ} (hq : q≠0) {z : ℂ} (hz : z∈exterior) : 1<‖z^q‖ := by
  rw [norm_pow]
  exact one_lt_pow₀ hz hq

private theorem slitFamily_profile {q : ℕ} (hq : q≠0) (t : ℂ) :
    profile (slitFamily q) t = (1 + t^q) ^ ((2:ℂ)/q) := by
  by_cases h : t=0
  · simp [h, zero_pow hq]
  simp only [profile, if_neg h, slitFamily, inv_inv]
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- For every `q ≥ 2` the map belongs to the class. -/
theorem slitFamily_sigma {q : ℕ} (hq : 2≤q) : Sigma (slitFamily q) := by
  have hq0 : q≠0 := by omega
  have hprof : profile (slitFamily q) = fun t => (1 + t^q) ^ ((2:ℂ)/q) := funext (slitFamily_profile hq0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz0 : z≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
    unfold slitFamily
    exact analyticAt_id.mul ((factor_analytic hq0 (inv_norm_lt hz) _).comp (f := fun s : ℂ => s⁻¹)
      (analyticAt_inv hz0))
  · intro a ha b hb h
    have ha0 : a≠0 := norm_pos_iff.mp (lt_trans zero_lt_one ha)
    have hb0 : b≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hb)
    have hpow : a^q = b^q := by
      apply joukowski_injective (one_lt_norm_pow hq0 ha) (one_lt_norm_pow hq0 hb)
      have e := congrArg (fun w => w^q) h
      simp only [slitFamily_pow hq0 ha0, slitFamily_pow hq0 hb0] at e
      linear_combination e
    unfold slitFamily at h
    rw [inv_pow, inv_pow, hpow, ← inv_pow] at h
    exact mul_right_cancel₀ (factor_ne hq0 (inv_norm_lt hb)) h
  · intro t ht
    rw [hprof]
    exact factor_analytic hq0 (by simpa [disc] using ht) _
  · rw [hprof]
    have h1 : HasDerivAt (fun s : ℂ => 1 + s^q) 0 0 := by
      have h := (hasDerivAt_pow q (0:ℂ)).const_add 1
      rwa [zero_pow (by omega : q-1≠0), mul_zero] at h
    have h2 := h1.cpow_const (c := (2:ℂ)/q) (by simpa [zero_pow hq0] using Complex.one_mem_slitPlane)
    simpa using h2.deriv

/-- A number whose sum with its inverse is real and in `[-2, 2]` has modulus one. -/
theorem norm_eq_one_of_add_inv {u : ℂ} (hu : u≠0) {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) (h : u + u⁻¹ = (s:ℂ)) :
  ‖u‖ = 1 := by
  have hq1 : u^2 - (s:ℂ)*u + 1 = 0 := by
    rw [← h]; field_simp; ring
  obtain ⟨hs1, hs2⟩ := hs
  have hre := congrArg Complex.re hq1
  have him := congrArg Complex.im hq1
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im] at hre him
  have hsq : ‖u‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : u.im * (2*u.re - s) = 0 := by linear_combination him
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [h3] at hre ⊢
      have h4 : s^2 ≤ 4 := by nlinarith
      have h5 : (u.re - s/2)^2 = s^2/4 - 1 := by linear_combination hre
      have h6 : (u.re - s/2)^2 = 0 := le_antisymm (by rw [h5]; linarith) (sq_nonneg _)
      have h7 : u.re - s/2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp h6
      have h8 : s^2 = 4 := by rw [h6] at h5; linarith
      have h9 : u.re = s/2 := by linarith
      rw [h9]; linear_combination h8/4
    · have h4 : s = 2*u.re := by linarith
      rw [h4] at hre
      linear_combination -hre
  nlinarith [norm_nonneg u]

/-- The image of the exterior is the set of points whose `q`th power does not lie in the real segment `[0, 4]`:
the complement of `q` radial slits of length `4^(1/q) = 2^(2/q)`. -/
theorem slitFamily_image {q : ℕ} (hq : 2≤q) :
    slitFamily q '' exterior = {w : ℂ | ¬∃ r ∈ Icc (0:ℝ) 4, w^q = (r:ℂ)} := by
  have hq0 : q≠0 := by omega
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨r, hr, h⟩
    have hz0 : z≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
    have hu := one_lt_norm_pow hq0 hz
    rw [slitFamily_pow hq0 hz0] at h
    have h1 := norm_eq_one_of_add_inv (pow_ne_zero q hz0) (s := r-2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      (by push_cast; linear_combination h)
    linarith
  · intro hw
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((w^q-2)^2-4) (n:=2) two_pos
    set u := (w^q-2+s)/2 with hudef
    have hquad : u^2 - (w^q-2)*u + 1 = 0 := by
      rw [hudef]; linear_combination hs/4
    have hu0 : u≠0 := by
      intro h; rw [h] at hquad; simp at hquad
    have hsum : u + u⁻¹ = w^q-2 := by
      field_simp
      linear_combination hquad
    have hune : ‖u‖≠1 := by
      intro h
      apply hw
      have hconj : u⁻¹ = (starRingEnd ℂ) u := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
      have hre : |u.re| ≤ 1 := h ▸ Complex.abs_re_le_norm u
      obtain ⟨h1, h2⟩ := abs_le.mp hre
      refine ⟨2*u.re+2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hconj, Complex.add_conj] at hsum
      push_cast at hsum ⊢
      linear_combination -hsum
    obtain ⟨v, hv1, hv0, hvsum⟩ : ∃ v : ℂ, 1<‖v‖ ∧ v≠0 ∧ v + v⁻¹ = w^q-2 := by
      rcases lt_or_gt_of_ne hune with h | h
      · refine ⟨u⁻¹, ?_, inv_ne_zero hu0, by rw [inv_inv, add_comm]; exact hsum⟩
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr h
      · exact ⟨u, h, hu0, hsum⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq v (n:=q) (by omega)
    have hzext : 1<‖z‖ := by
      by_contra h
      have : ‖v‖ ≤ 1 := by
        rw [← hz, norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (not_lt.mp h)
      linarith
    have hz0 : z≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hzext)
    have hg0 : slitFamily q z ≠ 0 := mul_ne_zero hz0 (factor_ne hq0 (inv_norm_lt hzext))
    have hpow : slitFamily q z ^ q = w^q := by
      rw [slitFamily_pow hq0 hz0, hz]
      linear_combination hvsum
    set ζ := w / slitFamily q z with hζdef
    have hζ : ζ^q = 1 := by
      rw [hζdef, div_pow, ← hpow, div_self (pow_ne_zero q hg0)]
    have hζn : ‖ζ‖ = 1 := by
      have h := congrArg norm hζ
      rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hq0).mp h
    refine ⟨ζ*z, ?_, ?_⟩
    · show 1<‖ζ*z‖
      rw [norm_mul, hζn, one_mul]; exact hzext
    · have e : ((ζ*z)⁻¹)^q = (z⁻¹)^q := by
        rw [mul_inv, mul_pow, inv_pow, hζ, inv_one, one_mul]
      have : slitFamily q (ζ*z) = ζ * slitFamily q z := by
        unfold slitFamily; rw [e, mul_assoc]
      rw [this, hζdef, div_mul_cancel₀ w hg0]

/-- A function that is the sum of a power series near zero has these Taylor coefficients. -/
private theorem taylorCoeff_of_hasSum {G : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ t : ℂ in 𝓝 0, HasSum (fun n => c n * t^n) (G t)) (n : ℕ) : taylorCoeff G n = c n := by
  have hp : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with t ht
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using ht
  have e := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have e2 := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) e
  simp only [FormalMultilinearSeries.coeff_ofScalars] at e2
  exact e2.symm

private theorem smeval_descPochhammer (r : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval r = ∏ j ∈ range n, (r-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

private theorem choose_eq_realBinom (x : ℝ) (k : ℕ) : Ring.choose (x:ℂ) k = (realBinom x k : ℂ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (x:ℂ) k
  rw [smeval_descPochhammer, nsmul_eq_mul] at h
  have hk : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold realBinom
  push_cast
  rw [eq_div_iff hk, h, mul_comm]

/-- The Taylor coefficients of `(1 + t^q)^α`. -/
private theorem taylorCoeff_binomial {q : ℕ} (hq : q≠0) (α : ℂ) (N : ℕ) :
    taylorCoeff (fun t : ℂ => (1 + t^q)^α) N = if q ∣ N then Ring.choose α (N/q) else 0 := by
  apply taylorCoeff_of_hasSum (c := fun n => if q ∣ n then Ring.choose α (n/q) else 0)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
  have ht1 : ‖t‖<1 := by simpa using ht
  have hx : t^q ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    have : ‖t^q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht1 hq
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_lt_one.mpr this
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hx
  have h2 : HasSum (fun k => Ring.choose α k * (t^q)^k) ((1 + t^q)^α) := by
    simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h
  have hinj : Function.Injective (fun k : ℕ => q*k) := fun a b e => mul_left_cancel₀ hq e
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    have : ¬q ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    simp [this]
  · refine h2.congr_fun fun k => ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hq),
      pow_mul]

/-- All inverse coefficients of the map: the `n`th vanishes unless `q` divides `n + 1 = q k`, and then it is
`-(1/n) binom(2n/q, k)`. -/
theorem slitFamily_inverseCoeff {q : ℕ} (hq : 2≤q) {n : ℕ} (hn : n≠0) :
    inverseCoeff (slitFamily q) n =
      if q ∣ n+1 then -((realBinom (2*(n:ℝ)/(q:ℝ)) ((n+1)/q) / n : ℝ) : ℂ) else 0 := by
  have hq0 : q≠0 := by omega
  have hqc : (q:ℂ)≠0 := by exact_mod_cast hq0
  have H := inverse_residue (slitFamily_sigma hq) hn
  have E : (fun t => profile (slitFamily q) t^n) =ᶠ[𝓝 (0:ℂ)]
      fun t => (1 + t^q)^(((2*(n:ℝ)/(q:ℝ) : ℝ)) : ℂ) := by
    refine Eventually.of_forall fun t => ?_
    simp only [slitFamily_profile hq0]
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  rw [taylorCoeff_congr E, taylorCoeff_binomial hq0] at H
  have hnc : (n:ℂ)≠0 := by exact_mod_cast hn
  split_ifs with hd
  · rw [if_pos hd, choose_eq_realBinom] at H
    push_cast at H ⊢
    rw [← neg_div, eq_div_iff hnc, mul_comm]
    exact H
  · rw [if_neg hd, neg_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hnc

/-- At the least prime divisor `q` of `n + 1` the modulus of the `n`th inverse coefficient is the conjectured
bound. -/
theorem slitFamily_attains_sigmaBound {n : ℕ} (hn : n≠0) :
    Sigma (slitFamily (n+1).minFac) ∧ ‖inverseCoeff (slitFamily (n+1).minFac) n‖ = sigmaBound n := by
  set q := (n+1).minFac with hqdef
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hq : 2≤q := hqp.two_le
  have hd : q ∣ n+1 := Nat.minFac_dvd _
  refine ⟨slitFamily_sigma hq, ?_⟩
  rw [slitFamily_inverseCoeff hq hn, if_pos hd, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
  · rfl
  set k := (n+1)/q with hk
  have hkq : q*k = n+1 := Nat.mul_div_cancel' hd
  apply div_nonneg _ (Nat.cast_nonneg n)
  unfold realBinom
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.prod_nonneg
  intro j hj
  have hjk : j<k := Finset.mem_range.mp hj
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hjR : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have hnR : (q:ℝ)*k = n+1 := by exact_mod_cast hkq
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [sub_nonneg, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hjR (by linarith : (0:ℝ) ≤ q)]

end Springer
