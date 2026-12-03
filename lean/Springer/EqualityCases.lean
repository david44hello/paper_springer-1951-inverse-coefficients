/-
Two classical facts used or quoted: the equality statement of the Jenkins-Duren bound, which at order two is the
equality statement of Schiffer and Golusin; and Springer's estimate `|B_n| ≤ 2^n / n`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.CoefficientBounds
public import Springer.Netanyahu
public import Springer.KoebeFlowMap

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset Polynomial
open scoped Real Topology ComplexConjugate Polynomial
namespace Springer

variable {g : ℂ → ℂ}

private theorem inv_mem_disc {z : ℂ} (hz : z ∈ exterior) : z⁻¹ ∈ disc := by
  have h : 1 < ‖z‖ := hz
  rw [disc, mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ h

private theorem ne_zero_of_exterior {z : ℂ} (hz : z ∈ exterior) : z ≠ 0 :=
  norm_pos_iff.mp (lt_trans zero_lt_one hz)

/-! ### Omitted values and Springer's estimate -/

/-- A value omitted by a map of the class has modulus at most `2`. -/
theorem omitted_norm_le_two (hg : Sigma g) {c : ℂ} (hc : ∀ z ∈ exterior, g z ≠ c) : ‖c‖ ≤ 2 := by
  have h0m : (0:ℂ) ∈ disc := by simp [disc]
  set A := profile g with hA
  set D : ℂ → ℂ := fun x => A x - x*c with hD
  have hDa : AnalyticOnNhd ℂ D disc := fun x hx => (hg.regular x hx).sub (analyticAt_id.mul analyticAt_const)
  have hDx (x : ℂ) (hx : x ≠ 0) : D x = x * (g x⁻¹ - c) := by
    simp only [hD, hA, profile, ite_eq_right hx]; ring
  have hext {x : ℂ} (hx : x ∈ disc) (h0 : x ≠ 0) : x⁻¹ ∈ exterior := by
    change 1 < ‖x⁻¹‖
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
    simpa [disc] using hx
  have hD0 : D 0 = 1 := by simp [hD, hA]
  have hDne (x : ℂ) (hx : x ∈ disc) : D x ≠ 0 := by
    by_cases h0 : x = 0
    · rw [h0, hD0]; exact one_ne_zero
    rw [hDx x h0]
    exact mul_ne_zero h0 (sub_ne_zero.mpr (hc _ (hext hx h0)))
  set f : ℂ → ℂ := fun x => x^1 * (D x)⁻¹ with hf
  have hfa : AnalyticOnNhd ℂ f disc := fun x hx => (analyticAt_id.pow 1).mul ((hDa x hx).inv (hDne x hx))
  have hfx (x : ℂ) (hx : x ≠ 0) : f x = (g x⁻¹ - c)⁻¹ := by
    simp only [hf, pow_one, hDx x hx, mul_inv, mul_inv_cancel_left₀ hx]
  have hf0 : f 0 = 0 := by simp [hf]
  have hfne (x : ℂ) (hx : x ∈ disc) (h0 : x ≠ 0) : f x ≠ 0 := by
    rw [hfx x h0]
    exact inv_ne_zero (sub_ne_zero.mpr (hc _ (hext hx h0)))
  have hfi : InjOn f disc := by
    intro x hx y hy hxy
    by_cases h0 : x = 0
    · by_contra h
      have hy0 : y ≠ 0 := fun e => h (h0.trans e.symm)
      exact hfne y hy hy0 (by rw [← hxy, h0, hf0])
    by_cases h1 : y = 0
    · exact absurd (by rw [hxy, h1, hf0]) (hfne x hx h0)
    rw [hfx x h0, hfx y h1] at hxy
    exact inv_injective (hg.univalent (hext hx h0) (hext hy h1) (sub_left_inj.mp (inv_injective hxy)))
  have hDd : HasDerivAt D (-c) 0 := by
    have h1 := (hg.regular 0 h0m).differentiableAt.hasDerivAt
    rw [hg.centered] at h1
    have h := h1.sub ((hasDerivAt_id (0:ℂ)).mul_const c)
    simpa [hD, hA, Pi.sub_def] using h
  have hinvd : HasDerivAt (fun x => (D x)⁻¹) c 0 := by
    have h := hDd.inv (by rw [hD0]; exact one_ne_zero)
    refine h.congr_deriv ?_
    rw [hD0]
    ring
  have hf1 : HasDerivAt f 1 0 := by
    have h := (hasDerivAt_id (0:ℂ)).mul hinvd
    have e : f = fun x => x * (D x)⁻¹ := by funext x; simp only [hf, pow_one]
    rw [e]
    refine h.congr_deriv ?_
    simp [hD0]
  have h2 := second_coeff_norm_le_two hfa hfi hf0 hf1
  have hc2 : taylorCoeff f 2 = c := by
    have hia : AnalyticAt ℂ (fun x => (D x)⁻¹) 0 := (hDa 0 h0m).inv (hDne 0 h0m)
    rw [hf, taylorCoeff_shift hia, ite_eq_left (by norm_num : 1 ≤ 2)]
    change taylorCoeff (fun x => (D x)⁻¹) 1 = c
    simp [taylorCoeff, iteratedDeriv_one, hinvd.deriv]
  rwa [hc2] at h2

/-- A map of the class satisfies `|g z| ≤ 2 |z|` outside the unit disk. -/
theorem norm_le_two_mul (hg : Sigma g) {z : ℂ} (hz : z ∈ exterior) : ‖g z‖ ≤ 2*‖z‖ := by
  set r := ‖z‖ with hr
  have hr1 : 1 < r := hz
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have omitted : ∀ y ∈ exterior, dilateMap g r y ≠ g z / (r:ℂ) := by
    intro y hy h
    have hry : (r:ℂ)*y ∈ exterior := by
      change 1 < ‖(r:ℂ)*y‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact one_lt_mul_of_lt_of_le hr1 (le_of_lt hy)
    have h1 : g ((r:ℂ)*y) = g z := (div_left_inj' hrc).mp h
    have h2 := congrArg norm (hg.univalent hry hz h1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← hr] at h2
    have h3 : (1:ℝ) < ‖y‖ := hy
    have : r * ‖y‖ = r * 1 := by rw [h2, mul_one]
    exact h3.ne' (mul_left_cancel₀ hr0.ne' this)
  have h := omitted_norm_le_two (hg.dilateMap hr1) omitted
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_le_iff₀ hr0] at h

/-- **Springer's estimate** `|B_n| ≤ 2^n / n`. -/
theorem springer_estimate (hg : Sigma g) {n : ℕ} (hn : n ≠ 0) : ‖inverseCoeff g n‖ ≤ 2^n / n := by
  have hbound (t : ℂ) (ht : t ∈ disc) : ‖profile g t‖ ≤ 2 := by
    by_cases h0 : t = 0
    · rw [h0, profile_zero, norm_one]; norm_num
    have hz : t⁻¹ ∈ exterior := by
      change 1 < ‖t⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
      simpa [disc] using ht
    have h := norm_le_two_mul hg hz
    rw [profile, ite_eq_right h0, norm_mul]
    calc ‖t‖ * ‖g t⁻¹‖ ≤ ‖t‖ * (2 * ‖t⁻¹‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = 2 := by
        rw [norm_inv]
        have : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        field_simp
  have radius (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
      ‖taylorCoeff (fun t => profile g t^n) (n+1)‖ * R^(n+1) ≤ 2^n := by
    have hsub : closedBall (0:ℂ) R ⊆ disc := closedBall_subset_ball hR1
    have han : AnalyticOnNhd ℂ (fun t => profile g t^n) (closedBall 0 R) := fun t ht =>
      (hg.regular t (hsub ht)).pow n
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n+1) hR0
      (han.differentiableOn.diffContOnCl_ball Subset.rfl) (C := 2^n) (fun t ht => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound t (hsub (sphere_subset_closedBall ht))) n)
    have hf : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [taylorCoeff, norm_div, Complex.norm_natCast, ← le_div_iff₀ (pow_pos hR0 _), div_le_iff₀ hf]
    refine h.trans_eq ?_
    ring
  have top : ‖taylorCoeff (fun t => profile g t^n) (n+1)‖ ≤ 2^n := by
    have hlim : Tendsto (fun R : ℝ => ‖taylorCoeff (fun t => profile g t^n) (n+1)‖ * R^(n+1)) (𝓝[<] 1)
        (𝓝 ‖taylorCoeff (fun t => profile g t^n) (n+1)‖) := by
      have hc : Continuous (fun R : ℝ => ‖taylorCoeff (fun t => profile g t^n) (n+1)‖ * R^(n+1)) := by
        fun_prop
      have h := hc.tendsto 1
      rw [one_pow, mul_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    have h0 : ∀ᶠ R in 𝓝[<] (1:ℝ), 0 < R :=
      (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [h0, self_mem_nhdsWithin] with R hR0 hR1
    exact radius R hR0 hR1
  have hnr : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := congrArg norm (inverse_residue hg hn)
  rw [norm_mul, norm_neg, Complex.norm_natCast] at h
  rw [le_div_iff₀ hnr, mul_comm, h]
  exact top

/-! ### Equality in the Jenkins-Duren bound -/

/-- The map `z (1 + a z^(-q))^(2/q)`, with the principal power. -/
def rotatedSlit (q : ℕ) (a : ℂ) (z : ℂ) := z * (1 + a * (z⁻¹)^q) ^ ((2:ℂ)/q)

/-- For `|a| = 1` and `q ≥ 2` the map is a rotation of the slit map, so it belongs to the class. -/
theorem rotatedSlit_sigma {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : ‖a‖ = 1) : Sigma (rotatedSlit q a) := by
  have hq0 : q ≠ 0 := by omega
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq a (n := q) (by omega)
  have hω1 : ‖ω‖ = 1 := by
    have h := congrArg norm hω
    rw [norm_pow, ha] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hq0).mp h
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by rw [hω1]; exact one_pos)
  have hs := slitFamily_sigma hq
  have e : rotatedSlit q a = fun z => ω * slitFamily q (ω⁻¹*z) := by
    funext z
    rw [rotatedSlit, slitFamily, mul_inv, inv_inv, mul_pow, hω]
    rw [show ω * (ω⁻¹ * z * (1 + a * z⁻¹^q) ^ ((2:ℂ)/q)) =
      (ω * ω⁻¹) * (z * (1 + a * z⁻¹^q) ^ ((2:ℂ)/q)) by ring, mul_inv_cancel₀ hω0, one_mul]
  have hrot {z : ℂ} (hz : z ∈ exterior) : ω⁻¹*z ∈ exterior := by
    change 1 < ‖ω⁻¹*z‖
    rw [norm_mul, norm_inv, hω1, inv_one, one_mul]; exact hz
  have hprof : profile (rotatedSlit q a) = fun t => profile (slitFamily q) (ω*t) := by
    funext t
    by_cases h : t = 0
    · simp [h]
    rw [profile, ite_eq_right h, profile, ite_eq_right (mul_ne_zero hω0 h), e, mul_inv]
    ring
  have hmem {t : ℂ} (ht : t ∈ disc) : ω*t ∈ disc := by
    simpa [disc, norm_mul, hω1] using ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [e]
    exact analyticAt_const.mul ((hs.analytic _ (hrot hz)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)
  · intro x hx y hy hxy
    rw [e] at hxy
    have h := hs.univalent (hrot hx) (hrot hy) (mul_left_cancel₀ hω0 hxy)
    exact mul_left_cancel₀ (inv_ne_zero hω0) h
  · intro t ht
    rw [hprof]
    exact (hs.regular _ (hmem ht)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  · rw [hprof, deriv_comp_mul_left ω (profile (slitFamily q)) 0, mul_zero, hs.centered, smul_zero]

/-- The coefficients of the rotated slit map up to the order `2 m`, where `q = 2 m + 1`. -/
private theorem rotatedSlit_coeffs {m : ℕ} (hm : 1 ≤ m) (a : ℂ) :
    (∀ k, 1 ≤ k → k < m → forwardCoeff (rotatedSlit (2*m+1) a) k = 0) ∧
      forwardCoeff (rotatedSlit (2*m+1) a) (2*m) = (2:ℂ)/((2*m+1 : ℕ) : ℂ) * a := by
  set q := 2*m+1 with hq
  have hq0 : q ≠ 0 := by omega
  set F : ℂ → ℂ := fun x => (1 + a*x) ^ ((2:ℂ)/q) with hF
  have h1a : AnalyticAt ℂ (fun x : ℂ => 1 + a*x) 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hs : (1:ℂ) + a*0 ∈ slitPlane := by simp [one_mem_slitPlane]
  have hFa : AnalyticAt ℂ F 0 := h1a.cpow analyticAt_const hs
  have hprof : profile (rotatedSlit q a) = fun t => F (t^q) := by
    funext t
    by_cases h : t = 0
    · simp [h, hF, zero_pow hq0]
    rw [profile, ite_eq_right h, rotatedSlit, inv_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have coeff (k : ℕ) : forwardCoeff (rotatedSlit q a) k = if q ∣ k+1 then taylorCoeff F ((k+1)/q) else 0 := by
    rw [forwardCoeff, hprof, taylorCoeff_comp_pow hFa hq0]
  constructor
  · intro k _ hk
    rw [coeff, ite_eq_right]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · have hd : HasDerivAt F ((2:ℂ)/q * a) 0 := by
      have h1 : HasDerivAt (fun x : ℂ => 1 + a*x) a 0 := by
        simpa using ((hasDerivAt_id (0:ℂ)).const_mul a).const_add 1
      have h := h1.cpow_const (c := (2:ℂ)/q) hs
      simpa [hF] using h
    rw [coeff, ← hq, ite_eq_left (dvd_refl q), Nat.div_self (Nat.pos_of_ne_zero hq0)]
    simp [taylorCoeff, iteratedDeriv_one, hd.deriv]

/-- Equality in the Jenkins-Duren bound: the map omits the value `0`. -/
private theorem ne_zero_of_jenkins_duren_eq (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0)
    (heq : ‖forwardCoeff g (2*m)‖ = 2/(2*(m:ℝ)+1)) : ∀ z ∈ exterior, g z ≠ 0 := by
  obtain ⟨κ, hκ0, hκ⟩ := faber_sqrt_bound m hm
  set b := forwardCoeff g (2*m) with hb
  set K : ℂ := (m:ℂ) + 1/2 with hK
  have hKb : ‖K*b‖ = 1 := by
    have e : K = (((m:ℝ) + 1/2 : ℝ) : ℂ) := by rw [hK]; push_cast; ring
    rw [norm_mul, heq, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  set z0 : ℂ := conj (K*b) * κ with hz0
  set r : ℕ → ℝ := fun j => 1 + 1/((j:ℝ)+1) with hr
  have hr1 (j : ℕ) : 1 < r j := by
    have : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
    simp only [hr]; linarith
  have hr0 (j : ℕ) : 0 < r j := lt_trans zero_lt_one (hr1 j)
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rwa [add_zero] at h
  have onext (j : ℕ) (θ : ℝ) : (r j : ℂ) * exp (θ * I) ∈ exterior := by
    change 1 < ‖(r j : ℂ) * exp (θ * I)‖
    rw [norm_circle (hr0 j)]; exact hr1 j
  -- on each circle there is a point of the right argument
  have pick (j : ℕ) : ∃ θ : ℝ, 0 ≤ (z0 * (g ((r j : ℂ) * exp (θ * I)) / (r j : ℂ)) ^ (2*m+1)).re := by
    have hγc : Continuous fun θ : ℝ => g ((r j : ℂ) * exp (θ * I)) / (r j : ℂ) :=
      (hg.analytic.continuousOn.comp_continuous (by fun_prop) (onext j)).div_const _
    have hmean : ∫ θ in (-π)..π, g ((r j : ℂ) * exp (θ * I)) / (r j : ℂ) = 0 := by
      rw [intervalIntegral.integral_div, sigma_circle_mean hg (hr1 j), zero_div]
    exact exists_aligned_power hγc hmean (n := 2*m+1) (by omega) z0
  choose θ hθ using pick
  set w : ℕ → ℂ := fun j => (r j : ℂ) * exp (θ j * I) with hw
  set c : ℕ → ℂ := fun j => g (w j) / (r j : ℂ) with hc
  have hcb (j : ℕ) : c j ∈ closedBall (0:ℂ) 2 := by
    rw [mem_closedBall_zero_iff, hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr0 j).le,
      div_le_iff₀ (hr0 j)]
    have h := norm_le_two_mul hg (onext j (θ j))
    rwa [norm_circle (hr0 j)] at h
  obtain ⟨c0, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq hcb
  have hrφ : Tendsto (fun j => r (φ j)) atTop (𝓝 1) := hrlim.comp hφ.tendsto_atTop
  -- the limit value is omitted
  have omitted : ∀ z ∈ exterior, g z ≠ c0 := by
    intro y hy hgy
    have hy1 : 1 < ‖y‖ := hy
    set δ := (‖y‖ - 1)/2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set S := {z : ℂ | 1 + δ < ‖z‖} with hS
    have hyS : y ∈ S := by change 1 + δ < ‖y‖; rw [hδ]; linarith
    have hSn : S ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hyS
    have hSe : S ⊆ exterior := fun z hz => by
      change 1 < ‖z‖
      have : 1 + δ < ‖z‖ := hz
      linarith
    have him : g '' S ∈ 𝓝 (g y) := by
      rcases (hg.analytic y hy).eventually_constant_or_nhds_le_map_nhds with h | h
      · have he : ∀ᶠ z in 𝓝[≠] y, z = y := by
          filter_upwards [h.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds hSn] with z he hz
          exact hg.univalent (hSe hz) hy he
        obtain ⟨z, hz, hne⟩ := (he.and (self_mem_nhdsWithin : {y}ᶜ ∈ 𝓝[≠] y)).exists
        exact absurd hz hne
      · exact h (image_mem_map hSn)
    have hval : Tendsto (fun j => g (w (φ j))) atTop (𝓝 c0) := by
      have h : Tendsto (fun j => c (φ j) * (r (φ j) : ℂ)) atTop (𝓝 (c0 * ((1:ℝ):ℂ))) :=
        hlim.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hrφ)
      rw [Complex.ofReal_one, mul_one] at h
      refine h.congr fun j => ?_
      have : (r (φ j) : ℂ) ≠ 0 := by exact_mod_cast (hr0 (φ j)).ne'
      simp only [hc, div_mul_cancel₀ _ this]
    rw [hgy] at him
    have h1 : ∀ᶠ j in atTop, r (φ j) < 1 + δ := hrφ.eventually (gt_mem_nhds (by linarith))
    obtain ⟨j, hj, hjr⟩ := ((hval.eventually him).and h1).exists
    obtain ⟨v, hv, hgv⟩ := hj
    have e : v = w (φ j) := hg.univalent (hSe hv) (onext _ _) hgv
    have h2 : 1 + δ < ‖w (φ j)‖ := e ▸ hv
    rw [hw, norm_circle (hr0 _)] at h2
    linarith
  have hre : 0 ≤ (z0 * c0 ^ (2*m+1)).re := by
    have h : Tendsto (fun j => (z0 * c (φ j) ^ (2*m+1)).re) atTop (𝓝 (z0 * c0 ^ (2*m+1)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp ((hlim.pow _).const_mul z0)
    exact ge_of_tendsto h (Eventually.of_forall fun j => hθ (φ j))
  have bound := hκ g hg hgap c0 omitted
  rw [← hb] at bound
  have hzero : κ * c0 ^ (2*m+1) = 0 := by
    have h1 : normSq (K*b + κ * c0^(2*m+1)) ≤ 1 := by
      rw [normSq_eq_norm_sq]
      exact (sq_le_one_iff₀ (norm_nonneg _)).mpr bound
    have h2 : (K*b * conj (κ * c0^(2*m+1))).re = (z0 * c0^(2*m+1)).re := by
      rw [← conj_re]
      congr 1
      rw [map_mul, conj_conj, hz0, mul_assoc]
    rw [normSq_add, h2, normSq_eq_norm_sq (K*b), hKb, one_pow] at h1
    have h3 : normSq (κ * c0^(2*m+1)) = 0 := le_antisymm (by linarith) (normSq_nonneg _)
    exact normSq_eq_zero.mp h3
  have hc00 : c0 = 0 := pow_eq_zero_iff (by omega : 2*m+1 ≠ 0) |>.mp ((mul_eq_zero.mp hzero).resolve_left hκ0)
  rw [hc00] at omitted
  exact omitted

/-- Near `0`, `(1 + δ)^k = 1 + k δ + δ² W`. -/
private theorem one_add_pow_expand {δ : ℂ → ℂ} (hδ : AnalyticAt ℂ δ 0) (k : ℕ) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W 0 ∧ ∀ t, (1 + δ t)^k = 1 + k * δ t + δ t^2 * W t := by
  induction k with
  | zero => exact ⟨fun _ => 0, analyticAt_const, fun t => by simp⟩
  | succ k ih =>
    obtain ⟨W, hW, h⟩ := ih
    refine ⟨fun t => (k:ℂ) + W t * (1 + δ t), analyticAt_const.add (hW.mul (analyticAt_const.add hδ)),
      fun t => ?_⟩
    rw [pow_succ, h]
    push_cast
    ring

private theorem pow_root_near_one {k : ℕ} (hk : k ≠ 0) :
    ∀ᶠ w in 𝓝 (1:ℂ), (w^k) ^ ((k:ℂ)⁻¹) = w := by
  have harg : ContinuousAt (fun w : ℂ => (k:ℝ) * arg w) 1 :=
    continuousAt_const.mul (continuousAt_arg (by simp))
  have h0 : (fun w : ℂ => (k:ℝ) * arg w) 1 = 0 := by simp
  have hlow : ∀ᶠ w in 𝓝 (1:ℂ), -π < (k:ℝ) * arg w :=
    harg.eventually (lt_mem_nhds (by rw [h0]; linarith [Real.pi_pos]))
  have hhigh : ∀ᶠ w in 𝓝 (1:ℂ), (k:ℝ) * arg w < π :=
    harg.eventually (gt_mem_nhds (by rw [h0]; exact Real.pi_pos))
  filter_upwards [hlow, hhigh, eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with w h1 h2 hw
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have e : w^k = exp ((k:ℂ) * log w) := by rw [exp_nat_mul, exp_log hw]
  have him : ((k:ℂ) * log w).im = (k:ℝ) * arg w := by simp [log_im]
  have hl : log (w^k) = (k:ℂ) * log w := by
    rw [e, log_exp (by rw [him]; exact h1) (by rw [him]; exact h2.le)]
  rw [cpow_def_of_ne_zero (pow_ne_zero _ hw), hl, mul_comm (k:ℂ), mul_assoc, mul_inv_cancel₀ hkc, mul_one,
    exp_log hw]

/-- **Equality in the Jenkins-Duren bound.** If `b_1 = ... = b_(m-1) = 0` and `|b_(2m)| = 2/(2m+1)`, then the map
is a rotation of the slit map with `q = 2m+1`. -/
theorem jenkins_duren_equality (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0)
    (heq : ‖forwardCoeff g (2*m)‖ = 2/(2*(m:ℝ)+1)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ EqOn g (rotatedSlit (2*m+1) a) exterior := by
  have h0m : (0:ℂ) ∈ disc := by simp [disc]
  have hg0 := ne_zero_of_jenkins_duren_eq hg hm hgap heq
  set A := profile g with hA
  have hAa : AnalyticOnNhd ℂ A disc := hg.regular
  have hA0 : A 0 = 1 := profile_zero g
  have hAne (u : ℂ) (hu : u ∈ disc) : A u ≠ 0 := by
    by_cases h0 : u = 0
    · rw [h0, hA0]; exact one_ne_zero
    have hz : u⁻¹ ∈ exterior := by
      change 1 < ‖u⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
      simpa [disc] using hu
    rw [hA, profile, ite_eq_right h0]
    exact mul_ne_zero h0 (hg0 _ hz)
  obtain ⟨h, s, hh, hs, hs0, hssq, hinv⟩ := sqrt_transform hg hg0
  have hsq (t : ℂ) (ht : t ∈ disc) : s t^2 = A (t^2) := by
    rw [hssq t ht, zero_mul, sub_zero]
  set n := 2*m+1 with hn
  set V : ℂ → ℂ := fun t => s t ^ n with hV
  have hVa : AnalyticOnNhd ℂ V disc := fun t ht => (hs t ht).pow n
  have rep : ∀ t ∈ disc, t ≠ 0 → t ^ n * (X ^ n : ℂ[X]).eval (h t⁻¹) = V t := by
    intro t _ h0
    rw [eval_pow, eval_X, hinv, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  -- the profile starts with `1 + u^(m+1) R(u)`
  have hU : AnalyticOnNhd ℂ (fun u => A u - 1) disc := fun u hu => (hAa u hu).sub analyticAt_const
  have hUc (k : ℕ) : taylorCoeff (fun u => A u - 1) k = taylorCoeff A k - if k = 0 then 1 else 0 := by
    have hone : taylorCoeff (fun _ : ℂ => (1:ℂ)) k = if k = 0 then 1 else 0 := by
      simpa only [pow_zero] using taylorCoeff_pow k 0
    rw [taylorCoeff_sub (hAa 0 h0m) analyticAt_const, hone]
  have low : ∀ k < m+1, taylorCoeff (fun u => A u - 1) k = 0 := by
    intro k hk
    rw [hUc]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, ite_eq_left rfl, hA, profile_taylor_zero, sub_self]
    rw [ite_eq_right h0.ne', sub_zero]
    obtain ⟨i, hi⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [hi, hA]
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · rw [h1, zero_add, profile_taylor_one hg]
    · rw [profile_taylor_succ]
      exact hgap i h1 (by omega)
  obtain ⟨R, hR, hfac, hcoef⟩ := divide_pow hU (m+1) low
  have hRm : taylorCoeff R m = forwardCoeff g (2*m) := by
    rw [hcoef, hUc, ite_eq_right (by omega), sub_zero, show m+(m+1) = 2*m+1 by ring, hA,
      profile_taylor_succ]
  have hsa := hs 0 h0m
  have h00 : (0:ℂ)^2 = 0 := by simp
  have hRsq : AnalyticAt ℂ (fun t => R (t^2)) 0 := (hR 0 h0m).comp_of_eq (analyticAt_id.pow 2) h00
  have hs1 : s 0 + 1 ≠ 0 := by rw [hs0]; norm_num
  set E : ℂ → ℂ := fun t => R (t^2) / (s t + 1) with hE
  have hEa : AnalyticAt ℂ E 0 := hRsq.div (hsa.add analyticAt_const) hs1
  set δ : ℂ → ℂ := fun t => s t - 1 with hδ
  have hδa : AnalyticAt ℂ δ 0 := hsa.sub analyticAt_const
  have hnear : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ disc ∧ s t + 1 ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ disc := isOpen_ball.mem_nhds h0m
    exact h1.and ((hsa.add analyticAt_const).continuousAt.eventually_ne hs1)
  have hD (t : ℂ) (ht : t ∈ disc) : s t^2 - 1 = t^(2*m+2) * R (t^2) := by
    have e := hfac (t^2)
    rw [hsq t ht, e, ← pow_mul, show 2*(m+1) = 2*m+2 by ring]
  have hδE : ∀ᶠ t in 𝓝 (0:ℂ), δ t = t^(2*m+2) * E t := by
    filter_upwards [hnear] with t ht
    have e := hD t ht.1
    simp only [hδ, hE]
    rw [← mul_div_assoc, eq_div_iff ht.2, ← e]
    ring
  obtain ⟨W, hW, hexp⟩ := one_add_pow_expand hδa n
  set M : ℂ := (m:ℂ) + 1/2 with hM
  set Q : ℂ → ℂ := fun t => E t^2 * (W t - M) with hQ
  have hQa : AnalyticAt ℂ Q 0 := (hEa.pow 2).mul (hW.sub analyticAt_const)
  have hVexp : V =ᶠ[𝓝 0] fun t => (1 + M * (t^(2*m+2) * R (t^2))) + t^(4*m+4) * Q t := by
    filter_upwards [hnear, hδE] with t ht he
    have e1 : s t = 1 + δ t := by simp only [hδ]; ring
    have e2 : t^(2*m+2) * R (t^2) = 2 * δ t + δ t^2 := by
      rw [← hD t ht.1, e1]; ring
    have e3 : δ t^2 = t^(4*m+4) * E t^2 := by
      rw [he, mul_pow, ← pow_mul, show (2*m+2)*2 = 4*m+4 by ring]
    have e4 : V t = 1 + (n:ℂ) * δ t + δ t^2 * W t := by
      simp only [hV]
      rw [e1, hexp]
    have e5 : (n:ℂ) = 2 * M := by rw [hn, hM]; push_cast; ring
    simp only [hQ]
    rw [e4, e2, e5]
    linear_combination (W t - M) * e3
  have coeffV (k : ℕ) (hk : k < 4*m+4) : taylorCoeff V k = (if k = 0 then 1 else 0) +
      M * (if 2*m+2 ≤ k then (if Even (k-(2*m+2)) then taylorCoeff R ((k-(2*m+2))/2) else 0) else 0) := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => t^(2*m+2) * R (t^2)) 0 := (analyticAt_id.pow _).mul hRsq
    have h2 : AnalyticAt ℂ (fun t : ℂ => 1 + M * (t^(2*m+2) * R (t^2))) 0 :=
      analyticAt_const.add (analyticAt_const.mul h1)
    have h3 : AnalyticAt ℂ (fun t : ℂ => t^(4*m+4) * Q t) 0 := (analyticAt_id.pow _).mul hQa
    have hone : taylorCoeff (fun _ : ℂ => (1:ℂ)) k = if k = 0 then 1 else 0 := by
      simpa only [pow_zero] using taylorCoeff_pow k 0
    have h4 : AnalyticAt ℂ (fun t : ℂ => M * (t^(2*m+2) * R (t^2))) 0 := analyticAt_const.mul h1
    have h5 : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    rw [taylorCoeff_congr hVexp, taylorCoeff_add h2 h3, taylorCoeff_add h5 h4, taylorCoeff_const_mul,
      taylorCoeff_shift hQa, ite_eq_right (by omega : ¬ 4*m+4 ≤ k), add_zero, hone, taylorCoeff_shift hRsq,
      taylorCoeff_comp_sq (hR 0 h0m)]
  have h0 : taylorCoeff V 0 = 1 := by
    rw [coeffV 0 (by omega), ite_eq_left rfl, ite_eq_right (by omega), mul_zero, add_zero]
  have hlow : ∀ k, 1 ≤ k → k ≤ n → taylorCoeff V k = 0 := by
    intro k hk hkn
    rw [coeffV k (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
  have htop : taylorCoeff V (2*n) = M * forwardCoeff g (2*m) := by
    rw [coeffV _ (by omega), ite_eq_right (by omega), zero_add, ite_eq_left (by omega),
      show 2*n - (2*m+2) = 2*m by omega, ite_eq_left (even_two_mul m), show 2*m/2 = m by omega, hRm]
  set a := taylorCoeff V (2*n) with ha
  have ha1 : ‖a‖ = 1 := by
    have e : M = (((m:ℝ) + 1/2 : ℝ) : ℂ) := by rw [hM]; push_cast; ring
    rw [htop, norm_mul, heq, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hVeq := faber_coefficient_eq hh (X ^ n) (n := n) (by omega) hVa rep h0 hlow ha1
  -- the profile is the principal power
  have hn0 : n ≠ 0 := by omega
  have hpow (u : ℂ) (hu : u ∈ disc) : A u ^ n = (1 + a * u^n)^2 := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
    have htd : t ∈ disc := by
      rw [disc, mem_ball_zero_iff]
      have h1 : ‖t‖^2 < 1 := by rw [← norm_pow, ht]; simpa [disc] using hu
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    have h1 : V t = 1 + a * t^(2*n) := hVeq t htd
    rw [← ht, ← hsq t htd, ← pow_mul, mul_comm 2 n, pow_mul]
    simp only [hV] at h1
    rw [h1, ← pow_mul]
  set B : ℂ → ℂ := fun u => (1 + a * u^n) ^ ((2:ℂ)/n) with hB
  have hslit (u : ℂ) (hu : u ∈ disc) : 1 + a * u^n ∈ slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_mul, ha1, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by simpa [disc] using hu) hn0
  have hBa : AnalyticOnNhd ℂ B disc := fun u hu =>
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow n))).cpow analyticAt_const (hslit u hu)
  have hBpow (u : ℂ) : B u ^ n = (1 + a * u^n)^2 := by
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0
    simp only [hB]
    rw [← cpow_nat_mul, mul_div_cancel₀ _ hnc, cpow_ofNat]
  have hB0 : B 0 = 1 := by simp [hB, zero_pow hn0]
  have hAB : EqOn A B disc := by
    refine hAa.eqOn_of_preconnected_of_eventuallyEq hBa (convex_ball (0:ℂ) 1).isPreconnected h0m ?_
    have hAt : Tendsto A (𝓝 0) (𝓝 1) := by
      have h := (hAa 0 h0m).continuousAt.tendsto
      rwa [hA0] at h
    have hBt : Tendsto B (𝓝 0) (𝓝 1) := by
      have h := (hBa 0 h0m).continuousAt.tendsto
      rwa [hB0] at h
    filter_upwards [hAt.eventually (pow_root_near_one hn0), hBt.eventually (pow_root_near_one hn0),
      isOpen_ball.mem_nhds h0m] with u h1 h2 hu
    rw [← h1, ← h2, hpow u hu, hBpow u]
  refine ⟨a, ha1, fun z hz => ?_⟩
  have hz0 := ne_zero_of_exterior hz
  have e := hAB (inv_mem_disc hz)
  rw [hA, profile, ite_eq_right (inv_ne_zero hz0), inv_inv] at e
  change g z = z * (1 + a * (z⁻¹)^n) ^ ((2:ℂ)/n)
  have e' : g z = z * B z⁻¹ := by
    rw [← e, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  rw [e']

/-- The equality statement in both directions. -/
theorem jenkins_duren_equality_iff (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0) :
    ‖forwardCoeff g (2*m)‖ = 2/(2*(m:ℝ)+1) ↔
      ∃ a : ℂ, ‖a‖ = 1 ∧ EqOn g (rotatedSlit (2*m+1) a) exterior := by
  refine ⟨jenkins_duren_equality hg hm hgap, fun ⟨a, ha, he⟩ => ?_⟩
  have hprof : profile g =ᶠ[𝓝 0] profile (rotatedSlit (2*m+1) a) := by
    filter_upwards [isOpen_ball.mem_nhds (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)] with t ht
    by_cases h0 : t = 0
    · simp [h0]
    have hz : t⁻¹ ∈ exterior := by
      change 1 < ‖t⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
      simpa using ht
    simp only [profile, ite_eq_right h0, he hz]
  rw [forwardCoeff, taylorCoeff_congr hprof, ← forwardCoeff, (rotatedSlit_coeffs hm a).2, norm_mul, ha,
    mul_one, norm_div, RCLike.norm_ofNat, Complex.norm_natCast]
  push_cast
  ring

/-- **Schiffer, Golusin**, with the equality statement: `|B_2| ≤ 2/3`, with equality exactly for the rotations of the
three-slit map. -/
theorem second_inverse_equality_iff (hg : Sigma g) :
    ‖inverseCoeff g 2‖ ≤ 2/3 ∧
      (‖inverseCoeff g 2‖ = 2/3 ↔ ∃ a : ℂ, ‖a‖ = 1 ∧ EqOn g (rotatedSlit 3 a) exterior) := by
  rw [inverseCoeff_two hg, norm_neg]
  refine ⟨second_forward_coeff_le hg, ?_⟩
  have h := jenkins_duren_equality_iff hg (m := 1) le_rfl (fun k h1 h2 => by omega)
  have e : (2:ℝ)/(2*((1:ℕ):ℝ)+1) = 2/3 := by norm_num
  rw [e] at h
  exact h

end Springer
