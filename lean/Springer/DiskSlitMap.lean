/-
The map `g` with `g + ρ^2 / g = z + 1/z`: membership in the class, the image, the first odd inverse coefficients, and
where the improved bound for maps that omit a disk is attained.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.SlitFamily
public import Springer.LowCoefficients
public import Springer.LoewnerTwins

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset
open scoped Topology
namespace Springer

def radicand (ρ : ℝ) (z : ℂ) := 1 - 4*(ρ:ℂ)^2/(z+z⁻¹)^2

/-- The root of `g + ρ^2 / g = z + 1/z` that behaves like `z` at infinity. -/
def diskSlitMap (ρ : ℝ) (z : ℂ) := (z+z⁻¹) * (1 + radicand ρ z ^ ((1:ℂ)/2)) / 2

private theorem add_inv_ne_real {z : ℂ} (hz : 1<‖z‖) {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) : z+z⁻¹ ≠ (s:ℂ) := by
  intro h
  have := norm_eq_one_of_add_inv (norm_pos_iff.mp (lt_trans zero_lt_one hz)) hs h
  linarith

private theorem add_inv_ne_zero {z : ℂ} (hz : 1<‖z‖) : z+z⁻¹ ≠ 0 := by
  simpa using add_inv_ne_real hz (s := 0) ⟨by norm_num, by norm_num⟩

private theorem radicand_slit {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) {z : ℂ} (hz : 1<‖z‖) :
    radicand ρ z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  set x := radicand ρ z with hx
  have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hJ := add_inv_ne_zero hz
  have hone : 0 < 1 - x.re := by linarith
  have hsq : (z+z⁻¹)^2 = ((4*ρ^2/(1-x.re) : ℝ) : ℂ) := by
    have hc : (1:ℂ) - (x.re:ℂ) ≠ 0 := by exact_mod_cast hone.ne'
    have e : (1 - x) * (z+z⁻¹)^2 = 4*(ρ:ℂ)^2 := by
      rw [hx]; unfold radicand
      rw [sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero 2 hJ)]
    rw [hxr] at e
    push_cast
    rw [eq_div_iff hc, mul_comm]
    exact e
  have hpos : 0 ≤ 4*ρ^2/(1-x.re) := by positivity
  set r := Real.sqrt (4*ρ^2/(1-x.re)) with hr
  have hr2 : r^2 = 4*ρ^2/(1-x.re) := Real.sq_sqrt hpos
  have hle : r ≤ 2 := by
    have h4 : 4*ρ^2/(1-x.re) ≤ 4 := by
      rw [div_le_iff₀ hone]; nlinarith
    rw [hr, Real.sqrt_le_left (by norm_num)]; linarith
  have h2 : (z+z⁻¹)^2 = (r:ℂ)^2 := by rw [hsq, ← hr2]; push_cast; ring
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact add_inv_ne_real hz ⟨by linarith, hle⟩ h3
  · exact add_inv_ne_real hz (s := -r) ⟨by linarith, by linarith⟩ (by rw [h3]; push_cast; ring)

private theorem root_sq {x : ℂ} : (x ^ ((1:ℂ)/2))^2 = x := by
  have h := Complex.cpow_nat_inv_pow x (n := 2) two_ne_zero
  simpa [one_div] using h

private theorem diskSlit_equation {ρ : ℝ} {z : ℂ} (hz : z+z⁻¹≠0) :
    diskSlitMap ρ z^2 - (z+z⁻¹)*diskSlitMap ρ z + (ρ:ℂ)^2 = 0 := by
  have hs : (radicand ρ z ^ ((1:ℂ)/2))^2 = radicand ρ z := root_sq
  have e : (z+z⁻¹)^2 * radicand ρ z = (z+z⁻¹)^2 - 4*(ρ:ℂ)^2 := by
    unfold radicand
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
  unfold diskSlitMap
  linear_combination (z+z⁻¹)^2/4 * hs + e/4

private theorem diskSlit_ne_zero {ρ : ℝ} (h0 : 0<ρ) {z : ℂ} (hz : z+z⁻¹≠0) : diskSlitMap ρ z ≠ 0 := by
  intro h
  have e := diskSlit_equation (ρ := ρ) hz
  rw [h] at e
  have : (ρ:ℂ)^2 = 0 := by linear_combination e
  exact h0.ne' (by exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp this)

private theorem diskSlit_sum {ρ : ℝ} (h0 : 0<ρ) {z : ℂ} (hz : z+z⁻¹≠0) :
    diskSlitMap ρ z + (ρ:ℂ)^2/diskSlitMap ρ z = z+z⁻¹ := by
  have hg := diskSlit_ne_zero h0 hz
  have e := diskSlit_equation (ρ := ρ) hz
  generalize z+z⁻¹ = J at e ⊢
  field_simp
  linear_combination e

private theorem diskSlit_norm {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) {z : ℂ} (hz : 1<‖z‖) : ρ < ‖diskSlitMap ρ z‖ := by
  have hJ := add_inv_ne_zero hz
  set s := radicand ρ z ^ ((1:ℂ)/2) with hs
  have hx := radicand_slit h0 h1 hz
  have hx0 : radicand ρ z ≠ 0 := slitPlane_ne_zero hx
  have hsre : 0 < s.re := by
    rw [hs, Complex.cpow_def_of_ne_zero hx0, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    have harg := (radicand ρ z).arg_mem_Ioc
    have hne := Complex.slitPlane_arg_ne_pi hx
    have hlt : (radicand ρ z).arg < Real.pi := lt_of_le_of_ne harg.2 hne
    have him : (Complex.log (radicand ρ z) * (1/2)).im = (radicand ρ z).arg/2 := by
      rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; ring, mul_comm, Complex.im_ofReal_mul, Complex.log_im]
      ring
    rw [him]
    constructor <;> linarith [harg.1]
  have hlt : ‖1-s‖ < ‖1+s‖ := by
    have h : ‖1-s‖^2 < ‖1+s‖^2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  set g := diskSlitMap ρ z with hg
  have hg0 : g≠0 := diskSlit_ne_zero h0 hJ
  have hother : (ρ:ℂ)^2/g = (z+z⁻¹)*(1-s)/2 := by
    have e := diskSlit_sum (ρ := ρ) h0 hJ
    rw [← hg] at e
    have e2 : g = (z+z⁻¹)*(1+s)/2 := rfl
    linear_combination e - e2
  have hn : ρ^2/‖g‖ < ‖g‖ := by
    have a : ‖(ρ:ℂ)^2/g‖ = ρ^2/‖g‖ := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have e2 : g = (z+z⁻¹)*(1+s)/2 := rfl
    have b : ‖(ρ:ℂ)^2/g‖ < ‖g‖ := by
      rw [hother]
      conv_rhs => rw [e2]
      rw [norm_div, norm_div, norm_mul, norm_mul]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hJ)) (by simp)
    rwa [a] at b
  have hgp : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  rw [div_lt_iff₀ hgp] at hn
  nlinarith

private def diskProfile (ρ : ℝ) (u : ℂ) := (1+u) * (1 + (1 - 4*(ρ:ℂ)^2*u/(1+u)^2) ^ ((1:ℂ)/2)) / 2

private theorem diskSlit_profile (ρ : ℝ) : profile (diskSlitMap ρ) = fun t => diskProfile ρ (t^2) := by
  funext t
  by_cases h : t=0
  · simp [h, diskProfile]
  simp only [profile, if_neg h, diskSlitMap, radicand, diskProfile, inv_inv]
  have e : t⁻¹ + t = (1+t^2)/t := by field_simp
  rw [e]
  have e2 : 4*(ρ:ℂ)^2/((1+t^2)/t)^2 = 4*(ρ:ℂ)^2*t^2/(1+t^2)^2 := by
    rw [div_pow, div_div_eq_mul_div]
  rw [e2]
  field_simp

private theorem diskProfile_analytic {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) {t : ℂ} (ht : ‖t‖<1) :
    AnalyticAt ℂ (fun s => diskProfile ρ (s^2)) t := by
  have ht2 : ‖t^2‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have hne : 1+t^2 ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one ht2)
  have hslit : 1 - 4*(ρ:ℂ)^2*t^2/(1+t^2)^2 ∈ slitPlane := by
    by_cases h : t=0
    · simp [h]
    have hz : 1<‖t⁻¹‖ := by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h)).mpr ht
    have hr := radicand_slit h0 h1 hz
    have e : radicand ρ t⁻¹ = 1 - 4*(ρ:ℂ)^2*t^2/(1+t^2)^2 := by
      unfold radicand
      rw [inv_inv, show t⁻¹ + t = (1+t^2)/t by field_simp, div_pow, div_div_eq_mul_div]
    rwa [e] at hr
  have ha : AnalyticAt ℂ (fun s : ℂ => 1+s^2) t := analyticAt_const.add (analyticAt_id.pow 2)
  have hb : AnalyticAt ℂ (fun s : ℂ => 1 - 4*(ρ:ℂ)^2*s^2/(1+s^2)^2) t :=
    analyticAt_const.sub ((analyticAt_const.mul (analyticAt_id.pow 2)).div (ha.pow 2) (pow_ne_zero 2 hne))
  exact (ha.mul (analyticAt_const.add (hb.cpow analyticAt_const hslit))).div analyticAt_const two_ne_zero

/-- For `0 < ρ < 1` the map belongs to the class. -/
theorem diskSlitMap_sigma {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) : Sigma (diskSlitMap ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz1 : 1<‖z‖ := hz
    have hz0 : z≠0 := norm_pos_iff.mp (lt_trans zero_lt_one hz1)
    have hJ : AnalyticAt ℂ (fun z : ℂ => z+z⁻¹) z := analyticAt_id.add (analyticAt_inv hz0)
    have hr : AnalyticAt ℂ (radicand ρ) z :=
      analyticAt_const.sub (analyticAt_const.div (hJ.pow 2) (pow_ne_zero 2 (add_inv_ne_zero hz1)))
    exact (hJ.mul (analyticAt_const.add (hr.cpow analyticAt_const (radicand_slit h0 h1 hz1)))).div
      analyticAt_const two_ne_zero
  · intro a ha b hb h
    have ea := diskSlit_sum (ρ := ρ) h0 (add_inv_ne_zero ha)
    have eb := diskSlit_sum (ρ := ρ) h0 (add_inv_ne_zero hb)
    exact joukowski_injective ha hb (by rw [← ea, ← eb, h])
  · intro t ht
    rw [diskSlit_profile]
    exact diskProfile_analytic h0 h1 (by simpa [disc] using ht)
  · rw [diskSlit_profile]
    have hF : DifferentiableAt ℂ (diskProfile ρ) 0 := by
      have ha : AnalyticAt ℂ (fun u : ℂ => 1+u) 0 := analyticAt_const.add analyticAt_id
      have hb : AnalyticAt ℂ (fun u : ℂ => 1 - 4*(ρ:ℂ)^2*u/(1+u)^2) 0 :=
        analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div (ha.pow 2) (by simp))
      have h : AnalyticAt ℂ (diskProfile ρ) 0 :=
        (ha.mul (analyticAt_const.add (hb.cpow analyticAt_const (by simp)))).div analyticAt_const two_ne_zero
      exact h.differentiableAt
    have hsq : HasDerivAt (fun t : ℂ => t^2) 0 0 := by simpa using hasDerivAt_pow 2 (0:ℂ)
    have hF' : HasDerivAt (diskProfile ρ) (deriv (diskProfile ρ) 0) ((fun t : ℂ => t^2) 0) := by
      simpa using hF.hasDerivAt
    simpa [Function.comp_def] using (HasDerivAt.comp (h := fun t : ℂ => t^2) (0:ℂ) hF' hsq).deriv

/-- The image of the exterior is the exterior of the disk of radius `ρ` without the points where `w + ρ^2 / w` lies
in `[-2, 2]`, which are two radial slits. -/
theorem diskSlitMap_image {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) :
    diskSlitMap ρ '' exterior = {w : ℂ | ρ<‖w‖ ∧ ¬∃ s ∈ Icc (-2:ℝ) 2, w + (ρ:ℂ)^2/w = (s:ℂ)} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : 1<‖z‖ := hz
    refine ⟨diskSlit_norm h0 h1 hz1, fun ⟨s, hs, h⟩ => ?_⟩
    rw [diskSlit_sum h0 (add_inv_ne_zero hz1)] at h
    exact add_inv_ne_real hz1 hs h
  · rintro ⟨hw, hns⟩
    have hw0 : w≠0 := norm_pos_iff.mp (lt_trans h0 hw)
    set u := w + (ρ:ℂ)^2/w with hu
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4) (n:=2) two_pos
    set v := (u+r)/2 with hv
    have hquad : v^2 - u*v + 1 = 0 := by rw [hv]; linear_combination hr/4
    have hv0 : v≠0 := by intro h; rw [h] at hquad; simp at hquad
    have hsum : v + v⁻¹ = u := by field_simp; linear_combination hquad
    have hvn : ‖v‖≠1 := by
      intro h
      apply hns
      have hconj : v⁻¹ = (starRingEnd ℂ) v := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
      have hre : |v.re| ≤ 1 := h ▸ Complex.abs_re_le_norm v
      obtain ⟨a, b⟩ := abs_le.mp hre
      refine ⟨2*v.re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← hsum, hconj, Complex.add_conj]
    obtain ⟨z, hz1, hzu⟩ : ∃ z : ℂ, 1<‖z‖ ∧ z+z⁻¹ = u := by
      rcases lt_or_gt_of_ne hvn with h | h
      · refine ⟨v⁻¹, ?_, by rw [inv_inv, add_comm]; exact hsum⟩
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr h
      · exact ⟨v, h, hsum⟩
    have hJ := add_inv_ne_zero hz1
    have hg := diskSlit_sum (ρ := ρ) h0 hJ
    have hg0 := diskSlit_ne_zero h0 hJ
    rw [hzu] at hg
    have hprod : (diskSlitMap ρ z - w) * (diskSlitMap ρ z * w - (ρ:ℂ)^2) = 0 := by
      have e : diskSlitMap ρ z + (ρ:ℂ)^2/diskSlitMap ρ z = w + (ρ:ℂ)^2/w := by rw [hg, hu]
      field_simp at e
      linear_combination e
    rcases mul_eq_zero.mp hprod with h | h
    · exact ⟨z, hz1, sub_eq_zero.mp h⟩
    · have hn := congrArg norm (sub_eq_zero.mp h)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le] at hn
      have h2 := diskSlit_norm h0 h1 hz1
      nlinarith [mul_lt_mul'' h2 hw h0.le h0.le]

/-- The coefficients of the map: `b_1 = 1 - ρ^2`, `b_2 = 0`, `b_3 = ρ^2 (1 - ρ^2)`, `b_4 = 0`,
`b_5 = -ρ^2 (1 - ρ^2) (1 - 2 ρ^2)`. -/
theorem diskSlitMap_forward {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) :
    forwardCoeff (diskSlitMap ρ) 1 = 1-(ρ:ℂ)^2 ∧ forwardCoeff (diskSlitMap ρ) 2 = 0 ∧
    forwardCoeff (diskSlitMap ρ) 3 = (ρ:ℂ)^2*(1-(ρ:ℂ)^2) ∧ forwardCoeff (diskSlitMap ρ) 4 = 0 ∧
    forwardCoeff (diskSlitMap ρ) 5 = -((ρ:ℂ)^2*(1-(ρ:ℂ)^2)*(1-2*(ρ:ℂ)^2)) := by
  have hg := diskSlitMap_sigma h0 h1
  set P := profile (diskSlitMap ρ) with hP
  have hPa : AnalyticAt ℂ P 0 := hg.regular _ (by simp [disc])
  have c0 : taylorCoeff P 0 = 1 := by simp [taylorCoeff, hP]
  have c1 : taylorCoeff P 1 = 0 := by simp [taylorCoeff, hP, hg.centered]
  have E : (fun t => P t * P t) =ᶠ[𝓝 (0:ℂ)] fun t => (P t + t^2 * P t) - (ρ:ℂ)^2 * t^2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    have ht1 : ‖t‖<1 := by simpa using ht
    by_cases h : t=0
    · simp [h, hP]
    have hz : 1<‖t⁻¹‖ := by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h)).mpr ht1
    have e := diskSlit_equation (ρ := ρ) (add_inv_ne_zero hz)
    rw [inv_inv] at e
    have hPt : P t = t * diskSlitMap ρ t⁻¹ := by simp [hP, profile, h]
    have hJ : t * (t⁻¹ + t) = 1 + t^2 := by field_simp
    rw [hPt]
    linear_combination t^2 * e + t * diskSlitMap ρ t⁻¹ * hJ
  have rec_ : ∀ k, ∑ i ∈ range (k+1), taylorCoeff P i * taylorCoeff P (k-i)
      = taylorCoeff P k + (if 2 ≤ k then taylorCoeff P (k-2) else 0) - (ρ:ℂ)^2 * (if k=2 then 1 else 0) := by
    intro k
    have h2 : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := analyticAt_id.pow 2
    have h3 : AnalyticAt ℂ (fun t : ℂ => t^2 * P t) 0 := h2.mul hPa
    have h4 : AnalyticAt ℂ (fun t : ℂ => P t + t^2 * P t) 0 := hPa.add h3
    have h5 : AnalyticAt ℂ (fun t : ℂ => (ρ:ℂ)^2 * t^2) 0 := analyticAt_const.mul h2
    rw [← taylorCoeff_mul hPa hPa, taylorCoeff_congr E,
      taylorCoeff_sub (f := fun t => P t + t^2 * P t) (g := fun t => (ρ:ℂ)^2 * t^2) h4 h5,
      taylorCoeff_add (f := P) (g := fun t => t^2 * P t) hPa h3, taylorCoeff_shift hPa 2 k,
      taylorCoeff_const_mul, taylorCoeff_pow]
  have c2 : taylorCoeff P 2 = 1-(ρ:ℂ)^2 := by
    have h := rec_ 2
    simp [sum_range_succ, c0, c1] at h
    linear_combination h
  have c3 : taylorCoeff P 3 = 0 := by
    have h := rec_ 3
    simp [sum_range_succ, c0, c1] at h
    linear_combination h
  have c4 : taylorCoeff P 4 = (ρ:ℂ)^2*(1-(ρ:ℂ)^2) := by
    have h := rec_ 4
    simp [sum_range_succ, c0, c1, c2, c3] at h
    linear_combination h
  have c5 : taylorCoeff P 5 = 0 := by
    have h := rec_ 5
    simp [sum_range_succ, c0, c1, c2, c3, c4] at h
    linear_combination h
  have c6 : taylorCoeff P 6 = -((ρ:ℂ)^2*(1-(ρ:ℂ)^2)*(1-2*(ρ:ℂ)^2)) := by
    have h := rec_ 6
    simp [sum_range_succ, c0, c1, c2, c3, c4, c5] at h
    linear_combination h
  exact ⟨c2, c3, c4, c5, c6⟩

/-- For an odd start of the expansion, `b_2 = b_4 = 0`: `B_5 = -(b_5 + 4 b_1 b_3 + 2 b_1^3)`. -/
theorem inverseCoeff_five_of_even_zero {g : ℂ → ℂ} (hg : Sigma g) (h2 : forwardCoeff g 2 = 0)
    (h4 : forwardCoeff g 4 = 0) :
    inverseCoeff g 5 = -(forwardCoeff g 5 + 4 * forwardCoeff g 1 * forwardCoeff g 3 + 2 * forwardCoeff g 1^3) := by
  set P := profile g with hP
  have hPa : AnalyticAt ℂ P 0 := hg.regular _ (by simp [disc])
  have c0 : taylorCoeff P 0 = 1 := by simp [taylorCoeff, hP]
  have c1 : taylorCoeff P 1 = 0 := by simp [taylorCoeff, hP, hg.centered]
  have c3 : taylorCoeff P 3 = 0 := h2
  have c5 : taylorCoeff P 5 = 0 := h4
  set c2 := taylorCoeff P 2 with h_c2
  set c4 := taylorCoeff P 4 with h_c4
  set c6 := taylorCoeff P 6 with h_c6
  have hP2 : AnalyticAt ℂ (fun t => P t^2) 0 := hPa.pow 2
  have sq_ : ∀ j, taylorCoeff (fun t => P t^2) j = ∑ i ∈ range (j+1), taylorCoeff P i * taylorCoeff P (j-i) := by
    intro j
    have e : (fun t => P t^2) = fun t => P t * P t := by funext t; rw [sq]
    rw [e, taylorCoeff_mul hPa hPa]
  have s0 : taylorCoeff (fun t => P t^2) 0 = 1 := by rw [sq_]; simp [c0]
  have s1 : taylorCoeff (fun t => P t^2) 1 = 0 := by rw [sq_]; simp [sum_range_succ, c0, c1]
  have s2 : taylorCoeff (fun t => P t^2) 2 = 2*c2 := by
    rw [sq_]; simp [sum_range_succ, c0, c1, ← h_c2]; ring
  have s3 : taylorCoeff (fun t => P t^2) 3 = 0 := by
    rw [sq_]; simp [sum_range_succ, c0, c1, c3]
  have s4 : taylorCoeff (fun t => P t^2) 4 = 2*c4 + c2^2 := by
    rw [sq_]; simp [sum_range_succ, c0, c1, c3, ← h_c2, ← h_c4]; ring
  have s5 : taylorCoeff (fun t => P t^2) 5 = 0 := by
    rw [sq_]; simp [sum_range_succ, c0, c1, c3, c5]
  have s6 : taylorCoeff (fun t => P t^2) 6 = 2*c6 + 2*c2*c4 := by
    rw [sq_]; simp [sum_range_succ, c0, c1, c3, c5, ← h_c2, ← h_c4, ← h_c6]; ring
  have fo : ∀ j, taylorCoeff (fun t => P t^4) j =
      ∑ i ∈ range (j+1), taylorCoeff (fun t => P t^2) i * taylorCoeff (fun t => P t^2) (j-i) := by
    intro j
    have e : (fun t => P t^4) = fun t => P t^2 * P t^2 := by funext t; rw [← pow_add]
    rw [e, taylorCoeff_mul hP2 hP2]
  have q0 : taylorCoeff (fun t => P t^4) 0 = 1 := by rw [fo]; simp [s0]
  have q1 : taylorCoeff (fun t => P t^4) 1 = 0 := by rw [fo]; simp [sum_range_succ, s0, s1]
  have q2 : taylorCoeff (fun t => P t^4) 2 = 4*c2 := by
    rw [fo]; simp [sum_range_succ, s0, s1, s2]; ring
  have q3 : taylorCoeff (fun t => P t^4) 3 = 0 := by rw [fo]; simp [sum_range_succ, s0, s1, s2, s3]
  have q4 : taylorCoeff (fun t => P t^4) 4 = 4*c4 + 6*c2^2 := by
    rw [fo]; simp [sum_range_succ, s0, s1, s2, s3, s4]; ring
  have q5 : taylorCoeff (fun t => P t^4) 5 = 0 := by
    rw [fo]; simp [sum_range_succ, s0, s1, s2, s3, s4, s5]
  have q6 : taylorCoeff (fun t => P t^4) 6 = 4*c6 + 12*c2*c4 + 4*c2^3 := by
    rw [fo]; simp [sum_range_succ, s0, s1, s2, s3, s4, s5, s6]; ring
  have hP4 : AnalyticAt ℂ (fun t => P t^4) 0 := hPa.pow 4
  have hc : taylorCoeff (fun t => P t^5) 6 = 5*c6 + 20*c2*c4 + 10*c2^3 := by
    have e : (fun t => P t^5) = fun t => P t^4 * P t := by funext t; rw [pow_succ]
    rw [e, taylorCoeff_mul hP4 hPa]
    simp [sum_range_succ, q0, q1, q2, q3, q4, q5, q6, c0, c1, c3, c5, ← h_c2, ← h_c4, ← h_c6]
    ring
  have H := inverse_residue hg (by decide : 5 ≠ 0)
  rw [← hP, hc] at H
  have f1 : forwardCoeff g 1 = c2 := rfl
  have f3 : forwardCoeff g 3 = c4 := rfl
  have f5 : forwardCoeff g 5 = c6 := rfl
  rw [f1, f3, f5]
  push_cast at H
  linear_combination H/5

/-- `|B_1| = 1 - ρ^2`, `|B_3| = 1 - ρ^2` and `|B_5| = (1 - ρ^2) (2 - ρ^2)`. -/
theorem diskSlitMap_inverse {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) :
    ‖inverseCoeff (diskSlitMap ρ) 1‖ = 1-ρ^2 ∧ ‖inverseCoeff (diskSlitMap ρ) 3‖ = 1-ρ^2 ∧
    ‖inverseCoeff (diskSlitMap ρ) 5‖ = (1-ρ^2)*(2-ρ^2) ∧
    inverseCoeff (diskSlitMap ρ) 3 = -((1-ρ^2 : ℝ):ℂ) ∧
    inverseCoeff (diskSlitMap ρ) 5 = -(((1-ρ^2)*(2-ρ^2) : ℝ):ℂ) := by
  have hg := diskSlitMap_sigma h0 h1
  obtain ⟨f1, f2, f3, f4, f5⟩ := diskSlitMap_forward h0 h1
  have hd : 0 ≤ 1-ρ^2 := by nlinarith
  have hd2 : 0 ≤ (1-ρ^2)*(2-ρ^2) := mul_nonneg hd (by nlinarith)
  have b1 : inverseCoeff (diskSlitMap ρ) 1 = -((1-ρ^2 : ℝ):ℂ) := by
    rw [inverse_first_eq_neg_forward hg, f1]; push_cast; ring
  have b3 : inverseCoeff (diskSlitMap ρ) 3 = -((1-ρ^2 : ℝ):ℂ) := by
    rw [inverseCoeff_three hg, f1, f3]; push_cast; ring
  have b5 : inverseCoeff (diskSlitMap ρ) 5 = -(((1-ρ^2)*(2-ρ^2) : ℝ):ℂ) := by
    rw [inverseCoeff_five_of_even_zero hg f2 f4, f1, f3, f5]; push_cast; ring
  have n : ∀ x : ℝ, 0≤x → ‖-(x:ℂ)‖ = x := fun x hx => by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx]
  exact ⟨by rw [b1]; exact n _ hd, by rw [b3]; exact n _ hd, by rw [b5]; exact n _ hd2, b3, b5⟩

/-- The map omits the closed disk of radius `ρ` about zero, and the improved bound for such maps
(`omitted_disk_improvement`, here with its right side at center zero) is attained at `m = 1` and not at `m = 2`. -/
theorem diskSlitMap_sharpness {ρ : ℝ} (h0 : 0<ρ) (h1 : ρ<1) :
    (∀ z∈exterior, ρ<‖diskSlitMap ρ z-0‖) ∧
    ‖inverseCoeff (diskSlitMap ρ) (2*1+1)+(diskWeight 1:ℂ)*(forwardCoeff (diskSlitMap ρ) 1)^(1+1)‖ =
      (1-(1/2:ℝ)^1)*(catalan 1:ℝ) - ((catalan 1:ℝ)*ρ^(2*(1+1)) - diskWeight 1*ρ^(2*1+2)) ∧
    ‖inverseCoeff (diskSlitMap ρ) (2*2+1)+(diskWeight 2:ℂ)*(forwardCoeff (diskSlitMap ρ) 1)^(2+1)‖ <
      (1-(1/2:ℝ)^2)*(catalan 2:ℝ) - ((catalan 2:ℝ)*ρ^(2*(2+1)) - diskWeight 2*ρ^(2*2+2)) := by
  obtain ⟨-, -, -, b3, b5⟩ := diskSlitMap_inverse h0 h1
  have f1 := (diskSlitMap_forward h0 h1).1
  have w1 : diskWeight 1 = 1/2 := by unfold diskWeight; rw [catalan_one]; norm_num
  have w2 : diskWeight 2 = 1/2 := by unfold diskWeight; rw [catalan_two]; norm_num
  have hd : 0 < 1-ρ^2 := by nlinarith
  have hr2 : 0 < ρ^2 := pow_pos h0 2
  have hr4 : ρ^4 < 1 := pow_lt_one₀ h0.le h1 (by omega)
  refine ⟨fun z hz => by rw [sub_zero]; exact diskSlit_norm h0 h1 hz, ?_, ?_⟩
  · have e : inverseCoeff (diskSlitMap ρ) (2*1+1)+(diskWeight 1:ℂ)*(forwardCoeff (diskSlitMap ρ) 1)^(1+1)
        = -(((1-ρ^4)/2 : ℝ):ℂ) := by
      rw [show 2*1+1 = 3 by omega, b3, f1, w1]; push_cast; ring
    rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith), w1, catalan_one]
    push_cast; ring
  · have e : inverseCoeff (diskSlitMap ρ) (2*2+1)+(diskWeight 2:ℂ)*(forwardCoeff (diskSlitMap ρ) 1)^(2+1)
        = -(((1-ρ^2)*(3-ρ^4)/2 : ℝ):ℂ) := by
      rw [show 2*2+1 = 5 by omega, b5, f1, w2]; push_cast; ring
    have hpos : 0 ≤ (1-ρ^2)*(3-ρ^4)/2 := div_nonneg (mul_nonneg hd.le (by linarith)) (by norm_num)
    rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos, w2, catalan_two]
    have key : (1-(1/2:ℝ)^2)*(2:ℕ) - (((2:ℕ):ℝ)*ρ^(2*(2+1)) - (1/2)*ρ^(2*2+2)) - (1-ρ^2)*(3-ρ^4)/2
        = (1-ρ^2)*(3*ρ^2 + 4*ρ^4)/2 := by
      push_cast; ring
    have : 0 < (1-ρ^2)*(3*ρ^2 + 4*ρ^4)/2 :=
      div_pos (mul_pos hd (by positivity)) (by norm_num)
    linarith

end Springer
