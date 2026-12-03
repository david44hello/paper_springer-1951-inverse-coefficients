/-
The family of maps onto complements of circular arcs: membership in the class, the image, the fourth inverse
coefficient and its largest value in the family.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.LowCoefficients
public import Springer.PolynomialCoeff

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric
open scoped Topology
namespace Springer

/-- The map `z - (1 - κ^2) / (z - κ)`. -/
def arcFamily (κ : ℝ) (z : ℂ) := z - (1-(κ:ℂ)^2)/(z-κ)

private theorem arc_sub_ne {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {z : ℂ} (hz : 1≤‖z‖) : z-(κ:ℂ)≠0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [h, Complex.norm_real, Real.norm_of_nonneg h0.le] at hz
  linarith

private theorem arc_gap (κ : ℝ) (z : ℂ) :
    ‖z-(κ:ℂ)‖^2 - ‖(κ:ℂ)*z-1‖^2 = (1-κ^2)*(‖z‖^2-1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- If two different points have the same image, the second is `(κ z - 1) / (z - κ)`. -/
private theorem arc_partner {κ : ℝ} {a b : ℂ} (ha : a-(κ:ℂ)≠0) (hb : b-(κ:ℂ)≠0)
    (h : arcFamily κ a = arcFamily κ b) (hab : a≠b) : b = ((κ:ℂ)*a-1)/(a-κ) := by
  unfold arcFamily at h
  have hprod : (a-b)*((a-κ)*(b-κ)+(1-(κ:ℂ)^2)) = 0 := by
    field_simp at h
    linear_combination h
  have h2 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
  rw [eq_div_iff ha]
  linear_combination h2

private theorem arc_partner_norm {κ : ℝ} {a : ℂ} (ha : a-(κ:ℂ)≠0) :
    ‖((κ:ℂ)*a-1)/(a-κ)‖^2 = 1 - (1-κ^2)*(‖a‖^2-1)/‖a-(κ:ℂ)‖^2 := by
  have hn : ‖a-(κ:ℂ)‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [norm_div, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn]
  linear_combination -arc_gap κ a

private theorem arc_one_sub_ne {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {t : ℂ} (ht : ‖t‖<1) : 1-(κ:ℂ)*t≠0 := by
  intro h
  rw [sub_eq_zero] at h
  have hn := congrArg norm h
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at hn
  nlinarith [mul_le_mul_of_nonneg_left ht.le h0.le]

private theorem arc_profile_eq {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {t : ℂ} (ht : ‖t‖<1) :
    profile (arcFamily κ) t = 1 - (1-(κ:ℂ)^2)*t^2/(1-κ*t) := by
  by_cases h : t=0
  · simp [h]
  have hd := arc_one_sub_ne h0 h1 ht
  simp only [profile, if_neg h, arcFamily]
  have e : t⁻¹-(κ:ℂ) = (1-κ*t)/t := by field_simp
  rw [e]
  field_simp

private theorem arc_profile_germ {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) :
    profile (arcFamily κ) =ᶠ[𝓝 (0:ℂ)] fun t => 1 - (1-(κ:ℂ)^2)*t^2/(1-κ*t) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
  exact arc_profile_eq h0 h1 (by simpa using ht)

/-- Every map of the family belongs to the class. -/
theorem arcFamily_sigma {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) : Sigma (arcFamily κ) where
  analytic z hz := by
    have hz1 : 1<‖z‖ := hz
    unfold arcFamily
    exact analyticAt_id.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (arc_sub_ne h0 h1 hz1.le))
  univalent a ha b hb h := by
    have ha1 : 1<‖a‖ := ha
    have hb1 : 1<‖b‖ := hb
    by_contra hab
    have hna := arc_sub_ne h0 h1 ha1.le
    have e := arc_partner hna (arc_sub_ne h0 h1 hb1.le) h hab
    have hsq := arc_partner_norm (κ:=κ) hna
    rw [← e] at hsq
    have hpos : 0 < (1-κ^2)*(‖a‖^2-1)/‖a-(κ:ℂ)‖^2 := by
      have h3 : 0 < 1-κ^2 := by nlinarith
      have h4 : 0 < ‖a‖^2-1 := by nlinarith
      exact div_pos (mul_pos h3 h4) (pow_pos (norm_pos_iff.mpr hna) 2)
    nlinarith [norm_nonneg b]
  regular t ht := by
    have ht1 : ‖t‖<1 := by simpa [disc] using ht
    have h : AnalyticAt ℂ (fun s : ℂ => 1 - (1-(κ:ℂ)^2)*s^2/(1-κ*s)) t :=
      analyticAt_const.sub ((analyticAt_const.mul (analyticAt_id.pow 2)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (arc_one_sub_ne h0 h1 ht1))
    apply h.congr
    have hb : Metric.ball (0:ℂ) 1 ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (by simpa using ht1)
    filter_upwards [hb] with s hs
    exact (arc_profile_eq h0 h1 (by simpa using hs)).symm
  centered := by
    rw [(arc_profile_germ h0 h1).deriv_eq]
    have hnum : HasDerivAt (fun s : ℂ => (1-(κ:ℂ)^2)*s^2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0:ℂ)).const_mul (1-(κ:ℂ)^2)
    have hden : HasDerivAt (fun s : ℂ => 1-(κ:ℂ)*s) (-(κ:ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (κ:ℂ)).const_sub 1
    have hq := (hnum.div hden (by simp)).const_sub 1
    simpa using hq.deriv

/-- The image of the exterior is the complement of the image of the unit circle. -/
theorem arcFamily_image {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) :
    arcFamily κ '' exterior = (arcFamily κ '' sphere (0:ℂ) 1)ᶜ := by
  have h3 : 0 < 1-κ^2 := by nlinarith
  have hne3 : (1:ℂ)-(κ:ℂ)^2 ≠ 0 := by exact_mod_cast h3.ne'
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨τ, hτ, h⟩
    have hz1 : 1<‖z‖ := hz
    have hτ1 : ‖τ‖=1 := by simpa using hτ
    have hne : τ≠z := fun e => by rw [e] at hτ1; linarith
    have hnτ := arc_sub_ne h0 h1 hτ1.ge
    have e := arc_partner hnτ (arc_sub_ne h0 h1 hz1.le) h hne
    have hsq := arc_partner_norm (κ:=κ) hnτ
    rw [← e, hτ1] at hsq
    have hone : ‖z‖^2 = 1 := by rw [hsq]; ring
    nlinarith [norm_nonneg z]
  · intro hw
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((w-(κ:ℂ))^2+4*(1-(κ:ℂ)^2)) (n:=2) two_pos
    set x := (w-(κ:ℂ)+s)/2 with hx
    have hquad : x^2+((κ:ℂ)-w)*x-(1-(κ:ℂ)^2) = 0 := by
      rw [hx]; linear_combination hs/4
    have hx0 : x≠0 := by
      intro h
      rw [h] at hquad
      apply hne3
      linear_combination -hquad
    set z := x+(κ:ℂ) with hz
    have hzx : z-(κ:ℂ)=x := by rw [hz]; ring
    have hzne : z-(κ:ℂ)≠0 := by rwa [hzx]
    have hval : arcFamily κ z = w := by
      unfold arcFamily
      rw [hzx, hz]
      field_simp
      linear_combination hquad
    have hzS : ‖z‖≠1 := fun h => hw ⟨z, by simpa using h, hval⟩
    rcases lt_or_gt_of_ne hzS with hlt | hgt
    · set y := ((κ:ℂ)*z-1)/(z-κ) with hy
      have hysq := arc_partner_norm (κ:=κ) hzne
      rw [← hy] at hysq
      have hyone : 1 < ‖y‖ := by
        have h4 : ‖z‖^2-1 < 0 := by nlinarith [norm_nonneg z]
        have : (1-κ^2)*(‖z‖^2-1)/‖z-(κ:ℂ)‖^2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3 h4) (pow_pos (norm_pos_iff.mpr hzne) 2)
        nlinarith [norm_nonneg y]
      refine ⟨y, hyone, ?_⟩
      have hyk : y-(κ:ℂ) = -(1-(κ:ℂ)^2)/(z-κ) := by
        rw [hy]; field_simp; ring
      rw [← hval]
      unfold arcFamily
      rw [hyk, eq_add_of_sub_eq hyk]
      field_simp
      ring
    · exact ⟨z, hgt, hval⟩

/-- The unit circle is carried into the circle with center `(1 - κ^2) / κ` and radius `1 / κ`. -/
theorem arcFamily_circle {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {τ : ℂ} (hτ : ‖τ‖=1) :
    ‖arcFamily κ τ - ((1-κ^2)/κ : ℝ)‖ = 1/κ := by
  have hn := arc_sub_ne h0 h1 hτ.ge
  have hκ : (κ:ℂ)≠0 := by exact_mod_cast h0.ne'
  have e : arcFamily κ τ - ((1-κ^2)/κ : ℝ) = τ*((κ:ℂ)*τ-1)/((κ:ℂ)*(τ-κ)) := by
    unfold arcFamily
    push_cast
    field_simp
    ring
  have hgap := arc_gap κ τ
  rw [hτ] at hgap
  have heq : ‖(κ:ℂ)*τ-1‖ = ‖τ-(κ:ℂ)‖ := by
    have hsq : ‖(κ:ℂ)*τ-1‖^2 = ‖τ-(κ:ℂ)‖^2 := by linear_combination -hgap
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  rw [e, norm_div, norm_mul, norm_mul, hτ, heq, Complex.norm_real, Real.norm_of_nonneg h0.le, one_mul]
  have : ‖τ-(κ:ℂ)‖≠0 := norm_ne_zero_iff.mpr hn
  field_simp

private def arcPoly (κ : ℝ) : Polynomial ℂ :=
  1 - Polynomial.C (1-(κ:ℂ)^2) * (Polynomial.X^2 + Polynomial.C (κ:ℂ) * Polynomial.X^3
    + Polynomial.C ((κ:ℂ)^2) * Polynomial.X^4 + Polynomial.C ((κ:ℂ)^3) * Polynomial.X^5)

private theorem arc_forward {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {n : ℕ} (hn : n<5) :
    forwardCoeff (arcFamily κ) n = (arcPoly κ).coeff (n+1) := by
  let R : ℂ → ℂ := fun t => -(1-(κ:ℂ)^2)*(κ:ℂ)^4/(1-κ*t)
  have hR : AnalyticAt ℂ R 0 :=
    analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  have hP : AnalyticAt ℂ (fun t => (arcPoly κ).eval t) 0 := (arcPoly κ).differentiable.analyticAt 0
  have E : profile (arcFamily κ) =ᶠ[𝓝 (0:ℂ)] fun t => (arcPoly κ).eval t + t^6*R t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    have ht1 : ‖t‖<1 := by simpa using ht
    have hd := arc_one_sub_ne h0 h1 ht1
    rw [arc_profile_eq h0 h1 ht1]
    simp only [arcPoly, R, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp
    ring
  have htail : taylorCoeff (fun t : ℂ => t^6*R t) (n+1) = 0 := by
    simpa only [if_neg (by omega : ¬6≤n+1)] using taylorCoeff_shift hR 6 (n+1)
  show taylorCoeff (profile (arcFamily κ)) (n+1) = _
  rw [taylorCoeff_congr E, taylorCoeff_add (f := fun t => (arcPoly κ).eval t) (g := fun t : ℂ => t^6*R t) hP
    ((analyticAt_id.pow 6).mul hR), htail, add_zero, taylorCoeff_polynomial]

/-- The fourth inverse coefficient of the map with parameter `κ`. -/
theorem arcFamily_fourth {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) :
    inverseCoeff (arcFamily κ) 4 = -((κ*(1-κ^2)*(3-4*κ^2) : ℝ) : ℂ) := by
  rw [inverseCoeff_four (arcFamily_sigma h0 h1), arc_forward h0 h1 (by omega : 4<5),
    arc_forward h0 h1 (by omega : 1<5), arc_forward h0 h1 (by omega : 2<5)]
  simp only [arcPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  norm_num
  ring

/-- The parameter at which the fourth inverse coefficient is largest in the family. -/
def arcPeak : ℝ := Real.sqrt ((21 - Real.sqrt 201)/40)

private theorem arcPeak_facts : 0<arcPeak ∧ arcPeak<1 ∧ arcPeak^2 = (21 - Real.sqrt 201)/40 ∧
    20*arcPeak^4 - 21*arcPeak^2 + 3 = 0 ∧ (4129/10000 < arcPeak ∧ arcPeak < 41301/100000) := by
  have hs : Real.sqrt 201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  have hlo : 14177446/1000000 < Real.sqrt 201 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 201 < 14177447/1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hin : 0 < (21 - Real.sqrt 201)/40 := by linarith
  have hsq : arcPeak^2 = (21 - Real.sqrt 201)/40 := Real.sq_sqrt hin.le
  have hl : 4129/10000 < arcPeak := by
    unfold arcPeak; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hu : arcPeak < 41301/100000 := by
    unfold arcPeak; rw [Real.sqrt_lt' (by norm_num)]; linarith
  refine ⟨by linarith, by linarith, hsq, ?_, hl, hu⟩
  have h4 : arcPeak^4 = ((21 - Real.sqrt 201)/40)^2 := by rw [← hsq]; ring
  rw [h4, hsq]
  linear_combination hs/80

private theorem arc_profile_le {x : ℝ} (h0 : 0≤x) (h1 : x≤1) :
    x*(1-x^2)*(3-4*x^2) ≤ arcPeak*(1-arcPeak^2)*(3-4*arcPeak^2) := by
  obtain ⟨hp0, hp1, -, heq, hl, hu⟩ := arcPeak_facts
  set c := arcPeak with hc
  set h := -4*x^3 - 8*c*x^2 + (7-12*c^2)*x + (14*c - 16*c^3) with hh
  have key : c*(1-c^2)*(3-4*c^2) - x*(1-x^2)*(3-4*x^2) = (x-c)^2*h := by
    rw [hh]; linear_combination (c - x) * heq
  have hpos : 0 ≤ h := by
    have c2 : c^2 < 1706/10000 := by nlinarith
    have c3 : c^3 < 705/10000 := by nlinarith [mul_lt_mul c2 hu.le hp0 (by norm_num : (0:ℝ) ≤ 1706/10000)]
    have h00 : 0 ≤ 14*c - 16*c^3 := by linarith
    have h11 : 0 ≤ -4 - 8*c + (7-12*c^2) + (14*c - 16*c^3) := by linarith
    have chord : (1-x)*(14*c - 16*c^3) + x*(-4 - 8*c + (7-12*c^2) + (14*c - 16*c^3)) ≤ h := by
      have e : h - ((1-x)*(14*c - 16*c^3) + x*(-4 - 8*c + (7-12*c^2) + (14*c - 16*c^3)))
          = x*(1-x)*(4*(1+x) + 8*c) := by rw [hh]; ring
      have : 0 ≤ x*(1-x)*(4*(1+x) + 8*c) :=
        mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (by linarith)
      linarith
    exact le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) h00) (mul_nonneg h0 h11)) chord
  have := mul_nonneg (sq_nonneg (x-c)) hpos
  linarith

/-- Over the whole family the modulus of the fourth inverse coefficient is largest at
`κ^2 = (21 - √201) / 40`, where it lies between `0.7939` and `0.794`; this exceeds the value `3/4`. -/
theorem arcFamily_fourth_max :
    (0<arcPeak ∧ arcPeak<1 ∧ arcPeak^2 = (21 - Real.sqrt 201)/40) ∧
    (∀ κ : ℝ, 0<κ → κ<1 → ‖inverseCoeff (arcFamily κ) 4‖ ≤ ‖inverseCoeff (arcFamily arcPeak) 4‖) ∧
    7939/10000 < ‖inverseCoeff (arcFamily arcPeak) 4‖ ∧ ‖inverseCoeff (arcFamily arcPeak) 4‖ < 794/1000 := by
  obtain ⟨hp0, hp1, hsq, heq, hl, hu⟩ := arcPeak_facts
  have hs : Real.sqrt 201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ κ : ℝ, 0<κ → κ<1 → ‖inverseCoeff (arcFamily κ) 4‖ = |κ*(1-κ^2)*(3-4*κ^2)| := by
    intro κ h0 h1
    rw [arcFamily_fourth h0 h1, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hs_lo : 14177446/1000000 < Real.sqrt 201 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 201 < 14177447/1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have d2l : 1705638/10000000 < arcPeak^2 := by rw [hsq]; linarith
  have d2u : arcPeak^2 < 1705640/10000000 := by rw [hsq]; linarith
  have dl : 412993/1000000 < arcPeak := by nlinarith
  have du : arcPeak < 412995/1000000 := by nlinarith
  have vlo : 7939/10000 < arcPeak*(1-arcPeak^2)*(3-4*arcPeak^2) := by
    have h1 := mul_lt_mul'' dl (show 829436/1000000 - 1/10000000 < 1-arcPeak^2 by linarith)
      (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 (show 2317744/1000000 - 1/1000000 < 3-4*arcPeak^2 by linarith)
      (by norm_num) (by norm_num)
    exact lt_trans (by norm_num) h2
  have vhi : arcPeak*(1-arcPeak^2)*(3-4*arcPeak^2) < 794/1000 := by
    have h1 := mul_lt_mul'' du (show 1-arcPeak^2 < 829437/1000000 by linarith) hp0.le (by linarith)
    have h2 := mul_lt_mul'' h1 (show 3-4*arcPeak^2 < 2317745/1000000 by linarith)
      (mul_nonneg hp0.le (by linarith)) (by linarith)
    exact lt_trans h2 (by norm_num)
  have hpeak : ‖inverseCoeff (arcFamily arcPeak) 4‖ = arcPeak*(1-arcPeak^2)*(3-4*arcPeak^2) := by
    rw [hnorm _ hp0 hp1, abs_of_pos (lt_trans (by norm_num) vlo)]
  refine ⟨⟨hp0, hp1, hsq⟩, fun κ h0 h1 => ?_, by rw [hpeak]; exact vlo, by rw [hpeak]; exact vhi⟩
  rw [hpeak, hnorm κ h0 h1, abs_le]
  refine ⟨?_, arc_profile_le h0.le h1.le⟩
  have hA : 0 ≤ κ*(1-κ^2) := mul_nonneg h0.le (by nlinarith)
  have hB : -1 ≤ 3-4*κ^2 := by nlinarith
  have hA1 : κ*(1-κ^2) ≤ 1/2 := by nlinarith [sq_nonneg (κ-1/2), sq_nonneg (κ-3/5), mul_nonneg h0.le (sq_nonneg (κ-3/5))]
  have := mul_le_mul_of_nonneg_left hB hA
  linarith

end Springer
