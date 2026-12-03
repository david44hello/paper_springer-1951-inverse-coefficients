/-
Bieberbach's bound for the second coefficient and the Koebe quarter theorem, from the area theorem; the Koebe
estimate used in the proof of the flow lemma; and the conformality of the map `√t / φ (1/G (w))` on the whole image.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaTwins
public import Springer.ConformalRiemann

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset
open scoped Topology
namespace Springer

private theorem disc_open : IsOpen disc := isOpen_ball

private theorem zero_mem_disc : (0:ℂ) ∈ disc := by simp [disc]

/-- The second Taylor coefficient of a normalized one-to-one function in the disk has modulus at most `2`. -/
theorem second_coeff_norm_le_two {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f disc) (hi : InjOn f disc) (h0 : f 0 = 0)
    (h1 : HasDerivAt f 1 0) : ‖taylorCoeff f 2‖ ≤ 2 := by
  have hnhds : disc ∈ 𝓝 (0:ℂ) := disc_open.mem_nhds zero_mem_disc
  set h : ℂ → ℂ := dslope f 0 with hhdef
  have hhd : DifferentiableOn ℂ h disc := (differentiableOn_dslope hnhds).mpr ha.differentiableOn
  have hha : AnalyticOnNhd ℂ h disc := hhd.analyticOnNhd disc_open
  have hh0 : h 0 = 1 := by rw [hhdef, dslope_same, h1.deriv]
  have hfh : ∀ z : ℂ, f z = z * h z := fun z => by
    have e := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, h0, sub_zero] at e
    exact e.symm
  have hne : ∀ z ∈ disc, h z ≠ 0 := by
    intro z hz hzero
    by_cases hz0 : z = 0
    · rw [hz0, hh0] at hzero
      exact one_ne_zero hzero
    · have e : f z = f 0 := by rw [hfh z, hzero, mul_zero, h0]
      exact hz0 (hi hz zero_mem_disc e)
  have hq : DifferentiableOn ℂ (fun z => deriv h z / h z) disc :=
    hha.deriv.differentiableOn.div hhd hne
  obtain ⟨M, hM⟩ := DifferentiableOn.isExactOn_ball (c := (0:ℂ)) (r := 1) hq
  set L : ℂ → ℂ := fun z => M z - M 0 with hLdef
  have hL : ∀ z ∈ disc, HasDerivAt L (deriv h z / h z) z := fun z hz => (hM z hz).sub_const _
  have hL0 : L 0 = 0 := sub_self _
  have hLa : AnalyticOnNhd ℂ L disc :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt) disc_open
  have hexp : ∀ z ∈ disc, h z = exp (L z) := by
    have hP : ∀ z ∈ disc, HasDerivAt (fun x => h x * exp (-L x)) 0 z := by
      intro z hz
      have e := ((hha z hz).differentiableAt.hasDerivAt).mul ((hL z hz).neg.cexp)
      have hz0 := hne z hz
      refine e.congr_deriv ?_
      rw [Pi.neg_apply]
      field_simp
      ring
    intro z hz
    have hconst := disc_open.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
      (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hP x hx).deriv)
      hz zero_mem_disc
    rw [hh0, hL0, neg_zero, exp_zero, mul_one, exp_neg] at hconst
    rwa [← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at hconst
  set s : ℂ → ℂ := fun z => exp (L z / 2) with hsdef
  have hs2 : ∀ z ∈ disc, s z^2 = h z := fun z hz => by
    rw [hsdef, hexp z hz, pow_two, ← exp_add, add_halves]
  set g : ℂ → ℂ := fun z => z * exp (-(L ((z⁻¹)^2))/2) with hgdef
  have hsq : ∀ z : ℂ, ‖z‖ < 1 → z^2 ∈ disc := fun z hz => by
    rw [disc, mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hinv : ∀ z ∈ exterior, ‖z⁻¹‖ < 1 := fun z hz => by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hz0 : ∀ z ∈ exterior, z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖z‖ from hz))
  have hgF : ∀ z : ℂ, g z = (z⁻¹ * s ((z⁻¹)^2))⁻¹ := fun z => by
    simp only [hgdef, hsdef]
    rw [mul_inv, inv_inv, ← exp_neg, neg_div]
  have hF2 : ∀ u : ℂ, ‖u‖ < 1 → (u * s (u^2))^2 = f (u^2) := fun u hu => by
    rw [mul_pow, hs2 _ (hsq u hu), hfh (u^2)]
  have hprof : profile g = fun t => exp (-(L (t^2))/2) := by
    funext t
    by_cases ht : t = 0
    · simp [profile, ht, hL0]
    · rw [profile, ite_eq_right ht, hgdef]
      simp only [inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hEa : ∀ t ∈ disc, AnalyticAt ℂ (fun t => exp (-(L (t^2))/2)) t := fun t ht => by
    have ht1 : ‖t‖ < 1 := by simpa [disc] using ht
    have hsqa : AnalyticAt ℂ (fun x : ℂ => x^2) t := analyticAt_id.pow 2
    have hc : AnalyticAt ℂ (fun x => L (x^2)) t := (hLa _ (hsq t ht1)).comp_of_eq hsqa rfl
    exact (hc.neg.div_const).cexp
  have hLsq : ∀ t : ℂ, ‖t‖ < 1 →
      HasDerivAt (fun x => exp (-(L (x^2))/2))
        (exp (-(L (t^2))/2) * (-(deriv h (t^2) / h (t^2))/2) * (2*t)) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℂ => x^2) (2*t) t := by simpa using hasDerivAt_pow 2 t
    have hc := HasDerivAt.comp (h := fun x : ℂ => x^2) t (hL _ (hsq t ht)) hpow
    have e := (hc.neg.div_const 2).cexp
    refine e.congr_deriv ?_
    simp only [Pi.neg_apply, comp_apply]
    ring
  have hg : Sigma g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have hi1 : AnalyticAt ℂ (fun x : ℂ => (x⁻¹)^2) z := (analyticAt_id.inv (hz0 z hz)).pow 2
      have hc : AnalyticAt ℂ (fun x => L ((x⁻¹)^2)) z :=
        (hLa _ (hsq _ (hinv z hz))).comp_of_eq hi1 rfl
      exact analyticAt_id.mul (hc.neg.div_const).cexp
    · intro a haz b hbz hab
      rw [hgF a, hgF b, inv_inj] at hab
      have hf : f ((a⁻¹)^2) = f ((b⁻¹)^2) := by
        rw [← hF2 _ (hinv a haz), ← hF2 _ (hinv b hbz), hab]
      have hsqeq := hi (hsq _ (hinv a haz)) (hsq _ (hinv b hbz)) hf
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq with h2 | h2
      · exact inv_injective h2
      · exfalso
        rw [h2, neg_sq, neg_mul] at hab
        have hzero : b⁻¹ * s ((b⁻¹)^2) = 0 := by linear_combination (-(1:ℂ)/2) * hab
        exact (mul_ne_zero (inv_ne_zero (hz0 b hbz)) (exp_ne_zero _)) hzero
    · rw [hprof]
      exact hEa
    · rw [hprof]
      have e := hLsq 0 (by simp)
      rw [mul_zero, mul_zero] at e
      exact e.deriv
  have hbound := hg.first_coeff_norm_le_one
  have hcoeff : forwardCoeff g 1 = -(deriv h 0)/2 := by
    rw [forwardCoeff, hprof, taylorCoeff, show (1+1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun x => exp (-(L (x^2))/2)) =ᶠ[𝓝 0]
        fun t => (exp (-(L (t^2))/2) * (-(deriv h (t^2) / h (t^2))/2)) * (2*t) := by
      filter_upwards [hnhds] with t ht
      exact (hLsq t (by simpa [disc] using ht)).deriv
    rw [hev.deriv_eq]
    have hA : DifferentiableAt ℂ (fun t => exp (-(L (t^2))/2) * (-(deriv h (t^2) / h (t^2))/2)) 0 := by
      have hsqa : AnalyticAt ℂ (fun x : ℂ => x^2) 0 := analyticAt_id.pow 2
      have h00 : (0:ℂ)^2 = 0 := by simp
      have hd1 : AnalyticAt ℂ (fun x => deriv h (x^2)) 0 :=
        (hha.deriv 0 zero_mem_disc).comp_of_eq hsqa h00
      have hd2 : AnalyticAt ℂ (fun x => h (x^2)) 0 := (hha 0 zero_mem_disc).comp_of_eq hsqa h00
      have hq0 : AnalyticAt ℂ (fun x => deriv h (x^2) / h (x^2)) 0 :=
        hd1.div hd2 (by simp [hh0])
      exact (hEa 0 zero_mem_disc).differentiableAt.mul (hq0.neg.div_const).differentiableAt
    have h2 : HasDerivAt (fun t : ℂ => 2*t) 2 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul 2
    have hm := hA.hasDerivAt.mul h2
    have hm' : deriv (fun t => (exp (-(L (t^2))/2) * (-(deriv h (t^2) / h (t^2))/2)) * (2*t)) 0
        = -(deriv h 0) := by
      refine hm.deriv.trans ?_
      simp [hL0, hh0]
    rw [hm', Nat.factorial_two]
    push_cast
    ring
  have hf2 : taylorCoeff f 2 = deriv h 0 := by
    have e : f = fun z => z^1 * h z := by
      funext z
      rw [pow_one]
      exact hfh z
    rw [e, taylorCoeff_shift (hha 0 zero_mem_disc), ite_eq_left (by norm_num : 1 ≤ 2)]
    simp [taylorCoeff, iteratedDeriv_one]
  rw [hcoeff, norm_div, norm_neg, ← hf2] at hbound
  norm_num at hbound
  linarith

/-- The Koebe quarter theorem: a value omitted by a normalized one-to-one function has modulus at least `1/4`. -/
theorem koebe_quarter {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f disc) (hi : InjOn f disc) (h0 : f 0 = 0)
    (h1 : HasDerivAt f 1 0) {w : ℂ} (hw : ∀ z ∈ disc, f z ≠ w) : 1/4 ≤ ‖w‖ := by
  have hw0 : w ≠ 0 := fun h => hw 0 zero_mem_disc (by rw [h0, h])
  have hsub : ∀ z ∈ disc, w - f z ≠ 0 := fun z hz => sub_ne_zero.mpr (hw z hz).symm
  set k : ℂ → ℂ := fun z => f z * w / (w - f z) with hkdef
  have hka : AnalyticOnNhd ℂ k disc := fun z hz =>
    ((ha z hz).mul analyticAt_const).div (analyticAt_const.sub (ha z hz)) (hsub z hz)
  have hki : InjOn k disc := by
    intro a haz b hbz hab
    simp only [hkdef] at hab
    rw [div_eq_div_iff (hsub a haz) (hsub b hbz)] at hab
    have e : w^2 * (f a - f b) = 0 := by linear_combination hab
    exact hi haz hbz (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hw0)))
  have hk0 : k 0 = 0 := by simp [hkdef, h0]
  have hk1 : HasDerivAt k 1 0 := by
    have e := (h1.mul_const w).div (h1.const_sub w) (hsub 0 zero_mem_disc)
    refine e.congr_deriv ?_
    rw [h0]
    field_simp
    ring
  have hfa := ha 0 zero_mem_disc
  have hka0 := hka 0 zero_mem_disc
  have hid : k =ᶠ[𝓝 0] fun z => f z + w⁻¹ * (k z * f z) := by
    filter_upwards [disc_open.mem_nhds zero_mem_disc] with z hz
    have hz' := hsub z hz
    simp only [hkdef]
    field_simp
    ring
  have hf1 : taylorCoeff f 1 = 1 := by simp [taylorCoeff, iteratedDeriv_one, h1.deriv]
  have hk1' : taylorCoeff k 1 = 1 := by simp [taylorCoeff, iteratedDeriv_one, hk1.deriv]
  have hcoeff : taylorCoeff k 2 = taylorCoeff f 2 + w⁻¹ := by
    have hprod : AnalyticAt ℂ (fun z => k z * f z) 0 := hka0.mul hfa
    have hcm : AnalyticAt ℂ (fun z => w⁻¹ * (k z * f z)) 0 := analyticAt_const.mul hprod
    rw [taylorCoeff_congr hid, taylorCoeff_add hfa hcm, taylorCoeff_const_mul, taylorCoeff_mul hka0 hfa]
    simp [sum_range_succ, hf1, hk1', hk0, h0]
  have A := second_coeff_norm_le_two ha hi h0 h1
  have B := second_coeff_norm_le_two hka hki hk0 hk1
  have hinvle : ‖w⁻¹‖ ≤ 4 := by
    have e : w⁻¹ = taylorCoeff k 2 - taylorCoeff f 2 := by rw [hcoeff]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_inv] at hinvle
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [inv_le_comm₀ hpos (by norm_num)] at hinvle
  linarith

/-- The Koebe estimate in the form used in the paper: `|φ(ζ)| ≥ |φ'(0)| |ζ| / 4` for a one-to-one function in the
disk with `φ(0) = 0`. -/
theorem koebe_lower_bound {φ : ℂ → ℂ} {c : ℂ} (ha : AnalyticOnNhd ℂ φ disc) (hi : InjOn φ disc) (h0 : φ 0 = 0)
    (hd : HasDerivAt φ c 0) {ζ : ℂ} (hζ : ζ ∈ disc) : ‖c‖ * ‖ζ‖ / 4 ≤ ‖φ ζ‖ := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hz : ζ = 0
  · simp [hz]
  set r : ℝ := ‖ζ‖ with hrdef
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hr1 : r < 1 := by simpa [disc] using hζ
  have hrc : (r:ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hc
  have hnr : ∀ z : ℂ, ‖(r:ℂ)*z‖ = r * ‖z‖ := fun z => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hmem : ∀ z ∈ disc, (r:ℂ)*z ∈ disc := fun z hz' => by
    have h : ‖z‖ < 1 := by simpa [disc] using hz'
    rw [disc, mem_ball_zero_iff, hnr]
    nlinarith [norm_nonneg z]
  set f : ℂ → ℂ := fun z => φ ((r:ℂ)*z) / ((r:ℂ)*c) with hfdef
  have hfa : AnalyticOnNhd ℂ f disc := fun z hz' => by
    have hm : AnalyticAt ℂ (fun x : ℂ => (r:ℂ)*x) z := analyticAt_const.mul analyticAt_id
    exact ((ha _ (hmem z hz')).comp_of_eq hm rfl).div_const
  have hfi : InjOn f disc := fun a haz b hbz hab => by
    have e := (div_left_inj' hrc).mp hab
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0) (hi (hmem a haz) (hmem b hbz) e)
  have hf0 : f 0 = 0 := by simp [hfdef, h0]
  have hf1 : HasDerivAt f 1 0 := by
    have hm : HasDerivAt (fun x : ℂ => (r:ℂ)*x) (r:ℂ) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (r:ℂ)
    have hd' : HasDerivAt φ c ((r:ℂ)*0) := by rwa [mul_zero]
    have e := (hd'.comp 0 hm).div_const ((r:ℂ)*c)
    refine e.congr_deriv ?_
    rw [mul_comm c, div_self hrc]
  have homit : ∀ z ∈ disc, f z ≠ φ ζ / ((r:ℂ)*c) := by
    intro z hz' h
    have e := (div_left_inj' hrc).mp h
    have h2 := hi (hmem z hz') hζ e
    have h3 := congrArg norm h2
    rw [hnr, ← hrdef] at h3
    have h4 : ‖z‖ < 1 := by simpa [disc] using hz'
    nlinarith
  have h := koebe_quarter hfa hfi hf0 hf1 homit
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    le_div_iff₀ (mul_pos hr (norm_pos_iff.mpr hc))] at h
  linarith

/-- `|φ_l(ζ)| ≥ ρ |ζ| / 4` for the maps of the Loewner family, `0 ≤ l ≤ log (1/ρ)`. -/
theorem loewner_map_lower_bound {φ : ℂ → ℂ} {ρ l : ℝ} (hρ : 0<ρ) (hl : l ∈ Icc 0 (Real.log (1/ρ)))
    (ha : AnalyticOnNhd ℂ φ disc) (hi : InjOn φ disc) (h0 : φ 0 = 0) (hd : HasDerivAt φ (Real.exp (-l) : ℂ) 0)
    {ζ : ℂ} (hζ : ζ ∈ disc) : ρ * ‖ζ‖ / 4 ≤ ‖φ ζ‖ := by
  have h := koebe_lower_bound ha hi h0 hd hζ
  rw [norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have hle : ρ ≤ Real.exp (-l) := by
    have h2 := hl.2
    rw [one_div, Real.log_inv] at h2
    calc ρ = Real.exp (Real.log ρ) := (Real.exp_log hρ).symm
      _ ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ h
  have := mul_le_mul_of_nonneg_right hle (norm_nonneg ζ)
  linarith

private theorem sigma_image_open {g : ℂ → ℂ} (hg : Sigma g) : IsOpen (g '' exterior) := by
  have hopen : IsOpen exterior := isOpen_lt continuous_const continuous_norm
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  rcases (hg.analytic.mono hball).is_constant_or_isOpen (convex_ball z r).isPreconnected with ⟨v, hv⟩ | hom
  · exfalso
    have hmem : z + ((r/2 : ℝ) : ℂ) ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have heq := hg.univalent (hball hmem) hz ((hv _ hmem).trans (hv z (mem_ball_self hr)).symm)
    have h0 : ((r/2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : r/2 = 0 := by exact_mod_cast h0
    linarith
  · exact mem_of_superset ((hom _ Subset.rfl isOpen_ball).mem_nhds (mem_image_of_mem g (mem_ball_self hr)))
      (image_mono hball)

/-- The map `√t / φ(1/G(w))` is conformal on the whole image of the map `g` and takes its values outside the disk
of radius `√t`. -/
theorem flow_map_conformal {g : ℂ → ℂ} (hg : Sigma g) {φ : ℂ → ℂ} (ha : AnalyticOnNhd ℂ φ disc)
    (hm : MapsTo φ disc disc) (hi : InjOn φ disc) (h0 : φ 0 = 0) {t : ℝ} (ht : 0<t) :
    AnalyticOnNhd ℂ (fun w => (√t : ℂ) / φ (invFunOn g exterior w)⁻¹) (g '' exterior) ∧
    InjOn (fun w => (√t : ℂ) / φ (invFunOn g exterior w)⁻¹) (g '' exterior) ∧
    MapsTo (fun w => (√t : ℂ) / φ (invFunOn g exterior w)⁻¹) (g '' exterior) {y | √t < ‖y‖} := by
  have hopen : IsOpen exterior := isOpen_lt continuous_const continuous_norm
  have hgd : DifferentiableOn ℂ g exterior := hg.analytic.differentiableOn
  have himg : IsOpen (g '' exterior) := sigma_image_open hg
  have hG : DifferentiableOn ℂ (invFunOn g exterior) (g '' exterior) :=
    differentiableOn_invFunOn_of_injOn hopen hgd hg.univalent
  have hGa := hG.analyticOnNhd himg
  have hmemG : ∀ w ∈ g '' exterior, invFunOn g exterior w ∈ exterior ∧ g (invFunOn g exterior w) = w :=
    fun w hw => ⟨invFunOn_mem hw, invFunOn_eq hw⟩
  have hinner : ∀ w ∈ g '' exterior, (invFunOn g exterior w)⁻¹ ∈ disc ∧ (invFunOn g exterior w)⁻¹ ≠ 0 := by
    intro w hw
    have h1 : 1 < ‖invFunOn g exterior w‖ := (hmemG w hw).1
    refine ⟨?_, inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans h1))⟩
    rw [disc, mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ h1
  have hφne : ∀ w ∈ g '' exterior, φ (invFunOn g exterior w)⁻¹ ≠ 0 := by
    intro w hw h
    exact (hinner w hw).2 (hi (hinner w hw).1 zero_mem_disc (h.trans h0.symm))
  have hsqrt : (√t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hi1 : AnalyticAt ℂ (fun x => (invFunOn g exterior x)⁻¹) w :=
      (hGa w hw).inv (fun h => (hinner w hw).2 (by rw [h, inv_zero]))
    have hc : AnalyticAt ℂ (fun x => φ (invFunOn g exterior x)⁻¹) w :=
      (ha _ (hinner w hw).1).comp_of_eq hi1 rfl
    exact analyticAt_const.div hc (hφne w hw)
  · intro a haw b hbw hab
    simp only at hab
    rw [div_eq_div_iff (hφne a haw) (hφne b hbw)] at hab
    have e := mul_left_cancel₀ hsqrt hab
    have h2 := hi (hinner a haw).1 (hinner b hbw).1 e.symm
    have h3 := inv_injective h2
    rw [← (hmemG a haw).2, ← (hmemG b hbw).2, h3]
  · intro w hw
    have hlt : ‖φ (invFunOn g exterior w)⁻¹‖ < 1 := by
      have := hm (hinner w hw).1
      simpa [disc] using this
    have hpos : 0 < ‖φ (invFunOn g exterior w)⁻¹‖ := norm_pos_iff.mpr (hφne w hw)
    change √t < ‖(√t : ℂ) / φ (invFunOn g exterior w)⁻¹‖
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ht), lt_div_iff₀ hpos]
    exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr ht) hlt

end Springer
