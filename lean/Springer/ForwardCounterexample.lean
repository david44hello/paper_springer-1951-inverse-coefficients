/-
The analogue of the conjecture for the coefficients of the map itself, `|b_n| ≤ 2/(n+1)`, fails at every odd
`n ≥ 3` (a result of Bazilevich). One composition of five slit maps of the disk serves every such `n`, through the
p-th root transform with `n = 2p - 1`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.Netanyahu

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset
open scoped Topology ComplexConjugate
namespace Springer

/-- A one-to-one self-map of the disk `f(x) = r (x + a x^2 + b x^3 + ...)`. -/
private structure DiskJet (f : ℂ → ℂ) (r a b : ℂ) : Prop where
  maps : MapsTo f disc disc
  inj : InjOn f disc
  quot : ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ disc ∧ (∀ x, f x = x * ψ x) ∧ ψ 0 = r ∧
    taylorCoeff ψ 1 = r*a ∧ taylorCoeff ψ 2 = r*b

private theorem zero_in_disc : (0:ℂ) ∈ disc := by simp [disc]

private theorem taylorCoeff_scale_arg (ψ : ℂ → ℂ) (k : ℂ) (n : ℕ) :
    taylorCoeff (fun x => ψ (k*x)) n = k^n * taylorCoeff ψ n := by
  have e : (fun x => ψ (k*x)) = fun x => ψ (x / k⁻¹) := by
    funext x; rw [div_inv_eq_mul, mul_comm]
  rw [e, taylorCoeff_div_arg, inv_pow, div_inv_eq_mul, mul_comm]

private theorem DiskJet.comp {f g : ℂ → ℂ} {r a b s c d : ℂ} (hf : DiskJet f r a b) (hg : DiskJet g s c d) :
    DiskJet (f ∘ g) (r*s) (c + s*a) (d + 2*s*a*c + s^2*b) := by
  obtain ⟨F, hF, hfF, F0, F1, F2⟩ := hf.quot
  obtain ⟨G, hG, hgG, G0, G1, G2⟩ := hg.quot
  have hga (x : ℂ) (hx : x ∈ disc) : AnalyticAt ℂ g x := by
    have e : g = fun y => y * G y := funext hgG
    rw [e]
    exact analyticAt_id.mul (hG x hx)
  refine ⟨hf.maps.comp hg.maps, hf.inj.comp hg.inj hg.maps,
    fun x => G x * F (x * G x), fun x hx => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun y => y * G y) x := analyticAt_id.mul (hG x hx)
    have h2 : x * G x ∈ disc := by rw [← hgG]; exact hg.maps hx
    exact (hG x hx).mul ((hF _ h2).comp_of_eq h1 rfl)
  · rw [comp_apply, hfF, hgG]; ring
  · simp [G0, F0, mul_comm]
  all_goals
    have hG0 : AnalyticAt ℂ G 0 := hG 0 zero_in_disc
    have hF0 : AnalyticAt ℂ F 0 := hF 0 zero_in_disc
  · rw [taylorCoeff_mul_comp hG0 1 hF0 hG0]
    have e1 : taylorCoeff (fun x => G x * G x ^ 1) 0 = s^2 := by
      rw [taylorCoeff_zero, G0]; ring
    have e0 : (fun x => G x * G x ^ 0) = G := by funext x; ring
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, e0, e1,
      taylorCoeff_zero F, F0, F1, G1]
    ring
  · rw [taylorCoeff_mul_comp hG0 2 hF0 hG0]
    have e0 : (fun x => G x * G x ^ 0) = G := by funext x; ring
    have e1 : taylorCoeff (fun x => G x * G x ^ 1) 1 = 2*s*(s*c) := by
      have e : (fun x => G x * G x ^ 1) = fun x => G x * G x := by funext x; ring
      rw [e, taylorCoeff_mul hG0 hG0]
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, taylorCoeff_zero, G0, G1]
      ring
    have e2 : taylorCoeff (fun x => G x * G x ^ 2) 0 = s^3 := by
      rw [taylorCoeff_zero, G0]; ring
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, e0, e1, e2,
      show 2-1 = 1 by rfl, taylorCoeff_zero F, F0, F1, F2, G2]
    ring

/-- The slit map of the disk with derivative `ρ` at the origin. -/
private def diskSlit (ρ : ℝ) (x : ℂ) : ℂ :=
  (1 - (1 - 4*(ρ:ℂ)*x/(1+x)^2) ^ ((1:ℂ)/2)) / (1 + (1 - 4*(ρ:ℂ)*x/(1+x)^2) ^ ((1:ℂ)/2))

private theorem diskSlit_facts {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {x : ℂ} (hx : x ∈ disc) :
    AnalyticAt ℂ (diskSlit ρ) x ∧ ‖diskSlit ρ x‖ < 1 ∧
      diskSlit ρ x * (1+x)^2 = (ρ:ℂ) * x * (1 + diskSlit ρ x)^2 := by
  have hxn : ‖x‖ < 1 := by simpa [disc] using hx
  have h1x : 1 + x ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hxn
    exact lt_irrefl _ hxn
  set y : ℂ := 4*(ρ:ℂ)*x/(1+x)^2 with hy
  have hslit : 1 - y ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_contra h
    push Not at h
    obtain ⟨hre, him⟩ := h
    set t : ℝ := -(1-y).re with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith
    have hyv : y = ((1+t : ℝ) : ℂ) := by
      have e : 1 - y = ((-t : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [ofReal_re, ht, neg_neg]
        · rw [ofReal_im, him]
      push_cast at e ⊢
      linear_combination -e
    have hx0 : x ≠ 0 := by
      intro h
      have h2 : y = 0 := by rw [hy, h, mul_zero, zero_div]
      rw [h2] at hyv
      have h3 := congrArg Complex.re hyv
      rw [zero_re, ofReal_re] at h3
      linarith
    set a : ℝ := (1+t)/ρ with ha
    have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ h0]; linarith
    have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le one_pos ha1).ne'
    have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have key : 4*x = (a:ℂ) * (1+x)^2 := by
      have e : 4*(ρ:ℂ)*x = ((1+t : ℝ) : ℂ) * (1+x)^2 := by
        rw [← hyv, hy, div_mul_cancel₀ _ (pow_ne_zero 2 h1x)]
      have e2 : ((1+t : ℝ) : ℂ) = (ρ:ℂ) * a := by
        rw [ha, Complex.ofReal_div, mul_div_cancel₀ _ hρc]
      rw [e2] at e
      exact mul_left_cancel₀ hρc (by linear_combination e)
    have hsum : x + x⁻¹ = ((4/a - 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
      linear_combination -key
    have hmem : 4/a - 2 ∈ Icc (-2:ℝ) 2 := by
      have hap : 0 < a := lt_of_lt_of_le one_pos ha1
      have h2 : 4/a ≤ 4 := by rw [div_le_iff₀ hap]; linarith
      have h3 : 0 ≤ 4/a := by positivity
      constructor <;> linarith
    exact hxn.ne (norm_eq_one_of_add_inv hx0 hmem hsum)
  set w : ℂ := (1-y) ^ ((1:ℂ)/2) with hw
  have hw2 : w^2 = 1 - y := by
    rw [hw, show (1:ℂ)/2 = ((2:ℕ):ℂ)⁻¹ by norm_num, Complex.cpow_nat_inv_pow _ two_ne_zero]
  have hne : 1 - y ≠ 0 := slitPlane_ne_zero hslit
  have hwre : 0 < w.re := by
    rw [hw, cpow_def_of_ne_zero hne, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e : (log (1-y) * (1/2)).im = arg (1-y) / 2 := by
      rw [show (1:ℂ)/2 = (((1:ℝ)/2 : ℝ) : ℂ) by push_cast; ring, mul_comm, im_ofReal_mul, log_im]
      ring
    rw [e]
    have hlt : arg (1-y) < Real.pi := lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi hslit)
    constructor
    · linarith [neg_pi_lt_arg (1-y)]
    · linarith
  have h1w : 1 + w ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [add_re, one_re, zero_re] at h2
    linarith
  have hval : diskSlit ρ x = (1-w)/(1+w) := rfl
  refine ⟨?_, ?_, ?_⟩
  · have ha1 : AnalyticAt ℂ (fun z : ℂ => 1+z) x := analyticAt_const.add analyticAt_id
    have hrad : AnalyticAt ℂ (fun z : ℂ => 1 - 4*(ρ:ℂ)*z/(1+z)^2) x :=
      analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div (ha1.pow 2) (pow_ne_zero _ h1x))
    have hroot : AnalyticAt ℂ (fun z : ℂ => (1 - 4*(ρ:ℂ)*z/(1+z)^2) ^ ((1:ℂ)/2)) x :=
      hrad.cpow analyticAt_const hslit
    exact (analyticAt_const.sub hroot).div (analyticAt_const.add hroot) h1w
  · rw [hval, norm_div, div_lt_one (norm_pos_iff.mpr h1w)]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, zero_sub, zero_add]
    nlinarith
  · have e : y * (1+x)^2 = 4*(ρ:ℂ)*x := by rw [hy, div_mul_cancel₀ _ (pow_ne_zero 2 h1x)]
    rw [hval]
    have e1 : 1 + (1-w)/(1+w) = 2/(1+w) := by field_simp; ring
    rw [e1]
    field_simp
    linear_combination (-(1+x)^2) * hw2 + e

private theorem diskSlit_jet {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {k : ℂ} (hk : ‖k‖ = 1) :
    DiskJet (fun x => conj k * diskSlit ρ (k*x)) ρ (-2*(1-ρ)*k) ((1-ρ)*(3-5*ρ)*k^2) := by
  have hkk : conj k * k = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hk, one_pow, Complex.ofReal_one]
  have hck : ‖conj k‖ = 1 := by rw [norm_conj, hk]
  have hk0 : k ≠ 0 := norm_pos_iff.mp (by rw [hk]; exact one_pos)
  have hrot {x : ℂ} (hx : x ∈ disc) : k*x ∈ disc := by simpa [disc, norm_mul, hk] using hx
  have hd0 : diskSlit ρ 0 = 0 := by simp [diskSlit]
  set h := diskSlit ρ with hh
  have hha : AnalyticOnNhd ℂ h disc := fun x hx => (diskSlit_facts h0 h1 hx).1
  set ψ := dslope h 0 with hψ
  have hψa : AnalyticOnNhd ℂ ψ disc :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds zero_in_disc)).mpr
      hha.differentiableOn).analyticOnNhd isOpen_ball
  have hfac (x : ℂ) : h x = x * ψ x := by
    have e := sub_smul_dslope h 0 x
    rw [sub_zero, smul_eq_mul, hd0, sub_zero] at e
    exact e.symm
  have hψ0a : AnalyticAt ℂ ψ 0 := hψa 0 zero_in_disc
  -- the functional equation, divided by `x`
  have heq : (fun x => ψ x * (1 + x*(2 + x))) =ᶠ[𝓝 0]
      fun x => (ρ:ℂ) * (1 + x^1 * (2*ψ x + x^1 * ψ x^2)) := by
    have key : ∀ x ∈ disc, x ≠ 0 → ψ x * (1 + x*(2 + x)) = (ρ:ℂ) * (1 + x^1 * (2*ψ x + x^1 * ψ x^2)) := by
      intro x hx hx0
      have e := (diskSlit_facts h0 h1 hx).2.2
      rw [← hh, hfac] at e
      apply mul_left_cancel₀ hx0
      linear_combination e
    have hl : AnalyticAt ℂ (fun x => ψ x * (1 + x*(2 + x))) 0 :=
      hψ0a.mul (analyticAt_const.add (analyticAt_id.mul (analyticAt_const.add analyticAt_id)))
    have hr : AnalyticAt ℂ (fun x => (ρ:ℂ) * (1 + x^1 * (2*ψ x + x^1 * ψ x^2))) 0 :=
      analyticAt_const.mul (analyticAt_const.add ((analyticAt_id.pow 1).mul
        ((analyticAt_const.mul hψ0a).add ((analyticAt_id.pow 1).mul (hψ0a.pow 2)))))
    refine (hl.frequently_eq_iff_eventually_eq hr).mp (Eventually.frequently ?_)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds zero_in_disc] with x hx hx0
    exact key x hx hx0
  have ψ0 : ψ 0 = ρ := by
    have e := heq.eq_of_nhds
    simpa using e
  have hquad : AnalyticAt ℂ (fun x : ℂ => 2 + x) 0 := analyticAt_const.add analyticAt_id
  have hden : AnalyticAt ℂ (fun x : ℂ => 1 + x*(2 + x)) 0 :=
    analyticAt_const.add (analyticAt_id.mul hquad)
  have hinner : AnalyticAt ℂ (fun x => 2*ψ x + x^1 * ψ x^2) 0 :=
    (analyticAt_const.mul hψ0a).add ((analyticAt_id.pow 1).mul (hψ0a.pow 2))
  have dcoef (n : ℕ) : taylorCoeff (fun x : ℂ => 1 + x*(2 + x)) n
      = if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 1 else 0 := by
    have e : (fun x : ℂ => 1 + x*(2 + x)) = fun x => (x^0 + 2*x^1) + x^2 := by funext x; ring
    have p0 : AnalyticAt ℂ (fun x : ℂ => x^0) 0 := analyticAt_id.pow 0
    have p1 : AnalyticAt ℂ (fun x : ℂ => 2*x^1) 0 := analyticAt_const.mul (analyticAt_id.pow 1)
    have p01 : AnalyticAt ℂ (fun x : ℂ => x^0 + 2*x^1) 0 := p0.add p1
    have p2 : AnalyticAt ℂ (fun x : ℂ => x^2) 0 := analyticAt_id.pow 2
    rw [e, taylorCoeff_add p01 p2, taylorCoeff_add p0 p1, taylorCoeff_const_mul, taylorCoeff_pow,
      taylorCoeff_pow, taylorCoeff_pow]
    rcases n with _ | _ | _ | n <;> simp
  have rcoef (n : ℕ) : taylorCoeff (fun x => (ρ:ℂ) * (1 + x^1 * (2*ψ x + x^1 * ψ x^2))) n
      = (ρ:ℂ) * ((if n = 0 then 1 else 0) +
          if 1 ≤ n then taylorCoeff (fun x => 2*ψ x + x^1 * ψ x^2) (n-1) else 0) := by
    have p1 : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    have p2 : AnalyticAt ℂ (fun x => x^1 * (2*ψ x + x^1 * ψ x^2)) 0 := (analyticAt_id.pow 1).mul hinner
    have hone : taylorCoeff (fun _ : ℂ => (1:ℂ)) n = if n = 0 then 1 else 0 := by
      simpa only [pow_zero] using taylorCoeff_pow n 0
    rw [taylorCoeff_const_mul, taylorCoeff_add p1 p2, hone, taylorCoeff_shift hinner]
  have icoef (n : ℕ) : taylorCoeff (fun x => 2*ψ x + x^1 * ψ x^2) n
      = 2 * taylorCoeff ψ n + if 1 ≤ n then taylorCoeff (fun x => ψ x^2) (n-1) else 0 := by
    have p1 : AnalyticAt ℂ (fun x => 2*ψ x) 0 := analyticAt_const.mul hψ0a
    have p2 : AnalyticAt ℂ (fun x => x^1 * ψ x^2) 0 := (analyticAt_id.pow 1).mul (hψ0a.pow 2)
    have p3 : AnalyticAt ℂ (fun x => ψ x^2) 0 := hψ0a.pow 2
    rw [taylorCoeff_add p1 p2, taylorCoeff_const_mul, taylorCoeff_shift p3]
  have E (n : ℕ) : ∑ i ∈ range (n+1), taylorCoeff ψ i * taylorCoeff (fun x : ℂ => 1 + x*(2 + x)) (n-i)
      = taylorCoeff (fun x => (ρ:ℂ) * (1 + x^1 * (2*ψ x + x^1 * ψ x^2))) n := by
    rw [← taylorCoeff_mul hψ0a hden]
    exact taylorCoeff_congr heq n
  have ψ1 : taylorCoeff ψ 1 = ρ * (-2*(1-ρ)) := by
    have e := E 1
    rw [rcoef, icoef] at e
    simp [sum_range_succ, dcoef, ψ0] at e
    linear_combination e
  have ψ2 : taylorCoeff ψ 2 = ρ * ((1-ρ)*(3-5*ρ)) := by
    have e := E 2
    rw [rcoef, icoef] at e
    simp [sum_range_succ, dcoef, ψ0, ψ1] at e
    linear_combination e
  refine ⟨?_, ?_, fun x => ψ (k*x), fun x hx => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [disc, mem_ball_zero_iff, norm_mul, hck, one_mul]
    exact (diskSlit_facts h0 h1 (hrot hx)).2.1
  · intro x hx z hz hxz
    have hck0 : conj k ≠ 0 := norm_pos_iff.mp (by rw [hck]; exact one_pos)
    have hv := mul_left_cancel₀ hck0 hxz
    have ex := (diskSlit_facts h0 h1 (hrot hx)).2.2
    have ez := (diskSlit_facts h0 h1 (hrot hz)).2.2
    simp only [← hh] at ex ez
    rw [← hv] at ez
    set u := h (k*x) with hu
    have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hun : ‖u‖ < 1 := (diskSlit_facts h0 h1 (hrot hx)).2.1
    have h1u : 1 + u ≠ 0 := by
      intro e
      have : u = -1 := by linear_combination e
      rw [this, norm_neg, norm_one] at hun
      exact lt_irrefl _ hun
    have hx1 : ‖k*x‖ < 1 := by simpa [disc] using hrot hx
    have hz1 : ‖k*z‖ < 1 := by simpa [disc] using hrot hz
    have cross : (k*x) * (1+k*z)^2 = (k*z) * (1+k*x)^2 := by
      have e : (ρ:ℂ) * (1+u)^2 * ((k*x) * (1+k*z)^2) = (ρ:ℂ) * (1+u)^2 * ((k*z) * (1+k*x)^2) := by
        linear_combination (-(1+k*z)^2) * ex + (1+k*x)^2 * ez
      exact mul_left_cancel₀ (mul_ne_zero hρc (pow_ne_zero 2 h1u)) e
    have prod : (k*x - k*z) * (1 - (k*x)*(k*z)) = 0 := by linear_combination cross
    rcases mul_eq_zero.mp prod with e | e
    · exact mul_left_cancel₀ hk0 (sub_eq_zero.mp e)
    · have h2 := congrArg norm (sub_eq_zero.mp e)
      rw [norm_one, norm_mul] at h2
      have : ‖k*x‖ * ‖k*z‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hx1 hz1.le
      exact absurd h2 this.ne'
  · exact (hψa _ (hrot hx)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  · rw [hfac]
    linear_combination (x * ψ (k*x)) * hkk
  · simp only [mul_zero, ψ0]
  · rw [taylorCoeff_scale_arg, ψ1]
    ring
  · rw [taylorCoeff_scale_arg, ψ2]
    ring

/-- The parameters: five slit maps. -/
private theorem five_slits : ∃ (f : ℂ → ℂ) (r a b : ℂ), DiskJet f r a b ∧ r ≠ 0 ∧
    1 < (b - (1/2)*a^2).re ∧ 1 < (b - (3/4)*a^2).re := by
  have unit (p q : ℝ) (h : p^2 + q^2 = 1) : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    have e : ‖(⟨p, q⟩ : ℂ)‖^2 = 1 := by
      rw [← normSq_eq_norm_sq, normSq_mk]; linear_combination h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e
  have h1 := diskSlit_jet (ρ := 1/1000) (by norm_num) (by norm_num) (unit (-1) 0 (by norm_num))
  have h2 := diskSlit_jet (ρ := 5/12) (by norm_num) (by norm_num) (unit (-8/17) (-15/17) (by norm_num))
  have h3 := diskSlit_jet (ρ := 1/2) (by norm_num) (by norm_num) (unit (-9/41) (40/41) (by norm_num))
  have h4 := diskSlit_jet (ρ := 5/12) (by norm_num) (by norm_num) (unit (-25/313) (-312/313) (by norm_num))
  have h5 := diskSlit_jet (ρ := 2/3) (by norm_num) (by norm_num) (unit (-25/313) (312/313) (by norm_num))
  have H := (((h1.comp h2).comp h3).comp h4).comp h5
  refine ⟨_, _, _, _, H, ?_, ?_, ?_⟩
  · norm_num
  · simp only [pow_two, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im,
      one_re, one_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im]
    norm_num
  · simp only [pow_two, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im,
      one_re, one_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im]
    norm_num

/-- An analytic logarithm with value `0` at the origin. -/
private theorem analytic_log_disc {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u disc) (hne : ∀ t ∈ disc, u t ≠ 0)
    (h0 : u 0 = 1) : ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L disc ∧ L 0 = 0 ∧ (∀ t ∈ disc, exp (L t) = u t) ∧
      ∀ t ∈ disc, HasDerivAt L (deriv u t / u t) t := by
  have hq : DifferentiableOn ℂ (fun z => deriv u z / u z) disc :=
    hu.deriv.differentiableOn.div hu.differentiableOn hne
  obtain ⟨M, hM⟩ := DifferentiableOn.isExactOn_ball (c := (0:ℂ)) (r := 1) hq
  set L : ℂ → ℂ := fun z => M z - M 0 with hLdef
  have hL : ∀ z ∈ disc, HasDerivAt L (deriv u z / u z) z := fun z hz => (hM z hz).sub_const _
  have hL0 : L 0 = 0 := sub_self _
  have hLa : AnalyticOnNhd ℂ L disc :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  refine ⟨L, hLa, hL0, fun z hz => ?_, hL⟩
  have hP : ∀ z ∈ disc, HasDerivAt (fun x => u x * exp (-L x)) 0 z := by
    intro z hz
    have e := ((hu z hz).differentiableAt.hasDerivAt).mul ((hL z hz).neg.cexp)
    have hz0 := hne z hz
    refine e.congr_deriv ?_
    rw [Pi.neg_apply]
    field_simp
    ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
    (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hP x hx).deriv)
    hz zero_in_disc
  rw [h0, hL0, neg_zero, exp_zero, mul_one, exp_neg] at hconst
  rw [← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at hconst
  exact hconst.symm

/-- **Bazilevich.** The analogue of the conjecture for the coefficients of the map fails at every odd `n ≥ 3`. -/
theorem forward_conjecture_fails_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ g : ℂ → ℂ, Sigma g ∧ 2/((n:ℝ)+1) < ‖forwardCoeff g n‖ := by
  obtain ⟨j, hj⟩ := hodd
  set p := j+1 with hp
  have hp2 : 2 ≤ p := by omega
  have hp0 : p ≠ 0 := by omega
  have hnp : n+1 = p*2 := by omega
  have hpc : (p:ℂ) ≠ 0 := by exact_mod_cast hp0
  obtain ⟨f, r, a, b, H, hr, hlow, hhigh⟩ := five_slits
  obtain ⟨ψ, hψ, hfψ, ψ0, ψ1, ψ2⟩ := H.quot
  have hf0 : f 0 = 0 := by rw [hfψ, zero_mul]
  have hψne (x : ℂ) (hx : x ∈ disc) : ψ x ≠ 0 := by
    by_cases h0 : x = 0
    · rw [h0, ψ0]; exact hr
    intro h
    have : f x = f 0 := by rw [hfψ x, h, mul_zero, hf0]
    exact h0 (H.inj hx zero_in_disc this)
  set q : ℂ → ℂ := fun x => ψ x / r with hq
  have hqa : AnalyticOnNhd ℂ q disc := fun x hx => (hψ x hx).div_const
  have hqne (x : ℂ) (hx : x ∈ disc) : q x ≠ 0 := div_ne_zero (hψne x hx) hr
  have q0 : q 0 = 1 := by rw [hq]; simp only [ψ0, div_self hr]
  obtain ⟨L, hLa, hL0, hexp, hLd⟩ := analytic_log_disc hqa hqne q0
  set σ : ℂ → ℂ := fun x => exp (-(L x)/p) with hσ
  have hσa : AnalyticOnNhd ℂ σ disc := fun x hx => ((hLa x hx).neg.div_const).cexp
  have σ0 : σ 0 = 1 := by simp [hσ, hL0]
  have hσpow (x : ℂ) (hx : x ∈ disc) : σ x ^ p * q x = 1 := by
    simp only [hσ]
    rw [← exp_nat_mul, mul_div_cancel₀ _ hpc, ← hexp x hx, ← exp_add, neg_add_cancel, exp_zero]
  have hsq (t : ℂ) (ht : t ∈ disc) : t^p ∈ disc := by
    rw [disc, mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by simpa [disc] using ht) hp0
  set g : ℂ → ℂ := fun z => z * σ ((z⁻¹)^p) with hg
  have hinv (z : ℂ) (hz : z ∈ exterior) : z⁻¹ ∈ disc := by
    have h : 1 < ‖z‖ := hz
    rw [disc, mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ h
  have hz0 (z : ℂ) (hz : z ∈ exterior) : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  have hprof : profile g = fun t => σ (t^p) := by
    funext t
    by_cases h : t = 0
    · simp [h, zero_pow hp0, σ0]
    rw [profile, ite_eq_right h, hg]
    simp only [inv_inv]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have hgS : Sigma g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have h1 : AnalyticAt ℂ (fun y : ℂ => (y⁻¹)^p) z := (analyticAt_id.inv (hz0 z hz)).pow p
      exact analyticAt_id.mul ((hσa _ (hsq _ (hinv z hz))).comp_of_eq h1 rfl)
    · intro x hx y hy hxy
      have val (z : ℂ) (hz : z ∈ exterior) : g z ^ p * f ((z⁻¹)^p) = r := by
        have hm := hsq _ (hinv z hz)
        have h1 := hσpow _ hm
        have hq' : f ((z⁻¹)^p) = (z⁻¹)^p * (r * q ((z⁻¹)^p)) := by
          rw [hfψ, hq]
          simp only [mul_div_cancel₀ _ hr]
        have hzz : z^p * (z⁻¹)^p = 1 := by rw [← mul_pow, mul_inv_cancel₀ (hz0 z hz), one_pow]
        rw [hg, hq']
        simp only [mul_pow]
        linear_combination (r * (σ ((z⁻¹)^p) ^ p * q ((z⁻¹)^p))) * hzz + r * h1
      have hfeq : f ((x⁻¹)^p) = f ((y⁻¹)^p) := by
        have h1 := val x hx
        have h2 := val y hy
        rw [← hxy] at h2
        have hne : g x ^ p ≠ 0 := by
          intro e
          rw [e, zero_mul] at h1
          exact hr h1.symm
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      have hpow := H.inj (hsq _ (hinv x hx)) (hsq _ (hinv y hy)) hfeq
      simp only [hg] at hxy
      rw [hpow] at hxy
      exact mul_right_cancel₀ (exp_ne_zero _) hxy
    · intro t ht
      rw [hprof]
      exact (hσa _ (hsq t ht)).comp_of_eq (analyticAt_id.pow p) rfl
    · rw [hprof]
      have h1 : HasDerivAt (fun t : ℂ => t^p) 0 0 := by
        have h := hasDerivAt_pow p (0:ℂ)
        rwa [zero_pow (by omega : p-1 ≠ 0), mul_zero] at h
      have h2 := ((hσa 0 zero_in_disc).differentiableAt.hasDerivAt).comp_of_eq (0:ℂ) h1 (zero_pow hp0).symm
      simpa [Function.comp_def] using h2.deriv
  refine ⟨g, hgS, ?_⟩
  -- the second coefficient of the root
  have h00 := zero_in_disc
  have hσ0a : AnalyticAt ℂ σ 0 := hσa 0 h00
  have hq0a : AnalyticAt ℂ q 0 := hqa 0 h00
  have qc1 : taylorCoeff q 1 = a := by
    have e : q = fun x => r⁻¹ * ψ x := by funext x; rw [hq]; exact div_eq_inv_mul _ _
    rw [e, taylorCoeff_const_mul, ψ1, inv_mul_cancel_left₀ hr]
  have qc2 : taylorCoeff q 2 = b := by
    have e : q = fun x => r⁻¹ * ψ x := by funext x; rw [hq]; exact div_eq_inv_mul _ _
    rw [e, taylorCoeff_const_mul, ψ2, inv_mul_cancel_left₀ hr]
  have ode : (fun x => q x * deriv σ x) =ᶠ[𝓝 0] fun x => (-(1:ℂ)/p) * (deriv q x * σ x) := by
    filter_upwards [isOpen_ball.mem_nhds h00] with x hx
    have h : HasDerivAt σ (σ x * (-(deriv q x / q x)/p)) x := (((hLd x hx).neg).div_const (p:ℂ)).cexp
    rw [h.deriv]
    have := hqne x hx
    field_simp
  have dc (F : ℂ → ℂ) : taylorCoeff (deriv F) 0 = taylorCoeff F 1 ∧
      taylorCoeff (deriv F) 1 = 2 * taylorCoeff F 2 := by
    constructor
    · rw [taylorCoeff_deriv]; norm_num
    · rw [taylorCoeff_deriv]; norm_num
  have sc1 : taylorCoeff σ 1 = -a/p := by
    have e := taylorCoeff_congr ode 0
    rw [taylorCoeff_const_mul, taylorCoeff_zero, taylorCoeff_zero] at e
    have d1 : deriv σ 0 = taylorCoeff σ 1 := by rw [← taylorCoeff_zero (deriv σ), (dc σ).1]
    have d2 : deriv q 0 = a := by rw [← taylorCoeff_zero (deriv q), (dc q).1, qc1]
    rw [q0, one_mul, d1, d2, σ0, mul_one] at e
    rw [e]; ring
  have sc2 : taylorCoeff σ 2 = -(1/p) * (b - ((p:ℂ)+1)/(2*p) * a^2) := by
    have e := taylorCoeff_congr ode 1
    rw [taylorCoeff_const_mul, taylorCoeff_mul hq0a hσ0a.deriv, taylorCoeff_mul hq0a.deriv hσ0a] at e
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self] at e
    rw [(dc σ).1, (dc σ).2, (dc q).1, (dc q).2, taylorCoeff_zero q, taylorCoeff_zero σ, q0, σ0, qc1, qc2, sc1] at e
    field_simp at e ⊢
    linear_combination e
  have hb : forwardCoeff g n = taylorCoeff σ 2 := by
    rw [forwardCoeff, hprof, hnp, taylorCoeff_comp_pow hσ0a hp0, ite_eq_left (dvd_mul_right p 2),
      Nat.mul_div_cancel_left 2 (Nat.pos_of_ne_zero hp0)]
  -- the real part is larger than one
  set μ : ℝ := ((p:ℝ)+1)/(2*p) with hμ
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hμ1 : 1/2 ≤ μ := by rw [hμ, le_div_iff₀ (by positivity)]; linarith
  have hμ2 : μ ≤ 3/4 := by rw [hμ, div_le_iff₀ (by positivity)]; linarith
  have hμc : ((p:ℂ)+1)/(2*p) = (μ:ℂ) := by rw [hμ]; push_cast; ring
  have hre : 1 < (b - (μ:ℂ) * a^2).re := by
    have e (m : ℝ) : (b - (m:ℂ) * a^2).re = b.re - m * (a^2).re := by
      rw [sub_re, re_ofReal_mul]
    have e1 : (b - (1/2) * a^2).re = b.re - (1/2) * (a^2).re := by
      have := e (1/2); push_cast at this; exact this
    have e2 : (b - (3/4) * a^2).re = b.re - (3/4) * (a^2).re := by
      have := e (3/4); push_cast at this; exact this
    rw [e1] at hlow
    rw [e2] at hhigh
    rw [e]
    rcases le_total 0 ((a^2).re) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hμ2 h]
    · nlinarith [mul_le_mul_of_nonpos_right hμ1 h]
  have hnorm : 1 < ‖b - (μ:ℂ) * a^2‖ := lt_of_lt_of_le hre (re_le_norm _)
  have hnr : (n:ℝ)+1 = 2*p := by
    have : (n:ℝ)+1 = (p:ℝ)*2 := by exact_mod_cast hnp
    linarith
  rw [hb, sc2, hμc, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast, hnr,
    show (2:ℝ)/(2*p) = 1/p * 1 by field_simp]
  exact mul_lt_mul_of_pos_left hnorm (by positivity)

end Springer
