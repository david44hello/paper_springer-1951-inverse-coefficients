/-
An explicit map of the class with real coefficients attaining Kubota's 1974 bound `b_5 = 1/3 + 4/507`.
It is `g(z) = z σ(1/z)` where `σ(t)^2 = (1 + (6/13) t^2 + (6/13) t^4 + t^6)^(2/3) - (12/13) t^2`, `σ(0) = 1`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.KubotaFifth

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex MeasureTheory Metric Finset Polynomial
open scoped Real Topology Polynomial ComplexConjugate
namespace Springer

/-! ### Sharpness: explicit real-coefficient extremal map attaining `b_5 = 1/3 + 4/507` -/

namespace KubotaFifthMap

private def polyU (t : ℂ) : ℂ := 1 + (6 / 13) * t ^ 2 + (6 / 13) * t ^ 4 + t ^ 6
private def outer (w : ℂ) : ℂ := (w ^ 2 + 12 / 13) ^ 3
private def trig (z : ℂ) : ℂ := z ^ 3 + (6 / 13) * z + (6 / 13) * z⁻¹ + z⁻¹ ^ 3
private def level (z : ℂ) : ℂ := trig z ^ 2

private theorem norm_one_of_mean {s : ℂ} (hs : s ≠ 0) {a : ℝ} (ha : |a| ≤ 1)
    (h : (s + s⁻¹) / 2 = (a : ℂ)) : ‖s‖ = 1 := by
  have hq : s ^ 2 - 2 * (a : ℂ) * s + 1 = 0 := by rw [← h]; field_simp; ring
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hn : s.re * s.re + s.im * s.im = 1 := by
    have h0 : s.im * (s.re - a) = 0 := by linear_combination him / 2
    rcases mul_eq_zero.mp h0 with hi | hr
    · rw [hi] at hre ⊢
      have h1 : (s.re - a) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have h2 : s.re = a := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
      rw [h2] at hre ⊢; nlinarith
    · have h2 : s.re = a := sub_eq_zero.mp hr
      rw [h2] at hre ⊢; nlinarith
  rw [Complex.norm_def, Complex.normSq_apply, hn, Real.sqrt_one]

private theorem cubic_real {c : ℝ} (hc : |c| ≤ 1) {x : ℂ}
    (hx : 8 * x ^ 3 - (66 / 13) * x = c) : ∃ a : ℝ, x = a ∧ |a| ≤ 1 := by
  obtain ⟨hc0, hc1⟩ := abs_le.mp hc
  set f : ℝ → ℝ := fun a => 8 * a ^ 3 - (66 / 13) * a - c with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  have up (a b : ℝ) (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) : ∃ r ∈ Ioo a b, f r = 0 :=
    intermediate_value_Ioo hab hcont.continuousOn ⟨ha, hb⟩
  have down (a b : ℝ) (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) : ∃ r ∈ Ioo a b, f r = 0 :=
    intermediate_value_Ioo' hab hcont.continuousOn ⟨hb, ha⟩
  obtain ⟨r1, h1, e1⟩ := up (-1) (-1 / 2) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r2, h2, e2⟩ := down (-1 / 2) (1 / 2) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r3, h3, e3⟩ := up (1 / 2) 1 (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  set r : Fin 3 → ℝ := ![r1, r2, r3] with hr
  have hmono : StrictMono r := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have := h1.2; have := h2.1; have := h2.2; have := h3.1
    fin_cases i <;> simp [hr] <;> linarith
  have hroot (i : Fin 3) : f (r i) = 0 ∧ |r i| ≤ 1 := by
    have := h1.1; have := h1.2; have := h2.1; have := h2.2; have := h3.1; have := h3.2
    fin_cases i <;> refine ⟨by simpa [hr], abs_le.mpr ?_⟩ <;> simp [hr] <;> constructor <;> linarith
  by_contra hno
  have hinj : Injective (Fin.cons x (fun i => (r i : ℂ)) : Fin 4 → ℂ) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, Complex.ofReal_injective.comp hmono.injective⟩
    rintro ⟨i, hi⟩
    exact hno ⟨r i, hi.symm, (hroot i).2⟩
  set P : ℂ[X] := C 8 * X ^ 3 - C (66 / 13) * X - C (c : ℂ) with hP
  have ev (y : ℂ) : P.eval y = 8 * y ^ 3 - (66 / 13) * y - c := by simp [hP]
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun i => ?_) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, ev, hx, sub_self]
      · rw [Fin.cons_succ, ev]
        have h := congrArg (fun y : ℝ => (y : ℂ)) (hroot j).1
        simp only [hf] at h; push_cast at h; exact h
    · rw [Fintype.card_fin]
      have : P.natDegree ≤ 3 := by rw [hP]; compute_degree!
      omega
  have h := congrArg (fun p : ℂ[X] => p.coeff 3) hP0
  simp [hP, coeff_X_pow] at h

private theorem trig_ne {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) {c : ℝ} (hc : |c| ≤ 1) : trig s ≠ c := by
  intro h
  have e : trig s = 8 * ((s + s⁻¹) / 2) ^ 3 - (66 / 13) * ((s + s⁻¹) / 2) := by
    unfold trig; field_simp; ring
  obtain ⟨a, ha, ha1⟩ := cubic_real hc (e.symm.trans h)
  exact h1 (norm_one_of_mean hs ha1 ha)

private theorem polyU_ne {t : ℂ} (ht : t ∈ disc) : polyU t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, polyU]
  have htn : ‖t‖ < 1 := by simpa [disc] using ht
  intro h0
  have htr : trig t = 0 := by
    have e : t ^ 3 * trig t = polyU t := by unfold trig polyU; field_simp; ring
    rw [h0] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 ht0)
  exact trig_ne ht0 htn.ne (c := 0) (by norm_num) (by simpa using htr)

private theorem trig_sq_ne {z : ℂ} (hz : z ∈ exterior) :
    trig z ≠ 0 ∧ trig z ^ 2 ≠ (12 / 13 : ℂ) ^ 3 := by
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  constructor
  · exact trig_ne hz0 hz1.ne' (c := 0) (by norm_num)
  · intro h
    set k : ℝ := Real.sqrt ((12 / 13 : ℝ) ^ 3) with hk
    have hk0 : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k ^ 2 = (12 / 13 : ℝ) ^ 3 := Real.sq_sqrt (by norm_num)
    have hk1 : k ≤ 1 := by nlinarith
    have e : trig z ^ 2 = (k : ℂ) ^ 2 := by rw [h, ← Complex.ofReal_pow, hk2]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h' | h'
    · exact trig_ne hz0 hz1.ne' (c := k) (by rw [abs_of_nonneg hk0]; exact hk1) h'
    · exact trig_ne hz0 hz1.ne' (c := -k) (by rw [abs_neg, abs_of_nonneg hk0]; exact hk1) (by simpa using h')

private theorem trig_deriv_ne {z : ℂ} (hz : z ∈ exterior) :
    3 * z ^ 2 + (6 / 13 : ℂ) - (6 / 13 : ℂ) * z⁻¹ ^ 2 - 3 * z⁻¹ ^ 4 ≠ 0 := by
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  intro h
  have hfac : z * (3 * z ^ 2 + (6 / 13 : ℂ) - (6 / 13 : ℂ) * z⁻¹ ^ 2 - 3 * z⁻¹ ^ 4)
      = 3 * (z - z⁻¹) * (z ^ 2 + 15 / 13 + z⁻¹ ^ 2) := by field_simp [hz0]; ring
  rw [h, mul_zero] at hfac
  rcases mul_eq_zero.mp hfac.symm with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · norm_num at h3
    · have hz2 : z ^ 2 = 1 := by
        have : z = z⁻¹ := sub_eq_zero.mp h4
        calc z ^ 2 = z * z := sq z
          _ = z * z⁻¹ := by rw [← this]
          _ = 1 := mul_inv_cancel₀ hz0
      have hnorm : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, norm_one]
      nlinarith
  · have hmean : (z ^ 2 + (z ^ 2)⁻¹) / 2 = ((-15 / 26 : ℝ) : ℂ) := by
      have : z⁻¹ ^ 2 = (z ^ 2)⁻¹ := by rw [inv_pow]
      rw [← this]; push_cast; linear_combination (1 / 2 : ℂ) * h2
    have hn := norm_one_of_mean (pow_ne_zero 2 hz0) (by norm_num) hmean
    rw [norm_pow] at hn
    nlinarith

private theorem analytic_log_disc_real {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u disc)
    (hne : ∀ t ∈ disc, u t ≠ 0) (h0 : u 0 = 1) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L disc ∧ L 0 = 0 ∧ (∀ t ∈ disc, exp (L t) = u t) ∧
      ∀ t ∈ disc, HasDerivAt L (deriv u t / u t) t := by
  have hq : DifferentiableOn ℂ (fun z => deriv u z / u z) disc :=
    hu.deriv.differentiableOn.div hu.differentiableOn hne
  obtain ⟨M, hM⟩ := DifferentiableOn.isExactOn_ball (c := (0 : ℂ)) (r := 1) hq
  set L : ℂ → ℂ := fun z => M z - M 0 with hLdef
  have hL : ∀ z ∈ disc, HasDerivAt L (deriv u z / u z) z := fun z hz => (hM z hz).sub_const _
  have hL0 : L 0 = 0 := sub_self _
  have hLa : AnalyticOnNhd ℂ L disc :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  refine ⟨L, hLa, hL0, fun z hz => ?_, hL⟩
  have hP : ∀ z ∈ disc, HasDerivAt (fun x => u x * exp (-L x)) 0 z := fun z hz => by
    have e := ((hu z hz).differentiableAt.hasDerivAt).mul ((hL z hz).neg.cexp)
    have hz0 := hne z hz
    refine e.congr_deriv ?_; rw [Pi.neg_apply]; field_simp; ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hP x hx).deriv)
    hz (by simp [disc] : (0 : ℂ) ∈ disc)
  rw [h0, hL0, neg_zero, exp_zero, mul_one, exp_neg] at hconst
  rw [← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at hconst
  exact hconst.symm

private theorem outer_diff : Differentiable ℂ outer := by unfold outer; fun_prop

private theorem not_real_nhds (c : ℂ) (h : ∀ᶠ w in 𝓝 c, (outer w).im = 0) : False := by
  have han : AnalyticOnNhd ℂ outer univ := outer_diff.differentiableOn.analyticOnNhd isOpen_univ
  rcases (han c (mem_univ _)).eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have h1 : EqOn outer (fun _ => outer c) univ :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ c) hconst
    have h2 : outer 1 = outer 0 := (h1 (mem_univ _)).trans (h1 (mem_univ _)).symm
    norm_num [outer] at h2
  · have h1 : {y : ℂ | y.im = 0} ∈ 𝓝 (outer c) := hopen (mem_map.mpr h)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h1
    have h2 : outer c + (ε / 2 : ℝ) * I ∈ ball (outer c) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h3 : (outer c + (ε / 2 : ℝ) * I).im = 0 := hb h2
    have h4 : (outer c).im = 0 := hb (mem_ball_self hε)
    simp [h4] at h3; linarith

private theorem no_region {N : Set ℂ} (hb : Bornology.IsBounded N) (ho : IsOpen N) {c : ℂ} (hc : c ∈ N)
    (hf : ∀ w ∈ frontier N, (outer w).im = 0) : False := by
  have bound (k : ℂ) (hk : ∀ w ∈ frontier N, (k * outer w).re = 0) (w : ℂ) (hw : w ∈ N) :
      (k * outer w).re ≤ 0 := by
    have hd : DiffContOnCl ℂ (fun y => exp (k * outer y)) N :=
      ((outer_diff.const_mul k).cexp).diffContOnCl
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd (C := 1)
      (fun y hy => by rw [Complex.norm_exp, hk y hy, Real.exp_zero]) (subset_closure hw)
    rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
  refine not_real_nhds c (Filter.mem_of_superset (ho.mem_nhds hc) fun w hw => ?_)
  have h1 := bound I (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  have h2 := bound (-I) (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  simp [Complex.mul_re] at h1 h2
  show (outer w).im = 0
  linarith

private theorem level_circle {z : ℂ} (hz : ‖z‖ = 1) :
    (level z).im = 0 ∧ 0 ≤ (level z).re ∧ (level z).re ≤ 16 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hinv : z⁻¹ = conj z := Complex.inv_eq_conj hz
  have hreal_t : conj (trig z) = trig z := by
    unfold trig
    rw [hinv]
    simp only [map_add, map_mul, map_pow, map_div₀, map_ofNat, Complex.conj_conj]
    ring
  have htim : (trig z).im = 0 := Complex.conj_eq_iff_im.mp hreal_t
  have hteq : trig z = ((trig z).re : ℂ) := Complex.ext (by simp) (by simp [htim])
  have hn : ‖trig z‖ ≤ 4 := by
    unfold trig
    have c6 : ‖(6 / 13 : ℂ)‖ = 6 / 13 := by rw [norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]
    have h1 : ‖z ^ 3‖ = 1 := by rw [norm_pow, hz, one_pow]
    have h2 : ‖(6 / 13 : ℂ) * z‖ = 6 / 13 := by rw [norm_mul, c6, hz, mul_one]
    have h3 : ‖(6 / 13 : ℂ) * z⁻¹‖ = 6 / 13 := by rw [norm_mul, c6, norm_inv, hz, inv_one, mul_one]
    have h4 : ‖z⁻¹ ^ 3‖ = 1 := by rw [norm_pow, norm_inv, hz, inv_one, one_pow]
    have t1 := norm_add_le (z ^ 3 + (6 / 13 : ℂ) * z + (6 / 13 : ℂ) * z⁻¹) (z⁻¹ ^ 3)
    have t2 := norm_add_le (z ^ 3 + (6 / 13 : ℂ) * z) ((6 / 13 : ℂ) * z⁻¹)
    have t3 := norm_add_le (z ^ 3) ((6 / 13 : ℂ) * z)
    linarith
  have hle : level z = (((trig z).re ^ 2 : ℝ) : ℂ) := by
    unfold level
    conv_lhs => rw [hteq]
    push_cast; ring
  rw [hle]
  refine ⟨ofReal_im _, sq_nonneg _, ?_⟩
  rw [ofReal_re]
  have habs : |(trig z).re| ≤ 4 := (Complex.abs_re_le_norm _).trans hn
  have hsq : (trig z).re ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (trig z).re]
  exact hsq

private theorem level_large {z : ℂ} (hz : 4 ≤ ‖z‖) : ‖z‖ ≤ 4 * ‖level z‖ := by
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzi : ‖z⁻¹‖ ≤ 1 / 4 := by rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hz
  have ht : ‖z‖ ^ 3 / 2 ≤ ‖trig z‖ := by
    have e : trig z = z ^ 3 + ((6 / 13) * z + (6 / 13) * z⁻¹ + z⁻¹ ^ 3) := by unfold trig; ring
    have hrem : ‖(6 / 13) * z + (6 / 13) * z⁻¹ + z⁻¹ ^ 3‖ ≤ ‖z‖ ^ 3 / 2 := by
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_mul, norm_pow]
      have c6 : ‖(6 / 13 : ℂ)‖ = 6 / 13 := by rw [norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]
      have a3 : ‖z⁻¹‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg z⁻¹) hzi 3
      have h2' : 16 ≤ ‖z‖ ^ 2 := by nlinarith
      have h3 : 16 * ‖z‖ ≤ ‖z‖ ^ 3 := by nlinarith [show ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 by ring]
      rw [c6]; nlinarith
    have h2 := norm_sub_norm_le (z ^ 3) (-((6 / 13) * z + (6 / 13) * z⁻¹ + z⁻¹ ^ 3))
    rw [sub_neg_eq_add, norm_neg, ← e, norm_pow] at h2
    linarith
  have h6 : ‖z‖ ≤ ‖z‖ ^ 6 := le_self_pow₀ hz1 (by norm_num)
  have hsq : (‖z‖ ^ 3 / 2) ^ 2 ≤ ‖level z‖ := by
    unfold level; rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity) ht 2
  nlinarith

private theorem outer_large (w : ℂ) : ‖w‖ ≤ 4 + ‖outer w‖ := by
  rcases le_or_gt ‖w‖ 4 with h | h
  · linarith [norm_nonneg (outer w)]
  have h1 : ‖w‖ ^ 2 - 1 ≤ ‖w ^ 2 + 12 / 13‖ := by
    have := norm_sub_norm_le (w ^ 2) (-(12 / 13 : ℂ))
    rw [sub_neg_eq_add, norm_neg, norm_pow] at this
    have c12 : ‖(12 / 13 : ℂ)‖ = 12 / 13 := by norm_num
    rw [c12] at this; linarith
  have h2 : 1 ≤ ‖w ^ 2 + 12 / 13‖ := by nlinarith
  have h3 : ‖w ^ 2 + 12 / 13‖ ≤ ‖outer w‖ := by
    unfold outer; rw [norm_pow]; exact le_self_pow₀ h2 (by norm_num)
  nlinarith

private theorem conj_analytic_eq {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc)
    (hconj : ∀ t ∈ disc, f (conj t) = conj (f t)) (n : ℕ) : (taylorCoeff f n).im = 0 := by
  set g : ℂ → ℂ := fun t => conj (f (conj t))
  have h0m : (0 : ℂ) ∈ disc := by simp [disc]
  have hfeq : ∀ t ∈ disc, g t = f t := fun t ht => by
    simp only [g, hconj t ht, Complex.conj_conj]
  -- Compare Taylor series at small real radius via taylor_hasSum_disc
  have hreal_t : ∀ t : ℝ, |t| < 1 → (f (t : ℂ)).im = 0 := fun t ht => by
    have htm : (t : ℂ) ∈ disc := mem_disc_of_norm_lt (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
    have h := hconj (t : ℂ) htm
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hka : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) disc := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hind : ∀ k : ℕ, ∀ t : ℝ, |t| < 1 → (iteratedDeriv k f (t : ℂ)).im = 0 := by
    intro k
    induction k with
    | zero => intro t ht; simpa [iteratedDeriv_zero] using hreal_t t ht
    | succ k ih =>
      intro t ht
      have htm : (t : ℂ) ∈ disc := mem_disc_of_norm_lt (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
      have ha : AnalyticAt ℂ (iteratedDeriv k f) (t : ℂ) := hka k (t : ℂ) htm
      have hd : HasDerivAt (fun x : ℝ => iteratedDeriv k f (x : ℂ))
          (deriv (iteratedDeriv k f) (t : ℂ)) t := ha.differentiableAt.hasDerivAt.comp_ofReal
      have hdim : HasDerivAt (fun x : ℝ => (iteratedDeriv k f (x : ℂ)).im)
          (deriv (iteratedDeriv k f) (t : ℂ)).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
      have hzero : (fun x : ℝ => (iteratedDeriv k f (x : ℂ)).im) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have ho : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
        filter_upwards [ho.mem_nhds ht] with x hx
        exact ih x hx
      rw [iteratedDeriv_succ]
      exact hdim.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  have h0 := hind n 0 (by norm_num)
  rw [Complex.ofReal_zero] at h0
  rw [taylorCoeff, div_eq_mul_inv, mul_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul, h0, mul_zero]

private theorem exists_extremal :
    ∃ g : ℂ → ℂ, Sigma g ∧ (∀ n, (forwardCoeff g n).im = 0) ∧
      forwardCoeff g 1 = -4 / 13 ∧ forwardCoeff g 2 = 0 ∧
      forwardCoeff g 3 = 16 / 169 ∧ forwardCoeff g 4 = 0 ∧
      forwardCoeff g 5 = 173 / 507 := by
  have h0m : (0 : ℂ) ∈ disc := by simp [disc]
  have hUa : AnalyticOnNhd ℂ polyU disc := fun t _ => by
    unfold polyU; fun_prop
  have hU0 : polyU 0 = 1 := by simp [polyU]
  obtain ⟨L, hLa, hL0, hLexp, hLd⟩ := analytic_log_disc_real hUa (fun t ht => polyU_ne ht) hU0
  -- H(t) = exp((2/3) * L(t)), so H(t)^3 = polyU(t)^2 and H(0) = 1
  set H : ℂ → ℂ := fun t => exp ((2 / 3 : ℂ) * L t) with hHdef
  have hHa : AnalyticOnNhd ℂ H disc := fun t ht => (analyticAt_const.mul (hLa t ht)).cexp
  have hH0 : H 0 = 1 := by simp [hHdef, hL0]
  have hHcube : ∀ t ∈ disc, H t ^ 3 = polyU t ^ 2 := fun t ht => by
    simp only [hHdef]
    rw [← Complex.exp_nat_mul]
    have e : (3 : ℕ) * ((2 / 3 : ℂ) * L t) = (2 : ℕ) * L t := by push_cast; ring
    rw [e, Complex.exp_nat_mul, hLexp t ht]
  -- Q(t) = H(t) - (12/13) * t^2 never vanishes on disc
  set Q : ℂ → ℂ := fun t => H t - (12 / 13 : ℂ) * t ^ 2 with hQdef
  have hQa : AnalyticOnNhd ℂ Q disc := fun t ht =>
    (hHa t ht).sub (analyticAt_const.mul (analyticAt_id.pow 2))
  have hQ0 : Q 0 = 1 := by simp [hQdef, hH0]
  have hQne : ∀ t ∈ disc, Q t ≠ 0 := by
    intro t ht h0
    by_cases ht0 : t = 0
    · rw [ht0, hQ0] at h0; exact one_ne_zero h0
    have htn : ‖t‖ < 1 := by simpa [disc] using ht
    have hz : t⁻¹ ∈ exterior := by
      change 1 < ‖t⁻¹‖; rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr ht0)]; exact htn
    have hHt : H t = (12 / 13 : ℂ) * t ^ 2 := sub_eq_zero.mp h0
    have hcube := hHcube t ht
    rw [hHt] at hcube
    have htr : polyU t = t ^ 3 * trig t⁻¹ := by
      unfold polyU trig; rw [inv_inv]; field_simp [ht0]
    rw [htr] at hcube
    have hsq : trig t⁻¹ ^ 2 = (12 / 13 : ℂ) ^ 3 := by
      have ht6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht0
      have e : t ^ 6 * trig t⁻¹ ^ 2 = t ^ 6 * (12 / 13 : ℂ) ^ 3 := by
        linear_combination -hcube
      exact mul_left_cancel₀ ht6 e
    exact (trig_sq_ne hz).2 hsq
  obtain ⟨σ, hσa, hσ0, hσsq⟩ := analytic_sqrt_disc hQa hQne hQ0
  -- Real symmetry: L(conj t) = conj(L t), H(conj t) = conj(H t), Q(conj t) = conj(Q t), σ(conj t) = conj(σ t)
  have hUconj : ∀ t ∈ disc, polyU (conj t) = conj (polyU t) := fun t _ => by
    unfold polyU; simp only [map_add, map_mul, map_pow, map_one, map_div₀, map_ofNat]
  have hHconj : ∀ t ∈ disc, H (conj t) = conj (H t) := by
    set R : ℂ → ℂ := fun t => H t / conj (H (conj t))
    have hc_disc : ∀ t ∈ disc, conj t ∈ disc := fun t ht => by
      simpa [disc, Complex.norm_conj] using ht
    have hHne : ∀ t ∈ disc, H t ≠ 0 := fun t _ => exp_ne_zero _
    have h1 : ∀ t ∈ disc, (H (conj t) / conj (H t)) ^ 3 = 1 := fun t ht => by
      rw [div_pow, hHcube (conj t) (hc_disc t ht), ← map_pow, hHcube t ht, map_pow, ← hUconj t ht]
      exact div_self (pow_ne_zero 2 (polyU_ne (hc_disc t ht)))
    have hcont : ContinuousOn (fun t => H (conj t) / conj (H t)) disc :=
      (hHa.continuousOn.comp Complex.continuous_conj.continuousOn (fun t ht => hc_disc t ht)).div
        (Complex.continuous_conj.comp_continuousOn hHa.continuousOn) (fun t ht => by simp [hHne t ht])
    have hval0 : H (conj 0) / conj (H 0) = 1 := by simp [hH0]
    have hpre : IsPreconnected (disc : Set ℂ) := (convex_ball (0 : ℂ) 1).isPreconnected
    -- Since (H(conj t) / conj(H t))^3 = 1 continuously on connected disc with value 1 at 0, it equals 1 everywhere
    have hfin : ∀ t ∈ disc, H (conj t) / conj (H t) = 1 := by
      set F : ℂ → ℂ := fun t => H (conj t) / conj (H t)
      have hopen : IsOpen {t ∈ disc | F t = 1} := by
        have hsep : ∀ w : ℂ, w ^ 3 = 1 → w ≠ 1 → 1 < ‖w - 1‖ := by
          intro w hw hne
          have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
          have hq : w ^ 2 + w + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
          have hre : w.re = -1 / 2 := by
            have e : (w + 1 / 2) ^ 2 = -3 / 4 := by linear_combination hq
            have hi := congrArg Complex.im e
            have hr := congrArg Complex.re e
            simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
            have h0 : w.im * (2 * w.re + 1) = 0 := by linarith
            rcases mul_eq_zero.mp h0 with hwi | hwr
            · rw [hwi] at hr; nlinarith
            · linarith
          have h1 : 3 / 2 ≤ ‖w - 1‖ := by
            have := Complex.abs_re_le_norm (w - 1)
            rw [Complex.sub_re, Complex.one_re, hre] at this
            rw [abs_of_nonpos (by norm_num)] at this; linarith
          linarith
        rw [isOpen_iff_mem_nhds]
        rintro t ⟨ht, hFt⟩
        have hnh : ∀ᶠ s in 𝓝 t, s ∈ disc ∧ ‖F s - 1‖ < 1 := by
          refine Filter.Eventually.and (isOpen_ball.mem_nhds ht) ?_
          have hca : ContinuousAt (fun s => ‖F s - 1‖) t :=
            ((hcont.continuousAt (isOpen_ball.mem_nhds ht)).sub continuousAt_const).norm
          exact hca.eventually (gt_mem_nhds (by simp [hFt]))
        refine hnh.mono fun s ⟨hsd, hs1⟩ => ⟨hsd, ?_⟩
        by_contra hne
        linarith [hsep (F s) (h1 s hsd) hne]
      have hopen2 : IsOpen {t ∈ disc | F t ≠ 1} := by
        rw [isOpen_iff_mem_nhds]
        rintro t ⟨ht, hFt⟩
        exact Filter.Eventually.and (isOpen_ball.mem_nhds ht)
          ((hcont.continuousAt (isOpen_ball.mem_nhds ht)).eventually_ne hFt)
      have hcov : disc ⊆ {t ∈ disc | F t = 1} ∪ {t ∈ disc | F t ≠ 1} := fun t ht => by
        by_cases h : F t = 1 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
      have hdisj : Disjoint {t ∈ disc | F t = 1} {t ∈ disc | F t ≠ 1} := by
        rw [Set.disjoint_left]; intro t h1' h2'; exact h2'.2 h1'.2
      have hne1 : (disc ∩ {t ∈ disc | F t = 1}).Nonempty := ⟨0, h0m, h0m, hval0⟩
      have hemp : (disc ∩ {t ∈ disc | F t ≠ 1}) = ∅ := by
        by_contra hne2
        obtain ⟨x, hx⟩ := hpre _ _ hopen hopen2 hcov hne1 (Set.nonempty_iff_ne_empty.mpr hne2)
        exact hdisj.le_bot hx.2
      intro t ht
      by_contra hne
      have : t ∈ disc ∩ {t ∈ disc | F t ≠ 1} := ⟨ht, ht, hne⟩
      rw [hemp] at this; exact this
    intro t ht
    exact (div_eq_one_iff_eq (by simp [hHne t ht])).mp (hfin t ht)
  have hQconj : ∀ t ∈ disc, Q (conj t) = conj (Q t) := fun t ht => by
    simp only [hQdef, hHconj t ht, map_sub, map_mul, map_pow, map_div₀, map_ofNat]
  have hσconj : ∀ t ∈ disc, σ (conj t) = conj (σ t) := by
    have hc_disc : ∀ t ∈ disc, conj t ∈ disc := fun t ht => by simpa [disc, Complex.norm_conj] using ht
    have hσne : ∀ t ∈ disc, σ t ≠ 0 := fun t ht h0 => by
      have := hσsq t ht; rw [h0, zero_pow two_ne_zero] at this; exact hQne t ht this.symm
    set F : ℂ → ℂ := fun t => σ (conj t) / conj (σ t)
    have hsq1 : ∀ t ∈ disc, F t ^ 2 = 1 := fun t ht => by
      simp only [F, div_pow, hσsq (conj t) (hc_disc t ht), ← map_pow, hσsq t ht, hQconj t ht]
      exact div_self (by simp [hQne t ht])
    have hcont : ContinuousOn F disc :=
      (hσa.continuousOn.comp Complex.continuous_conj.continuousOn (fun t ht => hc_disc t ht)).div
        (Complex.continuous_conj.comp_continuousOn hσa.continuousOn) (fun t ht => by simp [hσne t ht])
    have hval0 : F 0 = 1 := by simp [F, hσ0]
    have hopen : IsOpen {t ∈ disc | F t = 1} := by
      rw [isOpen_iff_mem_nhds]
      rintro t ⟨ht, hFt⟩
      have hnh : ∀ᶠ s in 𝓝 t, s ∈ disc ∧ ‖F s - 1‖ < 1 :=
        Filter.Eventually.and (isOpen_ball.mem_nhds ht)
          ((((hcont.continuousAt (isOpen_ball.mem_nhds ht)).sub continuousAt_const).norm).eventually
            (gt_mem_nhds (by simp [hFt])))
      refine hnh.mono fun s ⟨hsd, hs1⟩ => ⟨hsd, ?_⟩
      rcases sq_eq_one_iff.mp (hsq1 s hsd) with h | h
      · exact h
      · rw [h] at hs1; norm_num at hs1
    have hopen2 : IsOpen {t ∈ disc | F t ≠ 1} := by
      rw [isOpen_iff_mem_nhds]
      rintro t ⟨ht, hFt⟩
      exact Filter.Eventually.and (isOpen_ball.mem_nhds ht)
        ((hcont.continuousAt (isOpen_ball.mem_nhds ht)).eventually_ne hFt)
    have hcov : disc ⊆ {t ∈ disc | F t = 1} ∪ {t ∈ disc | F t ≠ 1} := fun t ht => by
      by_cases h : F t = 1 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
    have hdisj : Disjoint {t ∈ disc | F t = 1} {t ∈ disc | F t ≠ 1} := by
      rw [Set.disjoint_left]; intro t h1' h2'; exact h2'.2 h1'.2
    have hemp : disc ∩ {t ∈ disc | F t ≠ 1} = ∅ := by
      by_contra hne2
      obtain ⟨x, hx⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ hopen hopen2 hcov
        ⟨0, h0m, h0m, hval0⟩ (Set.nonempty_iff_ne_empty.mpr hne2)
      exact hdisj.le_bot hx.2
    intro t ht
    have hF1 : F t = 1 := by
      by_contra hne
      have : t ∈ disc ∩ {t ∈ disc | F t ≠ 1} := ⟨ht, ht, hne⟩
      rw [hemp] at this; exact this
    exact (div_eq_one_iff_eq (by simp [hσne t ht])).mp hF1
  -- Define g(z) = z * σ(z⁻¹)
  set g : ℂ → ℂ := fun z => z * σ z⁻¹ with hgdef
  have hinvm {z : ℂ} (hz : z ∈ exterior) : z⁻¹ ∈ disc :=
    mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have hne {z : ℂ} (hz : z ∈ exterior) : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hgan : AnalyticOnNhd ℂ g exterior := fun z hz =>
    analyticAt_id.mul ((hσa _ (hinvm hz)).comp (analyticAt_id.inv (hne hz)))
  have hprof : profile g = σ := by
    funext t
    by_cases ht0 : t = 0
    · simp [ht0, hσ0]
    · rw [profile_of_ne ht0]
      simp only [hgdef, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  have houter {z : ℂ} (hz : z ∈ exterior) : outer (g z) = level z := by
    have hz0 := hne hz
    have ht := hinvm hz
    have hsq := hσsq z⁻¹ ht
    have hcube := hHcube z⁻¹ ht
    have hg2 : g z ^ 2 + 12 / 13 = z ^ 2 * H z⁻¹ := by
      simp only [hgdef, mul_pow, hsq, hQdef]; field_simp [hz0]; ring
    have htr : z ^ 3 * polyU z⁻¹ = trig z := by
      unfold polyU trig; field_simp [hz0]
    unfold outer level
    rw [hg2, mul_pow, hcube]
    calc (z ^ 2) ^ 3 * polyU z⁻¹ ^ 2 = (z ^ 3 * polyU z⁻¹) ^ 2 := by ring
      _ = trig z ^ 2 := by rw [htr]
  have hgd {z : ℂ} (hz : z ∈ exterior) : ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt g d z := by
    have hz0 := hne hz
    have hs : HasStrictDerivAt g (deriv g z) z := (hgan z hz).hasStrictDerivAt
    refine ⟨deriv g z, ?_, hs⟩
    intro h0
    have hd_out : HasDerivAt (fun y => outer (g y)) (6 * g z * (g z ^ 2 + 12 / 13) ^ 2 * deriv g z) z := by
      have ho : HasDerivAt outer (6 * g z * (g z ^ 2 + 12 / 13) ^ 2) (g z) := by
        unfold outer
        have h1 := ((hasDerivAt_pow 2 (g z)).add_const (12 / 13 : ℂ)).pow 3
        refine h1.congr_deriv ?_; ring
      exact ho.comp z (hgan z hz).differentiableAt.hasDerivAt
    have hd_lev : HasDerivAt level (2 * trig z * (3 * z ^ 2 + (6 / 13 : ℂ) - (6 / 13 : ℂ) * z⁻¹ ^ 2 - 3 * z⁻¹ ^ 4)) z := by
      have ht : HasDerivAt trig (3 * z ^ 2 + (6 / 13 : ℂ) - (6 / 13 : ℂ) * z⁻¹ ^ 2 - 3 * z⁻¹ ^ 4) z := by
        unfold trig
        have d1 := hasDerivAt_pow 3 z
        have d2 := (hasDerivAt_id z).const_mul (6 / 13 : ℂ)
        have d3 := (hasDerivAt_inv hz0).const_mul (6 / 13 : ℂ)
        have d4 := (hasDerivAt_inv hz0).pow 3
        refine (((d1.add d2).add d3).add d4).congr_deriv ?_
        rw [inv_pow, inv_pow]
        field_simp [hz0]
        ring
      unfold level
      refine (ht.pow 2).congr_deriv ?_; ring
    have heq : (fun y => outer (g y)) =ᶠ[𝓝 z] level :=
      Filter.eventuallyEq_of_mem (isOpen_exterior.mem_nhds hz) fun y hy => houter hy
    have huniq := hd_out.unique (hd_lev.congr_of_eventuallyEq heq)
    rw [h0, mul_zero] at huniq
    have hmul0 : trig z * (3 * z ^ 2 + (6 / 13 : ℂ) - (6 / 13 : ℂ) * z⁻¹ ^ 2 - 3 * z⁻¹ ^ 4) = 0 := by
      linear_combination -(1 / 2 : ℂ) * huniq
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact (trig_sq_ne hz).1 h1
    · exact trig_deriv_ne hz h2
  -- Univalence via maximum principle and persistence (same pattern as KubotaMap)
  have persist (a b w : ℂ) (ha : a ∈ exterior) (hb : b ∈ exterior) (hab : a ≠ b)
      (hga : g a = w) (hgb : g b = w) :
      ∀ᶠ y in 𝓝 w, ∃ a' ∈ exterior, ∃ b' ∈ exterior, a' ≠ b' ∧ g a' = y ∧ g b' = y := by
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    have key (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) (W : Set ℂ) (hW : IsOpen W) (hcW : c ∈ W) :
        g '' (W ∩ exterior) ∈ 𝓝 w := by
      obtain ⟨d, hd0, hd⟩ := hgd hc
      rw [← hgc', ← hd.map_nhds_eq hd0]
      exact image_mem_map ((hW.inter isOpen_exterior).mem_nhds ⟨hcW, hc⟩)
    filter_upwards [key a ha hga U hU haU, key b hb hgb V hV hbV] with y h1 h2
    obtain ⟨a', ha', e1⟩ := h1
    obtain ⟨b', hb', e2⟩ := h2
    exact ⟨a', ha'.2, b', hb'.2, fun e => hUV.le_bot ⟨ha'.1, e ▸ hb'.1⟩, e1, e2⟩
  set K : Set ℂ := {w | (outer w).im = 0 ∧ 0 ≤ (outer w).re ∧ (outer w).re ≤ 16} with hK
  have hoc : Continuous outer := outer_diff.continuous
  have hKc : IsClosed K :=
    (isClosed_eq (Complex.continuous_im.comp hoc) continuous_const).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp hoc)).inter
        (isClosed_le (Complex.continuous_re.comp hoc) continuous_const))
  set T : Set ℂ := {w | w ∉ K ∧ ∃ a ∈ exterior, ∃ b ∈ exterior, a ≠ b ∧ g a = w ∧ g b = w} with hT
  have hTopen : IsOpen T :=
    isOpen_iff_mem_nhds.mpr fun w ⟨hwK, a, ha, b, hb, hab, hga, hgb⟩ =>
      Filter.Eventually.and (hKc.isOpen_compl.mem_nhds hwK) (persist a b w ha hb hab hga hgb)
  have hTclosed (w : ℂ) (hw : w ∈ closure T) (hwK : w ∉ K) : w ∈ T := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
    choose huK a ha b hb hab hga hgb using hu
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ (hoc.continuousAt.tendsto.comp hlim)).exists_norm_le
    have hbd (c : ℕ → ℂ) (hc : ∀ n, c n ∈ exterior) (hgc' : ∀ n, g (c n) = u n) (n : ℕ) :
        c n ∈ closedBall (0 : ℂ) (4 + 4 * M) := by
      have hMn : ‖outer (u n)‖ ≤ M := hM _ ⟨n, rfl⟩
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hMn
      rw [mem_closedBall_zero_iff]
      rcases le_or_gt ‖c n‖ 4 with h | h
      · linarith
      have h1 := level_large h.le
      rw [← houter (hc n), hgc' n] at h1
      linarith
    obtain ⟨q, _, φ, hφ, hq⟩ := ((isCompact_closedBall (0 : ℂ) (4 + 4 * M)).prod
      (isCompact_closedBall (0 : ℂ) (4 + 4 * M))).tendsto_subseq
      (x := fun n => (a n, b n)) (fun n => ⟨hbd a ha hga n, hbd b hb hgb n⟩)
    have hlimφ : Tendsto (u ∘ φ) atTop (𝓝 w) := hlim.comp hφ.tendsto_atTop
    have inside (c : ℕ → ℂ) (hc : ∀ n, c n ∈ exterior) (hgc' : ∀ n, g (c n) = u n) (c0 : ℂ)
        (hc0 : Tendsto (fun n => c (φ n)) atTop (𝓝 c0)) : c0 ∈ exterior ∧ g c0 = w := by
      have h1 : 1 ≤ ‖c0‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hc0.norm fun n => (hc (φ n)).le
      have hext : c0 ∈ exterior := by
        refine lt_of_le_of_ne h1 fun heq => hwK ?_
        have hc00 : c0 ≠ 0 := by rintro rfl; simp at heq
        have hlc : ContinuousAt level c0 := by
          have ht : ContinuousAt trig c0 := by
            unfold trig
            exact (((continuousAt_id.pow 3).add (continuousAt_const.mul continuousAt_id)).add
              (continuousAt_const.mul (continuousAt_inv₀ hc00))).add ((continuousAt_inv₀ hc00).pow 3)
          exact ht.pow 2
        have h4 : Tendsto (fun n => level (c (φ n))) atTop (𝓝 (outer w)) :=
          (hoc.continuousAt.tendsto.comp hlimφ).congr fun n => by
            simp only [comp_apply]; rw [← hgc' (φ n), houter (hc (φ n))]
        have h5 : outer w = level c0 := tendsto_nhds_unique h4 (hlc.tendsto.comp hc0)
        show (outer w).im = 0 ∧ 0 ≤ (outer w).re ∧ (outer w).re ≤ 16
        rw [h5]; exact level_circle heq.symm
      exact ⟨hext, tendsto_nhds_unique ((hgan c0 hext).continuousAt.tendsto.comp hc0 |>.congr fun n => hgc' (φ n)) hlimφ⟩
    have hq1 : Tendsto (fun n => a (φ n)) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have hq2 : Tendsto (fun n => b (φ n)) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨ha0, hga0⟩ := inside a ha hga q.1 hq1
    obtain ⟨hb0, hgb0⟩ := inside b hb hgb q.2 hq2
    refine ⟨hwK, q.1, ha0, q.2, hb0, ?_, hga0, hgb0⟩
    intro heq
    obtain ⟨d, hd0, hd⟩ := hgd ha0
    have hf := hd.hasStrictFDerivAt_equiv hd0
    set Φ := hf.toOpenPartialHomeomorph g with hΦ
    have hsrc : Φ.source ∈ 𝓝 q.1 := Φ.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source
    rw [← heq] at hq2
    obtain ⟨n, h1, h2⟩ := ((hq1.eventually hsrc).and (hq2.eventually hsrc)).exists
    have hco : (Φ : ℂ → ℂ) = g := hf.toOpenPartialHomeomorph_coe
    refine hab (φ n) (Φ.injOn h1 h2 ?_)
    rw [hco, hga, hgb]
  have hTbd : Bornology.IsBounded T := by
    -- g is injective near infinity: g(z) = z + dslope σ 0 z⁻¹
    have h0d : disc ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0m
    have hdsl : AnalyticOnNhd ℂ (dslope σ 0) disc :=
      ((Complex.differentiableOn_dslope h0d).mpr hσa.differentiableOn).analyticOnNhd isOpen_ball
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
      (hdsl.deriv.continuousOn.mono fun s hs => mem_disc_of_norm_lt (by linarith [mem_closedBall_zero_iff.mp hs]))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self (by norm_num)))
    set R : ℝ := max 2 (2 * C + 2) with hR
    have hR2 : 2 ≤ R := le_max_left _ _
    have hinj : ∀ a b : ℂ, R < ‖a‖ → R < ‖b‖ → g a = g b → a = b := by
      intro a b ha hb heq
      by_contra hab
      have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
      have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith)
      have hai : a⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_inv, one_div]; exact inv_anti₀ two_pos (by linarith)
      have hbi : b⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_inv, one_div]; exact inv_anti₀ two_pos (by linarith)
      have hconv : Convex ℝ (closedBall (0 : ℂ) (1 / 2)) := convex_closedBall 0 (1 / 2)
      have hdiff : ∀ s ∈ closedBall (0 : ℂ) (1 / 2), HasDerivWithinAt (dslope σ 0) (deriv (dslope σ 0) s)
          (closedBall (0 : ℂ) (1 / 2)) s := fun s hs =>
        (hdsl s (mem_disc_of_norm_lt (by linarith [mem_closedBall_zero_iff.mp hs]))).differentiableAt.hasDerivAt.hasDerivWithinAt
      have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hC hbi hai
      have hga : g a = a + dslope σ 0 a⁻¹ := by
        rw [hgdef, dslope_of_ne _ (inv_ne_zero ha0), slope_def_field, hσ0, sub_zero]; field_simp [ha0]; ring
      have hgb : g b = b + dslope σ 0 b⁻¹ := by
        rw [hgdef, dslope_of_ne _ (inv_ne_zero hb0), slope_def_field, hσ0, sub_zero]; field_simp [hb0]; ring
      have hsub : a - b = -(dslope σ 0 a⁻¹ - dslope σ 0 b⁻¹) := by linear_combination hgb - hga + heq
      have hinv_sub : ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
        have e : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha0, hb0]
        rw [e, norm_div, norm_mul, norm_sub_rev]
      have hnorm : ‖a - b‖ ≤ C * (‖a - b‖ / (‖a‖ * ‖b‖)) := by
        calc ‖a - b‖ = ‖dslope σ 0 a⁻¹ - dslope σ 0 b⁻¹‖ := by rw [hsub, norm_neg]
          _ ≤ C * ‖a⁻¹ - b⁻¹‖ := hlip
          _ = C * (‖a - b‖ / (‖a‖ * ‖b‖)) := by rw [hinv_sub]
      have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hprod : R * R < ‖a‖ * ‖b‖ := mul_lt_mul ha hb.le (by linarith) (by linarith)
      have hR1 : C < R * R := by
        have : 2 * C + 2 ≤ R := le_max_right _ _
        nlinarith
      have hlt' : C * (‖a - b‖ / (‖a‖ * ‖b‖)) < ‖a - b‖ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have h1 := mul_lt_mul_of_pos_right (hR1.trans hprod) hpos
        linarith
      linarith
    -- Compact annulus 1 ≤ ‖z‖ ≤ R has bounded level
    have hKc0 : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun z hz => mem_closedBall_zero_iff.mpr hz.2
    have hlc : ContinuousOn level {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
      have ht : ContinuousOn trig {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
        have hnz : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}, z ≠ 0 := fun z hz =>
          norm_pos_iff.mp (by linarith [hz.1])
        unfold trig
        exact (((continuousOn_id.pow 3).add (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.inv₀ hnz))).add ((continuousOn_id.inv₀ hnz).pow 3)
      exact ht.pow 2
    obtain ⟨M, hM⟩ := hKc0.exists_bound_of_continuousOn hlc
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨4 + max M 0, fun w ⟨_, a, ha, b, hb, hab, hga, hgb⟩ => ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra hbig
    push Not at hbig
    have far (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) : R < ‖c‖ := by
      by_contra hle; push Not at hle
      have h1 := hM c ⟨(show 1 < ‖c‖ from hc).le, hle⟩
      rw [← houter hc, hgc'] at h1
      linarith [outer_large w, le_max_left M 0]
    exact hab (hinj a b (far a ha hga) (far b hb hgb) (hga.trans hgb.symm))
  have hTempty : ∀ w, w ∉ T := fun w hw =>
    no_region hTbd hTopen hw fun y hy => by
      rw [hTopen.frontier_eq] at hy
      by_cases hyK : y ∈ K
      · exact hyK.1
      · exact absurd (hTclosed y hy.1 hyK) hy.2
  have huniv : InjOn g exterior := fun a ha b hb hab => by
    by_contra hne'
    have h1 := persist a b (g a) ha hb hne' rfl hab.symm
    refine not_real_nhds (g a) (h1.mono fun y hy => ?_)
    by_cases hyK : y ∈ K
    · exact hyK.1
    · exact absurd ⟨hyK, hy⟩ (hTempty y)
  -- Compute exact Taylor coefficients of σ up to degree 6
  have hHa0 : AnalyticAt ℂ H 0 := hHa 0 h0m
  have hσa0 : AnalyticAt ℂ σ 0 := hσa 0 h0m
  have hU2c (k : ℕ) : taylorCoeff (fun t => polyU t ^ 2) k =
      ((C 1 + C (12 / 13) * X ^ 2 + C (192 / 169) * X ^ 4 + C (410 / 169) * X ^ 6
        + C (192 / 169) * X ^ 8 + C (12 / 13) * X ^ 10 + X ^ 12 : ℂ[X]).coeff k) := by
    have e : (fun t => polyU t ^ 2) = fun t =>
        (C 1 + C (12 / 13) * X ^ 2 + C (192 / 169) * X ^ 4 + C (410 / 169) * X ^ 6
          + C (192 / 169) * X ^ 8 + C (12 / 13) * X ^ 10 + X ^ 12 : ℂ[X]).eval t := by
      funext t; unfold polyU
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    rw [e, taylorCoeff_polynomial]
  have cubec (k : ℕ) :
      ∑ i ∈ range (k + 1), (∑ j ∈ range (i + 1), taylorCoeff H j * taylorCoeff H (i - j)) * taylorCoeff H (k - i)
      = taylorCoeff (fun t => polyU t ^ 2) k := by
    have a2 : AnalyticAt ℂ (fun t => H t * H t) 0 := hHa0.mul hHa0
    have hmul : taylorCoeff (fun t => H t * H t * H t) k =
        ∑ i ∈ range (k + 1), (∑ j ∈ range (i + 1), taylorCoeff H j * taylorCoeff H (i - j)) * taylorCoeff H (k - i) := by
      rw [taylorCoeff_mul a2 hHa0]
      refine sum_congr rfl fun i _ => ?_
      rw [taylorCoeff_mul hHa0 hHa0]
    rw [← hmul]
    refine taylorCoeff_congr ?_ k
    filter_upwards [isOpen_ball.mem_nhds h0m] with t ht
    rw [← hHcube t ht]; ring
  have H0c : taylorCoeff H 0 = 1 := by rw [taylorCoeff_zero, hH0]
  have H1c : taylorCoeff H 1 = 0 := by
    have e := cubec 1; rw [hU2c] at e
    simp [sum_range_succ, H0c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have H2c : taylorCoeff H 2 = 4 / 13 := by
    have e := cubec 2; rw [hU2c] at e
    simp [sum_range_succ, H0c, H1c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have H3c : taylorCoeff H 3 = 0 := by
    have e := cubec 3; rw [hU2c] at e
    simp [sum_range_succ, H0c, H1c, H2c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have H4c : taylorCoeff H 4 = 48 / 169 := by
    have e := cubec 4; rw [hU2c] at e
    simp [sum_range_succ, H0c, H1c, H2c, H3c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have H5c : taylorCoeff H 5 = 0 := by
    have e := cubec 5; rw [hU2c] at e
    simp [sum_range_succ, H0c, H1c, H2c, H3c, H4c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have H6c : taylorCoeff H 6 = 4114 / 6591 := by
    have e := cubec 6; rw [hU2c] at e
    simp [sum_range_succ, H0c, H1c, H2c, H3c, H4c, H5c, coeff_X_pow, coeff_one] at e
    linear_combination (1 / 3 : ℂ) * e
  have Qc (k : ℕ) : taylorCoeff Q k = taylorCoeff H k - (12 / 13 : ℂ) * (if k = 2 then 1 else 0) := by
    have h2 : AnalyticAt ℂ (fun t : ℂ => (12 / 13 : ℂ) * t ^ 2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
    rw [hQdef, taylorCoeff_sub hHa0 h2, taylorCoeff_const_mul, taylorCoeff_pow]
  have sqc (k : ℕ) : ∑ i ∈ range (k + 1), taylorCoeff σ i * taylorCoeff σ (k - i) = taylorCoeff Q k := by
    rw [← taylorCoeff_mul hσa0 hσa0]
    refine taylorCoeff_congr ?_ k
    filter_upwards [isOpen_ball.mem_nhds h0m] with t ht
    rw [← hσsq t ht, sq]
  have s0c : taylorCoeff σ 0 = 1 := by rw [taylorCoeff_zero, hσ0]
  have s1c : taylorCoeff σ 1 = 0 := by
    have e := sqc 1; rw [Qc] at e; simp [sum_range_succ, s0c, H1c] at e; exact e
  have s2c : taylorCoeff σ 2 = -4 / 13 := by
    have e := sqc 2; rw [Qc] at e; simp [sum_range_succ, s0c, s1c, H2c] at e; linear_combination (1 / 2 : ℂ) * e
  have s3c : taylorCoeff σ 3 = 0 := by
    have e := sqc 3; rw [Qc] at e; simp [sum_range_succ, s0c, s1c, s2c, H3c] at e; exact e
  have s4c : taylorCoeff σ 4 = 16 / 169 := by
    have e := sqc 4; rw [Qc] at e; simp [sum_range_succ, s0c, s1c, s2c, s3c, H4c] at e
    linear_combination (1 / 2 : ℂ) * e
  have s5c : taylorCoeff σ 5 = 0 := by
    have e := sqc 5; rw [Qc] at e; simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, H5c] at e
    exact e
  have s6c : taylorCoeff σ 6 = 173 / 507 := by
    have e := sqc 6; rw [Qc] at e; simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, s5c, H6c] at e
    linear_combination (1 / 2 : ℂ) * e
  have hcent : deriv (profile g) 0 = 0 := by
    rw [hprof, show deriv σ 0 = taylorCoeff σ 1 by simp [taylorCoeff, iteratedDeriv_one], s1c]
  refine ⟨g, ⟨hgan, huniv, hprof ▸ hσa, hcent⟩, fun n => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [forwardCoeff, hprof]
    exact conj_analytic_eq hσa hσconj (n + 1)
  · rw [forwardCoeff, hprof, s2c]
  · rw [forwardCoeff, hprof, s3c]
  · rw [forwardCoeff, hprof, s4c]
  · rw [forwardCoeff, hprof, s5c]
  · rw [forwardCoeff, hprof, s6c]

end KubotaFifthMap

/-- **Sharpness of Kubota's 1974 bound:** some map in `Sigma` with real coefficients has
`b_1 = -4/13`, `b_2 = 0`, `b_3 = 16/169`, `b_4 = 0`, and `b_5 = 1/3 + 4/507 = 173/507`. -/
theorem kubota_fifth_extremal_exists :
    ∃ g : ℂ → ℂ, Sigma g ∧ (∀ n, (forwardCoeff g n).im = 0) ∧
      forwardCoeff g 1 = -4 / 13 ∧ forwardCoeff g 2 = 0 ∧
      forwardCoeff g 3 = 16 / 169 ∧ forwardCoeff g 4 = 0 ∧
      (forwardCoeff g 5).re = 1 / 3 + 4 / 507 := by
  obtain ⟨g, hg, hreal, h1, h2, h3, h4, h5⟩ := KubotaFifthMap.exists_extremal
  refine ⟨g, hg, hreal, h1, h2, h3, h4, ?_⟩
  have e : forwardCoeff g 5 = ((173 / 507 : ℝ) : ℂ) := by rw [h5]; push_cast; ring
  rw [e, ofReal_re]; norm_num

end Springer
