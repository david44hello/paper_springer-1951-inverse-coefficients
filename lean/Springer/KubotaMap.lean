/-
A map of the class that attains Kubota's bound for the real part of the fourth coefficient. It is
g(z) = z v(1/z)^2 - 3/4, where v is the solution on the unit disk of v^5 - (15/8) t v^3 = U(t), v(0) = 1, and
U(t) = 1 - (135/256)(t^2 + t^3) + t^5. The branch v exists because the equation has no critical point over the disk;
g is univalent because (g+3/4)^3 (g-9/8)^2 = z^5 U(1/z)^2 is real and nonnegative on the unit circle.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.KubotaFourth

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Polynomial
open scoped Real Topology Polynomial ComplexConjugate
namespace Springer
namespace KubotaMap

private def side (t : ℂ) : ℂ := 1 - (135/256)*t^2 - (135/256)*t^3 + t^5

private def curve (t w : ℂ) : ℂ := w^5 - (15/8)*t*w^3 - side t

private def outer (w : ℂ) : ℂ := (w+3/4)^3 * (w+3/4-15/8)^2

private def level (z : ℂ) : ℂ := z^5 * side z⁻¹ ^ 2

/-! ### The critical points lie on the unit circle -/

private theorem quintic_real {c : ℝ} (hc : |c| ≤ 9/10) {x : ℂ} (hx : 32*x^5 - 40*x^3 + (1145/128)*x = c) :
    ∃ a : ℝ, x = a ∧ |a| ≤ 1 := by
  obtain ⟨hc0, hc1⟩ := abs_le.mp hc
  set f : ℝ → ℝ := fun a => 32*a^5 - 40*a^3 + (1145/128)*a - c with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  have up (a b : ℝ) (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) : ∃ r ∈ Ioo a b, f r = 0 :=
    intermediate_value_Ioo hab hcont.continuousOn ⟨ha, hb⟩
  have down (a b : ℝ) (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) : ∃ r ∈ Ioo a b, f r = 0 :=
    intermediate_value_Ioo' hab hcont.continuousOn ⟨hb, ha⟩
  obtain ⟨r1, h1, e1⟩ := up (-1) (-81/100) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r2, h2, e2⟩ := down (-81/100) (-31/100) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r3, h3, e3⟩ := up (-31/100) (31/100) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r4, h4, e4⟩ := down (31/100) (81/100) (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  obtain ⟨r5, h5, e5⟩ := up (81/100) 1 (by norm_num) (by simp only [hf]; norm_num; linarith)
    (by simp only [hf]; norm_num; linarith)
  set r : Fin 5 → ℝ := ![r1, r2, r3, r4, r5] with hr
  have hmono : StrictMono r := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have := h1.2; have := h2.1; have := h2.2; have := h3.1; have := h3.2; have := h4.1; have := h4.2
    have := h5.1
    fin_cases i <;> simp [hr] <;> linarith
  have hroot (i : Fin 5) : f (r i) = 0 ∧ |r i| ≤ 1 := by
    have := h1.1; have := h1.2; have := h2.1; have := h2.2; have := h3.1; have := h3.2; have := h4.1
    have := h4.2; have := h5.1; have := h5.2
    fin_cases i <;> refine ⟨by simpa [hr], abs_le.mpr ?_⟩ <;> simp [hr] <;> constructor <;> linarith
  by_contra hno
  have hinj : Injective (Fin.cons x (fun i => (r i : ℂ)) : Fin 6 → ℂ) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, Complex.ofReal_injective.comp hmono.injective⟩
    rintro ⟨i, hi⟩
    exact hno ⟨r i, hi.symm, (hroot i).2⟩
  set P : ℂ[X] := C 32 * X^5 - C 40 * X^3 + C (1145/128) * X - C (c:ℂ) with hP
  have ev (y : ℂ) : P.eval y = 32*y^5 - 40*y^3 + (1145/128)*y - c := by simp [hP]
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun i => ?_) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, ev, hx, sub_self]
      · rw [Fin.cons_succ, ev]
        have h := congrArg (fun y : ℝ => (y:ℂ)) (hroot j).1
        simp only [hf] at h
        push_cast at h
        exact h
    · rw [Fintype.card_fin]
      have : P.natDegree ≤ 5 := by rw [hP]; compute_degree
      omega
  have h := congrArg (fun p : ℂ[X] => p.coeff 5) hP0
  simp [hP, coeff_X_pow, coeff_X, coeff_C] at h

private theorem norm_one_of_mean {s : ℂ} (hs : s ≠ 0) {a : ℝ} (ha : |a| ≤ 1) (h : (s + s⁻¹)/2 = (a:ℂ)) :
    ‖s‖ = 1 := by
  have hq : s^2 - 2*(a:ℂ)*s + 1 = 0 := by
    rw [← h]; field_simp; ring
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have ha2 : a^2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hn : s.re*s.re + s.im*s.im = 1 := by
    have h0 : s.im * (s.re - a) = 0 := by linear_combination him/2
    rcases mul_eq_zero.mp h0 with hi | hr
    · rw [hi] at hre ⊢
      have h1 : (s.re - a)^2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have h2 : s.re = a := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
      rw [h2] at hre ⊢; nlinarith
    · have h2 : s.re = a := sub_eq_zero.mp hr
      rw [h2] at hre ⊢; nlinarith
  rw [Complex.norm_def, Complex.normSq_apply, hn, Real.sqrt_one]

private def trig (s : ℂ) : ℂ := s^5 - (135/256)*s - (135/256)*s⁻¹ + s⁻¹^5

private theorem trig_ne {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) {c : ℝ} (hc : |c| ≤ 9/10) : trig s ≠ c := by
  intro h
  have e : trig s = 32*((s+s⁻¹)/2)^5 - 40*((s+s⁻¹)/2)^3 + (1145/128)*((s+s⁻¹)/2) := by
    unfold trig; field_simp; ring
  obtain ⟨a, ha, ha1⟩ := quintic_real hc (e.symm.trans h)
  exact h1 (norm_one_of_mean hs ha1 ha)

private theorem trig_level {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) : trig s ^ 2 ≠ 0 ∧ trig s ^ 2 ≠ 6561/8192 := by
  constructor
  · intro h
    exact trig_ne hs h1 (c := 0) (by norm_num) (by simpa using pow_eq_zero_iff two_ne_zero |>.mp h)
  · intro h
    set k : ℝ := Real.sqrt (6561/8192) with hk
    have hk0 : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k^2 = 6561/8192 := Real.sq_sqrt (by norm_num)
    have hk9 : k ≤ 9/10 := by nlinarith
    have e : trig s ^ 2 = (k:ℂ)^2 := by
      rw [h, ← Complex.ofReal_pow, hk2]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h' | h'
    · exact trig_ne hs h1 (c := k) (by rwa [abs_of_nonneg hk0]) h'
    · exact trig_ne hs h1 (c := -k) (by rwa [abs_neg, abs_of_nonneg hk0]) (by rw [h']; push_cast; ring)

private theorem trig_deriv {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) :
    5*s^5 - (135/256)*s + (135/256)*s⁻¹ - 5*s⁻¹^5 ≠ 0 := by
  intro h
  set x : ℂ := (s+s⁻¹)/2 with hx
  have e : 5*s^5 - (135/256)*s + (135/256)*s⁻¹ - 5*s⁻¹^5 = (s - s⁻¹)/2 * (160*x^4 - 120*x^2 + 1145/128) := by
    rw [hx]; field_simp; ring
  rw [e] at h
  rcases mul_eq_zero.mp h with h' | h'
  · have h2 : s - s⁻¹ = 0 := by linear_combination 2*h'
    have h3 : s^2 = 1 := by
      have := congrArg (fun y => y*s) h2
      simp only [sub_mul, inv_mul_cancel₀ hs, zero_mul] at this
      linear_combination this
    have h4 : ‖s‖^2 = 1 := by rw [← norm_pow, h3, norm_one]
    exact h1 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h4, one_pow]))
  · set d : ℝ := Real.sqrt (347/4096) with hd
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d^2 = 347/4096 := Real.sq_sqrt (by norm_num)
    have hd3 : d ≤ 3/8 := by nlinarith
    have e2 : (x^2 - 3/8)^2 = (d:ℂ)^2 := by
      rw [← Complex.ofReal_pow, hd2]; push_cast; linear_combination h'/160
    have key (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x^2 = (y:ℂ)) : False := by
      set q : ℝ := Real.sqrt y with hq
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hq1 : q ≤ 1 := by rw [hq]; exact Real.sqrt_le_one.mpr hy1
      have e3 : x^2 = (q:ℂ)^2 := by rw [hxy, ← Complex.ofReal_pow, hq, Real.sq_sqrt hy0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e3 with h5 | h5
      · exact h1 (norm_one_of_mean hs (a := q) (by rwa [abs_of_nonneg hq0]) (by rw [← hx, h5]))
      · exact h1 (norm_one_of_mean hs (a := -q) (by rwa [abs_neg, abs_of_nonneg hq0])
          (by rw [← hx, h5]; push_cast; ring))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with h5 | h5
    · exact key (3/8 + d) (by linarith) (by linarith) (by push_cast; linear_combination h5)
    · exact key (3/8 - d) (by linarith) (by linarith) (by push_cast; linear_combination h5)

private theorem side_facts {t : ℂ} (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    side t ≠ 0 ∧ side t ^ 2 ≠ (6561/8192)*t^5 ∧ 5 - (135/256)*t^2 + (135/256)*t^3 - 5*t^5 ≠ 0 := by
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (t⁻¹) (n := 2) two_pos
  have hs : s ≠ 0 := by
    rintro rfl
    simp [eq_comm, ht0] at hs2
  have hsn : ‖s‖ ≠ 1 := by
    intro h
    have h2 : ‖t⁻¹‖ = 1 := by rw [← hs2, norm_pow, h, one_pow]
    rw [norm_inv, inv_eq_one] at h2
    linarith
  have htt : t = (s^2)⁻¹ := by rw [hs2, inv_inv]
  have e1 : trig s = s^5 * side t := by
    rw [htt]; unfold trig side; field_simp
  have e2 : trig s ^ 2 * t^5 = side t ^ 2 := by
    rw [e1, htt]; field_simp
  obtain ⟨l1, l2⟩ := trig_level hs hsn
  refine ⟨fun h => l1 ?_, fun h => l2 ?_, fun h => trig_deriv hs hsn ?_⟩
  · rw [e1, h, mul_zero, zero_pow two_ne_zero]
  · exact mul_right_cancel₀ (pow_ne_zero 5 ht0) (e2.trans h)
  · have e3 : 5*s^5 - (135/256)*s + (135/256)*s⁻¹ - 5*s⁻¹^5
        = s^5 * (5 - (135/256)*t^2 + (135/256)*t^3 - 5*t^5) := by
      rw [htt]; field_simp
    rw [e3, h, mul_zero]

private theorem side_zero : side 0 = 1 := by simp [side]

private theorem side_ne {t : ℂ} (ht : ‖t‖ < 1) : side t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [side_zero]; exact one_ne_zero
  · exact (side_facts ht h0).1

private theorem root_ne {t w : ℂ} (ht : ‖t‖ < 1) (h : curve t w = 0) : w ≠ 0 := by
  rintro rfl
  refine side_ne ht ?_
  unfold curve at h
  linear_combination -h

private theorem noncritical {t w : ℂ} (ht : ‖t‖ < 1) (h : curve t w = 0) : 5*w^4 - (45/8)*t*w^2 ≠ 0 := by
  intro hd
  have hw := root_ne ht h
  have h2 : w^2 * (5*w^2 - (45/8)*t) = 0 := by linear_combination hd
  have h3 : w^2 = (9/8)*t := by
    have := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hw)
    linear_combination this/5
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h3
    exact hw (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have h4 : side t = -(3/4)*t*w^3 := by
    unfold curve at h
    linear_combination -h + w^3*h3
  refine (side_facts ht ht0).2.1 ?_
  rw [h4]
  have : (-(3/4)*t*w^3)^2 = (9/16)*t^2*(w^2)^3 := by ring
  rw [this, h3]
  ring

private theorem root_bound {t w : ℂ} (ht : ‖t‖ < 1) (h : curve t w = 0) : ‖w‖ ≤ 3 := by
  by_contra hc
  push Not at hc
  have e : w^5 = (15/8)*t*w^3 + side t := by
    unfold curve at h
    linear_combination h
  have hs : ‖side t‖ ≤ 4 := by
    unfold side
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
    simp only [norm_mul, norm_pow, norm_one]
    have a2 := pow_le_one₀ (n := 2) (norm_nonneg t) ht.le
    have a3 := pow_le_one₀ (n := 3) (norm_nonneg t) ht.le
    have a5 := pow_le_one₀ (n := 5) (norm_nonneg t) ht.le
    have c1 : ‖(135/256 : ℂ)‖ = 135/256 := by norm_num
    rw [c1]
    linarith
  have h1 : ‖w‖^5 ≤ (15/8)*‖w‖^3 + 4 := by
    rw [← norm_pow, e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hs)
    rw [norm_mul, norm_mul, norm_pow]
    have c1 : ‖(15/8 : ℂ)‖ = 15/8 := by norm_num
    rw [c1]
    have : 15/8*‖t‖ ≤ 15/8 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h27 : 27 ≤ ‖w‖^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hc.le 3
    linarith
  have h9 : 9 ≤ ‖w‖^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hc.le 2
    linarith
  have h2 : 9*‖w‖^3 ≤ ‖w‖^5 := by
    rw [show ‖w‖^5 = ‖w‖^2*‖w‖^3 by ring]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  linarith

/-! ### The branch -/

private theorem local_solution {t0 w0 : ℂ} (h0 : curve t0 w0 = 0) (hd : 5*w0^4 - (45/8)*t0*w0^2 ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ t0 = w0 ∧ (∀ᶠ t in 𝓝 t0, ContDiffAt ℂ 1 ψ t ∧ curve t (ψ t) = 0) ∧
      ∀ᶠ q : ℂ × ℂ in 𝓝 (t0, w0), curve q.1 q.2 = 0 ↔ ψ q.1 = q.2 := by
  set F : ℂ × ℂ → ℂ := fun q => curve q.1 q.2 with hF
  have hcd : ContDiffAt ℂ 1 F (t0, w0) := by
    rw [hF]; unfold curve side; fun_prop
  have hinv : (fderiv ℂ F (t0, w0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => F (t0, w)) (fderiv ℂ F (t0, w0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w0 :=
      ((hcd.differentiableAt one_ne_zero).hasFDerivAt).comp w0 (hasFDerivAt_prodMk_right t0 w0)
    have h2 : HasDerivAt (fun w => F (t0, w)) (5*w0^4 - (45/8)*t0*w0^2) w0 := by
      have := (((hasDerivAt_pow 5 w0).sub ((hasDerivAt_pow 3 w0).const_mul ((15/8)*t0))).sub_const (side t0))
      refine this.congr_deriv ?_
      push_cast; ring
    rw [h1.unique h2.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), by ext; simp⟩
  have hF0 : F (t0, w0) = 0 := h0
  refine ⟨hcd.implicitFunction one_ne_zero hinv, hcd.implicitFunction_apply_self one_ne_zero hinv, ?_, ?_⟩
  · refine ((hcd.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)).and ?_
    refine (hcd.eventually_apply_implicitFunction one_ne_zero hinv).mono fun t ht => ?_
    exact ht.trans hF0
  · refine (hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv).mono fun q hq => ?_
    rw [hF0] at hq
    exact hq

private def surface : Set (disc × closedBall (0:ℂ) 3) := {e | curve (e.1:ℂ) (e.2:ℂ) = 0}

private def proj (e : surface) : disc := e.1.1

private theorem proj_continuous : Continuous proj := continuous_fst.comp continuous_subtype_val

private theorem surface_fst : Continuous fun a : surface => (a.1.1 : ℂ) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

private theorem surface_snd : Continuous fun a : surface => (a.1.2 : ℂ) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

private theorem proj_local (e : surface) : ∃ φ : OpenPartialHomeomorph surface disc, e ∈ φ.source ∧ proj = φ := by
  classical
  have hdisc {t : ℂ} (ht : t ∈ disc) : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℂ, t0 = (e.1.1 : ℂ) := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℂ, w0 = (e.1.2 : ℂ) := ⟨_, rfl⟩
  have he : curve t0 w0 = 0 := by rw [ht0, hw0]; exact e.2
  have ht0m : t0 ∈ disc := by rw [ht0]; exact e.1.1.2
  obtain ⟨ψ, _, hψ, hiff⟩ := local_solution he (noncritical (hdisc ht0m) he)
  obtain ⟨A0, hA0, B0, hB0, hAB⟩ := mem_nhds_prod_iff.mp hiff
  have hw0B : w0 ∈ interior B0 := mem_interior_iff_mem_nhds.mpr hB0
  have hcont : ContinuousAt ψ t0 := hψ.self_of_nhds.1.continuousAt
  have hψ0 : ψ t0 = w0 := (hAB (show (t0, w0) ∈ A0 ×ˢ B0 from ⟨mem_of_mem_nhds hA0, mem_of_mem_nhds hB0⟩)).mp he
  have hev : ∀ᶠ t in 𝓝 t0, t ∈ A0 ∧ (ContDiffAt ℂ 1 ψ t ∧ curve t (ψ t) = 0) ∧ ψ t ∈ interior B0 ∧ t ∈ disc := by
    have h1 : ∀ᶠ t in 𝓝 t0, ψ t ∈ interior B0 := hcont.preimage_mem_nhds (by
      rw [hψ0]; exact isOpen_interior.mem_nhds hw0B)
    have h2 : ∀ᶠ t in 𝓝 t0, t ∈ disc := isOpen_ball.mem_nhds ht0m
    filter_upwards [hA0, hψ, h1, h2] with t a b c d using ⟨a, b, c, d⟩
  obtain ⟨A, hAsub, hAopen, ht0A⟩ := _root_.mem_nhds_iff.mp hev
  have hmem (t : ℂ) (ht : t ∈ A) : ψ t ∈ closedBall (0:ℂ) 3 :=
    mem_closedBall_zero_iff.mpr (root_bound (hdisc (hAsub ht).2.2.2) (hAsub ht).2.1.2)
  let back : disc → surface := fun t =>
    if ht : (t:ℂ) ∈ A then ⟨(t, ⟨ψ t, hmem t ht⟩), (hAsub ht).2.1.2⟩ else e
  have hback (t : disc) (ht : (t:ℂ) ∈ A) : (back t).1.1 = t ∧ ((back t).1.2 : ℂ) = ψ t := by
    have h : back t = ⟨(t, ⟨ψ t, hmem t ht⟩), (hAsub ht).2.1.2⟩ := dite_eq_left ht
    rw [h]
    exact ⟨rfl, rfl⟩
  have ext2 (a b : surface) (h1 : a.1.1 = b.1.1) (h2 : (a.1.2 : ℂ) = (b.1.2 : ℂ)) : a = b :=
    Subtype.ext (Prod.ext h1 (Subtype.ext h2))
  refine ⟨{
    toFun := proj
    invFun := back
    source := {a : surface | (a.1.1 : ℂ) ∈ A ∧ (a.1.2 : ℂ) ∈ interior B0}
    target := {t : disc | (t:ℂ) ∈ A}
    map_source' := fun a ha => ha.1
    map_target' := fun t ht => by
      obtain ⟨h1, h2⟩ := hback t ht
      refine ⟨?_, ?_⟩
      · show ((back t).1.1 : ℂ) ∈ A
        rw [h1]; exact ht
      · show ((back t).1.2 : ℂ) ∈ interior B0
        rw [h2]; exact (hAsub ht).2.2.1
    left_inv' := fun a ha => by
      have hroot : curve (a.1.1 : ℂ) (a.1.2 : ℂ) = 0 := a.2
      have h1 : ψ (a.1.1:ℂ) = (a.1.2:ℂ) :=
        (hAB (show ((a.1.1:ℂ), (a.1.2:ℂ)) ∈ A0 ×ˢ B0 from
          ⟨(hAsub ha.1).1, interior_subset ha.2⟩)).mp hroot
      obtain ⟨b1, b2⟩ := hback (proj a) ha.1
      exact ext2 _ _ b1 (b2.trans h1)
    right_inv' := fun t ht => (hback t ht).1
    open_source := (hAopen.preimage surface_fst).inter (isOpen_interior.preimage surface_snd)
    open_target := hAopen.preimage continuous_subtype_val
    continuousOn_toFun := proj_continuous.continuousOn
    continuousOn_invFun := by
      have hψc : ContinuousOn (fun t : disc => ψ (t:ℂ)) {t : disc | (t:ℂ) ∈ A} := fun t ht => by
        have h1 : ContinuousAt ψ (t:ℂ) := (hAsub ht).2.1.1.continuousAt
        exact (h1.comp (f := fun u : disc => (u:ℂ)) continuous_subtype_val.continuousAt).continuousWithinAt
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
      refine ContinuousOn.prodMk (continuousOn_id.congr fun t ht => (hback t ht).1) ?_
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
      exact hψc.congr fun t ht => (hback t ht).2 },
    ⟨?_, ?_⟩, rfl⟩
  · show (e.1.1 : ℂ) ∈ A
    rw [← ht0]; exact ht0A
  · show (e.1.2 : ℂ) ∈ interior B0
    rw [← hw0]; exact hw0B

private theorem proj_covering : IsCoveringMap proj := by
  have : CompactSpace (closedBall (0:ℂ) 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS : IsClosed surface := isClosed_eq (by unfold curve side; fun_prop) continuous_const
  have hclosed : IsClosedMap proj := isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val
  have hfin (t : disc) : (proj ⁻¹' {t}).Finite := by
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ[X], Q = X^5 - C ((15/8)*(t:ℂ)) * X^3 - C (side t) := ⟨_, rfl⟩
    have hQ5 : Q.coeff 5 = 1 := by
      rw [hQ, coeff_sub, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      norm_num
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h, coeff_zero] at hQ5
      exact zero_ne_one hQ5
    refine Set.Finite.of_finite_image (f := fun e : surface => (e.1.2 : ℂ)) ?_ ?_
    · refine (Polynomial.finite_setOfPred_isRoot hQ0).subset ?_
      rintro w ⟨e, he, rfl⟩
      have h1 : curve (e.1.1 : ℂ) (e.1.2 : ℂ) = 0 := e.2
      rw [show e.1.1 = t from he] at h1
      show Q.IsRoot (e.1.2 : ℂ)
      rw [IsRoot.def, hQ]
      simpa [curve] using h1
    · intro a ha b hb hab
      have h1 : a.1.1 = b.1.1 := (show a.1.1 = t from ha).trans (show b.1.1 = t from hb).symm
      exact Subtype.ext (Prod.ext h1 (Subtype.ext hab))
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun t _ => hfin t) (fun e _ => proj_local e))

private theorem exists_branch :
    ∃ v : ℂ → ℂ, ContinuousOn v disc ∧ (∀ t ∈ disc, curve t (v t) = 0) ∧ v 0 = 1 := by
  classical
  have h0m : (0:ℂ) ∈ disc := mem_ball_self one_pos
  have : ContractibleSpace disc := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0, h0m⟩
  have : LocallyPathConnectedSpace disc := (isOpen_ball (x := (0:ℂ)) (ε := 1)).locallyPathConnectedSpace
  have h13 : (1:ℂ) ∈ closedBall (0:ℂ) 3 := by simp
  have hstart : curve 0 1 = 0 := by simp [curve, side]
  obtain ⟨e0, he0⟩ : ∃ e0 : surface, e0 = ⟨(⟨0, h0m⟩, ⟨1, h13⟩), hstart⟩ := ⟨_, rfl⟩
  have hp0 : proj e0 = (⟨0, h0m⟩ : disc) := by rw [he0]; rfl
  obtain ⟨V, ⟨hV0, hVp⟩, _⟩ := proj_covering.existsUnique_continuousMap_lifts (ContinuousMap.id disc) ⟨0, h0m⟩ e0 hp0
  obtain ⟨v, hv⟩ : ∃ v : ℂ → ℂ, v = fun t => if ht : t ∈ disc then ((V ⟨t, ht⟩).1.2 : ℂ) else 1 := ⟨_, rfl⟩
  have hval (t : ℂ) (ht : t ∈ disc) : v t = ((V ⟨t, ht⟩).1.2 : ℂ) := by
    rw [hv]; exact dite_eq_left ht
  refine ⟨v, ?_, fun t ht => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have e1 : disc.domRestrict v = fun t : disc => ((V t).1.2 : ℂ) := by
      funext t; exact hval t.1 t.2
    rw [e1]
    exact surface_snd.comp V.continuous
  · have h1 : (V ⟨t, ht⟩).1.1 = ⟨t, ht⟩ := congrFun hVp ⟨t, ht⟩
    have h2 : curve ((V ⟨t, ht⟩).1.1 : ℂ) ((V ⟨t, ht⟩).1.2 : ℂ) = 0 := (V ⟨t, ht⟩).2
    rw [h1] at h2
    rw [hval t ht]
    exact h2
  · rw [hval 0 h0m, hV0, he0]

private theorem exists_analytic_branch :
    ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v disc ∧ (∀ t ∈ disc, curve t (v t) = 0) ∧ v 0 = 1 := by
  obtain ⟨v, hc, hv, h0⟩ := exists_branch
  refine ⟨v, DifferentiableOn.analyticOnNhd (fun t ht => ?_) isOpen_ball, hv, h0⟩
  have htn : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  obtain ⟨ψ, _, hψ, hiff⟩ := local_solution (hv t ht) (noncritical htn (hv t ht))
  have hnh : disc ∈ 𝓝 t := isOpen_ball.mem_nhds ht
  have hvc : ContinuousAt v t := hc.continuousAt hnh
  have hpair : Tendsto (fun s => (s, v s)) (𝓝 t) (𝓝 (t, v t)) := continuousAt_id.prodMk hvc
  have heq : v =ᶠ[𝓝 t] ψ := by
    filter_upwards [hpair.eventually hiff, hnh] with s h1 h2
    exact (h1.mp (hv s h2)).symm
  exact ((hψ.self_of_nhds.1.differentiableAt one_ne_zero).congr_of_eventuallyEq heq).differentiableWithinAt

/-! ### The maximum principle for the imaginary part -/

private theorem outer_diff : Differentiable ℂ outer := by
  unfold outer; fun_prop

private theorem not_real_nhds (c : ℂ) (h : ∀ᶠ w in 𝓝 c, (outer w).im = 0) : False := by
  have han : AnalyticOnNhd ℂ outer univ := outer_diff.differentiableOn.analyticOnNhd isOpen_univ
  rcases (han c (mem_univ _)).eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have h1 : EqOn outer (fun _ => outer c) univ :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ c) hconst
    have h2 : outer (-(3/4)) = outer 0 := (h1 (mem_univ _)).trans (h1 (mem_univ _)).symm
    norm_num [outer] at h2
  · have h1 : {y : ℂ | y.im = 0} ∈ 𝓝 (outer c) := hopen (mem_map.mpr h)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h1
    have h2 : outer c + (ε/2 : ℝ)*Complex.I ∈ ball (outer c) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h3 : (outer c + (ε/2 : ℝ)*Complex.I).im = 0 := hb h2
    have h4 : (outer c).im = 0 := hb (mem_ball_self hε)
    simp [h4] at h3
    linarith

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
  have h1 := bound Complex.I (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  have h2 := bound (-Complex.I) (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  simp [Complex.mul_re] at h1 h2
  show (outer w).im = 0
  linarith

/-! ### The map -/

private theorem level_circle {z : ℂ} (hz : ‖z‖ = 1) : (level z).im = 0 ∧ 0 ≤ (level z).re ∧ (level z).re ≤ 16 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hinv : z⁻¹ = conj z := Complex.inv_eq_conj hz
  have hrec : z^5 * side z⁻¹ = side z := by
    unfold side; field_simp; ring
  have hconj : side z⁻¹ = conj (side z) := by
    rw [hinv]; unfold side
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_ofNat]
  have e : level z = (normSq (side z) : ℂ) := by
    unfold level
    rw [pow_two, ← mul_assoc, hrec, hconj, Complex.mul_conj]
  have hn : ‖side z‖ ≤ 4 := by
    unfold side
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
    simp only [norm_mul, norm_pow, norm_one, hz, one_pow, mul_one]
    norm_num
  rw [e]
  refine ⟨ofReal_im _, normSq_nonneg _, ?_⟩
  rw [ofReal_re, normSq_eq_norm_sq]
  have := pow_le_pow_left₀ (norm_nonneg _) hn 2
  linarith

private theorem level_large {z : ℂ} (hz : 4 ≤ ‖z‖) : ‖z‖ ≤ 4 * ‖level z‖ := by
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have ht : ‖z⁻¹‖ ≤ 1/4 := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hz
  have hs : 1/2 ≤ ‖side z⁻¹‖ := by
    have e : side z⁻¹ = 1 - ((135/256)*z⁻¹^2 + (135/256)*z⁻¹^3 - z⁻¹^5) := by unfold side; ring
    have h1 : ‖(135/256)*z⁻¹^2 + (135/256)*z⁻¹^3 - z⁻¹^5‖ ≤ 1/2 := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_mul, norm_pow]
      have c1 : ‖(135/256 : ℂ)‖ = 135/256 := by norm_num
      have a2 := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht 2
      have a3 := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht 3
      have a5 := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht 5
      rw [c1]
      norm_num at a2 a3 a5 ⊢
      linarith
    have h2 := norm_sub_norm_le (1:ℂ) ((135/256)*z⁻¹^2 + (135/256)*z⁻¹^3 - z⁻¹^5)
    rw [← e, norm_one] at h2
    linarith
  have h5 : ‖z‖ ≤ ‖z‖^5 := le_self_pow₀ hz1 (by norm_num)
  have hs2 : 1/4 ≤ ‖side z⁻¹‖^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs 2
    norm_num at this ⊢
    exact this
  have h : ‖z‖^5 * (1/4) ≤ ‖level z‖ := by
    unfold level
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  linarith

private theorem outer_large (w : ℂ) : ‖w‖ ≤ 4 + ‖outer w‖ := by
  rcases le_or_gt ‖w‖ 4 with h | h
  · linarith [norm_nonneg (outer w)]
  have h1 : ‖w‖ - 3/4 ≤ ‖w+3/4‖ := by
    have := norm_sub_norm_le w (-(3/4))
    rw [sub_neg_eq_add, norm_neg] at this
    have c1 : ‖(3/4 : ℂ)‖ = 3/4 := by norm_num
    rwa [c1] at this
  have h2 : ‖w‖ - 9/8 ≤ ‖w+3/4-15/8‖ := by
    have := norm_sub_norm_le w (9/8)
    have c1 : ‖(9/8 : ℂ)‖ = 9/8 := by norm_num
    rw [c1] at this
    rwa [show w+3/4-15/8 = w - 9/8 by ring]
  have a1 : 1 ≤ ‖w+3/4‖ := by linarith
  have a2 : 1 ≤ ‖w+3/4-15/8‖ := by linarith
  have h3 : ‖w+3/4‖ ≤ ‖outer w‖ := by
    unfold outer
    rw [norm_mul, norm_pow, norm_pow]
    refine (le_self_pow₀ a1 (by norm_num : 3 ≠ 0)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ a2)
  linarith

private theorem exists_extremal : ∃ g : ℂ → ℂ, Sigma g ∧ forwardCoeff g 1 = 27/128 ∧ forwardCoeff g 2 = -27/256 ∧
    forwardCoeff g 3 = -243/65536 ∧ forwardCoeff g 4 = 13253/32768 := by
  obtain ⟨v, hva, hv, hv0⟩ := exists_analytic_branch
  have hdisc {t : ℂ} (ht : t ∈ disc) : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  have h0m : (0:ℂ) ∈ disc := mem_ball_self one_pos
  set g : ℂ → ℂ := fun z => z * v z⁻¹ ^ 2 - 3/4 with hg
  have hinvm {z : ℂ} (hz : z ∈ exterior) : z⁻¹ ∈ disc := by
    have hz' : 1 < ‖z‖ := hz
    rw [disc, mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz'
  have hne {z : ℂ} (hz : z ∈ exterior) : z ≠ 0 := by
    rintro rfl
    have : (1:ℝ) < ‖(0:ℂ)‖ := hz
    simp at this
    linarith
  have hgan : AnalyticOnNhd ℂ g exterior := fun z hz => by
    have h1 : AnalyticAt ℂ (fun y => v y⁻¹) z :=
      (hva _ (hinvm hz)).comp (f := fun y : ℂ => y⁻¹) (analyticAt_id.inv (hne hz))
    exact (analyticAt_id.mul (h1.pow 2)).sub analyticAt_const
  have houter {z : ℂ} (hz : z ∈ exterior) : outer (g z) = level z := by
    have h := hv _ (hinvm hz)
    have hz0 := hne hz
    set w := v z⁻¹ with hw
    have e : side z⁻¹ = w^5 - (15/8)*z⁻¹*w^3 := by
      unfold curve at h
      linear_combination -h
    have eg : g z = z*w^2 - 3/4 := rfl
    unfold outer level
    rw [eg, e]
    field_simp
    ring
  have hgd {z : ℂ} (hz : z ∈ exterior) : ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt g d z := by
    have hz0 := hne hz
    have htm := hinvm hz
    set t := z⁻¹ with ht
    have ht0 : t ≠ 0 := inv_ne_zero hz0
    have hs : HasStrictDerivAt g (deriv g z) z := (hgan z hz).hasStrictDerivAt
    refine ⟨deriv g z, ?_, hs⟩
    have hvd : HasDerivAt v (deriv v t) t := (hva t htm).differentiableAt.hasDerivAt
    set d := deriv v t with hd
    have e1 : HasDerivAt g (v t^2 - 2*t*v t*d) z := by
      have h1 : HasDerivAt (fun y => v y⁻¹) (d * (-(z^2)⁻¹)) z := hvd.comp z (hasDerivAt_inv hz0)
      have h2 := ((hasDerivAt_id z).mul (h1.pow 2)).sub_const (3/4)
      refine h2.congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, ← ht, Nat.cast_ofNat]
      rw [ht]
      field_simp
      ring
    rw [e1.deriv]
    intro h0
    have hw0 : v t ≠ 0 := root_ne (hdisc htm) (hv t htm)
    have h1 : v t = 2*t*d := by
      have : v t * (v t - 2*t*d) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw0)
    have e2 : HasDerivAt (fun s => curve s (v s))
        (5*v t^4*d - (15/8)*(v t^3 + t*(3*v t^2*d)) - (-(135/128)*t - (405/256)*t^2 + 5*t^4)) t := by
      have a := hvd.pow 5
      have b := ((hasDerivAt_id t).const_mul (15/8)).mul (hvd.pow 3)
      have c := ((((hasDerivAt_pow 2 t).const_mul (135/256)).const_sub 1).sub
        ((hasDerivAt_pow 3 t).const_mul (135/256))).add (hasDerivAt_pow 5 t)
      refine ((a.sub b).sub c).congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
      ring
    have e3 : HasDerivAt (fun s => curve s (v s)) 0 t := by
      refine (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds htm] with s hs
      exact hv s hs
    have e4 := e2.unique e3
    have hc := hv t htm
    unfold curve side at hc
    refine (side_facts (hdisc htm) ht0).2.2 ?_
    linear_combination (2*t)*e4 - 5*hc + (5*v t^4 - (45/8)*t*v t^2)*h1
  have hgc {z : ℂ} (hz : z ∈ exterior) : ContinuousAt g z := (hgan z hz).continuousAt
  -- two preimages persist
  have persist (a b w : ℂ) (ha : a ∈ exterior) (hb : b ∈ exterior) (hab : a ≠ b) (hga : g a = w) (hgb : g b = w) :
      ∀ᶠ y in 𝓝 w, ∃ a' ∈ exterior, ∃ b' ∈ exterior, a' ≠ b' ∧ g a' = y ∧ g b' = y := by
    have hext : IsOpen exterior := isOpen_lt continuous_const continuous_norm
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    have key (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) (W : Set ℂ) (hW : IsOpen W) (hcW : c ∈ W) :
        g '' (W ∩ exterior) ∈ 𝓝 w := by
      obtain ⟨d, hd0, hd⟩ := hgd hc
      rw [← hgc', ← hd.map_nhds_eq hd0]
      exact image_mem_map ((hW.inter hext).mem_nhds ⟨hcW, hc⟩)
    filter_upwards [key a ha hga U hU haU, key b hb hgb V hV hbV] with y h1 h2
    obtain ⟨a', ha', e1⟩ := h1
    obtain ⟨b', hb', e2⟩ := h2
    refine ⟨a', ha'.2, b', hb'.2, ?_, e1, e2⟩
    rintro rfl
    exact hUV.le_bot ⟨ha'.1, hb'.1⟩
  set K : Set ℂ := {w | (outer w).im = 0 ∧ 0 ≤ (outer w).re ∧ (outer w).re ≤ 16} with hK
  have hoc : Continuous outer := outer_diff.continuous
  have hKc : IsClosed K :=
    (isClosed_eq (Complex.continuous_im.comp hoc) continuous_const).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp hoc)).inter
        (isClosed_le (Complex.continuous_re.comp hoc) continuous_const))
  set T : Set ℂ := {w | w ∉ K ∧ ∃ a ∈ exterior, ∃ b ∈ exterior, a ≠ b ∧ g a = w ∧ g b = w} with hT
  have hTopen : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun w ⟨hwK, a, ha, b, hb, hab, hga, hgb⟩ => ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hwK, persist a b w ha hb hab hga hgb] with y h1 h2
    exact ⟨h1, h2⟩
  have hTclosed (w : ℂ) (hw : w ∈ closure T) (hwK : w ∉ K) : w ∈ T := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
    choose huK a ha b hb hab hga hgb using hu
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ (hoc.continuousAt.tendsto.comp hlim)).exists_norm_le
    have hbd (c : ℕ → ℂ) (hc : ∀ n, c n ∈ exterior) (hgc' : ∀ n, g (c n) = u n) (n : ℕ) :
        c n ∈ closedBall (0:ℂ) (4 + 4*M) := by
      have hMn : ‖outer (u n)‖ ≤ M := hM _ ⟨n, rfl⟩
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hMn
      rw [mem_closedBall_zero_iff]
      rcases le_or_gt ‖c n‖ 4 with h | h
      · linarith
      have h1 := level_large h.le
      rw [← houter (hc n), hgc' n] at h1
      linarith
    obtain ⟨q, _, φ, hφ, hq⟩ := ((isCompact_closedBall (0:ℂ) (4+4*M)).prod
      (isCompact_closedBall (0:ℂ) (4+4*M))).tendsto_subseq
      (x := fun n => (a n, b n)) (fun n => ⟨hbd a ha hga n, hbd b hb hgb n⟩)
    have hlimφ : Tendsto (u ∘ φ) atTop (𝓝 w) := hlim.comp hφ.tendsto_atTop
    have inside (c : ℕ → ℂ) (hc : ∀ n, c n ∈ exterior) (hgc' : ∀ n, g (c n) = u n) (c0 : ℂ)
        (hc0 : Tendsto (fun n => c (φ n)) atTop (𝓝 c0)) : c0 ∈ exterior ∧ g c0 = w := by
      have h1 : 1 ≤ ‖c0‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hc0.norm fun n => (hc (φ n)).le
      have hext : c0 ∈ exterior := by
        refine lt_of_le_of_ne h1 fun heq => hwK ?_
        have hc00 : c0 ≠ 0 := by
          rintro rfl
          simp at heq
        have hlc : ContinuousAt level c0 := by
          have h2 : ContinuousAt (fun y : ℂ => side y⁻¹) c0 := by
            have h3 : Continuous side := by unfold side; fun_prop
            exact h3.continuousAt.comp (continuousAt_inv₀ hc00)
          exact (continuousAt_id.pow 5).mul (h2.pow 2)
        have h4 : Tendsto (fun n => level (c (φ n))) atTop (𝓝 (outer w)) := by
          refine (hoc.continuousAt.tendsto.comp hlimφ).congr fun n => ?_
          simp only [comp_apply]
          rw [← hgc' (φ n), houter (hc (φ n))]
        have h5 : outer w = level c0 := tendsto_nhds_unique h4 (hlc.tendsto.comp hc0)
        show (outer w).im = 0 ∧ 0 ≤ (outer w).re ∧ (outer w).re ≤ 16
        rw [h5]
        exact level_circle heq.symm
      refine ⟨hext, tendsto_nhds_unique ((hgc hext).tendsto.comp hc0) ?_⟩
      exact hlimφ.congr fun n => (hgc' (φ n)).symm
    have hq1 : Tendsto (fun n => a (φ n)) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have hq2 : Tendsto (fun n => b (φ n)) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨e1, g1⟩ := inside a ha hga q.1 hq1
    obtain ⟨e2, g2⟩ := inside b hb hgb q.2 hq2
    refine ⟨hwK, q.1, e1, q.2, e2, fun heq => ?_, g1, g2⟩
    obtain ⟨d, hd0, hd⟩ := hgd e1
    have hf := hd.hasStrictFDerivAt_equiv hd0
    set Φ := hf.toOpenPartialHomeomorph g with hΦ
    have hsrc : Φ.source ∈ 𝓝 q.1 := Φ.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source
    rw [← heq] at hq2
    obtain ⟨n, h1, h2⟩ := ((hq1.eventually hsrc).and (hq2.eventually hsrc)).exists
    have hco : (Φ : ℂ → ℂ) = g := hf.toOpenPartialHomeomorph_coe
    refine hab (φ n) (Φ.injOn h1 h2 ?_)
    rw [hco, hga, hgb]
  -- near infinity there is one preimage
  have hprof : profile g = fun t => v t^2 - (3/4)*t := by
    funext t
    unfold profile
    split_ifs with h
    · rw [h, hv0]; ring
    · simp only [hg, inv_inv]
      field_simp
  have hprofan : AnalyticOnNhd ℂ (profile g) disc := by
    rw [hprof]
    exact fun t ht => ((hva t ht).pow 2).sub (analyticAt_const.mul analyticAt_id)
  have hfar : ∃ R : ℝ, 1 ≤ R ∧ ∀ a b : ℂ, R < ‖a‖ → R < ‖b‖ → g a = g b → a = b := by
    set k : ℂ → ℂ := fun t => t / profile g t with hk
    have hp0 : profile g 0 = 1 := by simp [profile]
    have hkan : AnalyticAt ℂ k 0 := analyticAt_id.div (hprofan 0 h0m) (by rw [hp0]; exact one_ne_zero)
    have hkd : HasDerivAt k 1 0 := by
      have := (hasDerivAt_id (0:ℂ)).div (hprofan 0 h0m).differentiableAt.hasDerivAt
        (by rw [hp0]; exact one_ne_zero)
      refine this.congr_deriv ?_
      simp [hp0]
    have hks : HasStrictDerivAt k 1 0 := by
      have h := hkan.hasStrictDerivAt
      rwa [hkd.deriv] at h
    have hf := hks.hasStrictFDerivAt_equiv one_ne_zero
    set Φ := hf.toOpenPartialHomeomorph k with hΦ
    have hsrc : Φ.source ∈ 𝓝 (0:ℂ) := Φ.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source
    have hco : (Φ : ℂ → ℂ) = k := hf.toOpenPartialHomeomorph_coe
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp hsrc
    refine ⟨max 1 ρ⁻¹, le_max_left _ _, fun a b ha hbb hab => ?_⟩
    have mem (c : ℂ) (hc : max 1 ρ⁻¹ < ‖c‖) : c⁻¹ ∈ Φ.source ∧ c ≠ 0 := by
      have h1 : ρ⁻¹ < ‖c‖ := (le_max_right _ _).trans_lt hc
      have h2 : 0 < ‖c‖ := (inv_pos.mpr hρ).trans h1
      refine ⟨hb ?_, norm_pos_iff.mp h2⟩
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hρ h1
    have val (c : ℂ) (hc : c ≠ 0) : k c⁻¹ = (g c)⁻¹ := by
      have e : profile g c⁻¹ = c⁻¹ * g c := by
        unfold profile
        rw [ite_eq_right (inv_ne_zero hc), inv_inv]
      simp only [hk, e]
      rw [div_mul_cancel_left₀ (inv_ne_zero hc)]
    obtain ⟨ma, a0⟩ := mem a ha
    obtain ⟨mb, b0⟩ := mem b hbb
    exact inv_injective (Φ.injOn ma mb (by rw [hco, val a a0, val b b0, hab]))
  have hTbd : Bornology.IsBounded T := by
    obtain ⟨R, hR1, hinj⟩ := hfar
    have hA : IsCompact (closedBall (0:ℂ) R ∩ {z | 1 ≤ ‖z‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have hlc : ContinuousOn level (closedBall (0:ℂ) R ∩ {z | 1 ≤ ‖z‖}) := by
      refine fun z hz => ContinuousAt.continuousWithinAt ?_
      have hz0 : z ≠ 0 := by
        rintro rfl
        have : (1:ℝ) ≤ ‖(0:ℂ)‖ := hz.2
        simp at this
        linarith
      have h2 : ContinuousAt (fun y : ℂ => side y⁻¹) z := by
        have h3 : Continuous side := by unfold side; fun_prop
        exact h3.continuousAt.comp (continuousAt_inv₀ hz0)
      exact (continuousAt_id.pow 5).mul (h2.pow 2)
    obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn hlc
    refine (isBounded_closedBall (x := (0:ℂ)) (r := 4 + M)).subset fun w hw => ?_
    obtain ⟨_, a, ha, b, hb, hab, hga, hgb⟩ := hw
    rw [mem_closedBall_zero_iff]
    by_contra hbig
    push Not at hbig
    have far (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) : R < ‖c‖ := by
      by_contra h
      push Not at h
      have h1 := hM c ⟨mem_closedBall_zero_iff.mpr h, (show 1 < ‖c‖ from hc).le⟩
      rw [← houter hc, hgc'] at h1
      linarith [outer_large w]
    exact hab (hinj a b (far a ha hga) (far b hb hgb) (hga.trans hgb.symm))
  have hTempty : ∀ w, w ∉ T := by
    intro w hw
    refine no_region hTbd hTopen hw fun y hy => ?_
    rw [hTopen.frontier_eq] at hy
    by_cases hyK : y ∈ K
    · exact hyK.1
    · exact absurd (hTclosed y hy.1 hyK) hy.2
  have huniv : InjOn g exterior := by
    intro a ha b hb hab
    by_contra hne'
    have h1 := persist a b (g a) ha hb hne' rfl hab.symm
    refine not_real_nhds (g a) (h1.mono fun y hy => ?_)
    by_cases hyK : y ∈ K
    · exact hyK.1
    · exact absurd ⟨hyK, hy⟩ (hTempty y)
  -- the coefficients
  have hcent_coeff : ∀ n ≤ 5, taylorCoeff (profile g) n =
      (C 1 + C (27/128) * X^2 + C (-27/256) * X^3 + C (-243/65536) * X^4 + C (13253/32768) * X^5 : ℂ[X]).coeff n := by
    intro n hn
    set pp : ℂ → ℂ := fun t => 1 + (3/8)*t + (9/256)*t^2 - (135/2048)*t^3 + (729/32768)*t^4
      + (102865/524288)*t^5 with hpp
    set rem : ℂ → ℂ := fun t => (3271845/8388608) + (17433135/134217728)*t
      + (-534967875/4294967296)*t^2 + (-207028305/34359738368)*t^3
      + (400288129669/1099511627776)*t^4 + (2129195061225/8796093022208)*t^5
      + (17481738208905/140737488355328)*t^6 + (-74956510833975/2251799813685248)*t^7
      + (-6931183153995/562949953421312)*t^8 + (2715555265266355/36028797018963968)*t^9
      + (117572200608680775/2305843009213693952)*t^10 + (4314503744375895/288230376151711744)*t^11
      + (-312774794792546535/36893488147419103232)*t^12 + (-1326691399370623425/4722366482869645213696)*t^13
      + (638315653461195069173/75557863725914323419136)*t^14
      + (963290100089249645475/302231454903657293676544)*t^15
      + (835538979962347943625/19342813113834066795298816)*t^16
      + (-69789932984972280425625/154742504910672534362390528)*t^17
      + (408101371540443886528125/2475880078570760549798248448)*t^18
      + (11516967786970578981540625/39614081257132168796771975168)*t^19 with hrem
    set tail : ℂ → ℂ := fun t => (80247/524288) + (728955/67108864)*t + (-27242109/1073741824)*t^2
      + (74988585/8589934592)*t^3 + (10581208225/274877906944)*t^4 with htail
    set Q : ℂ → ℂ := fun t => pp t^4 + pp t^3*v t + pp t^2*v t^2 + pp t*v t^3 + v t^4
      - (15/8)*t*(pp t^2 + pp t*v t + v t^2) with hQ
    have id1 (t : ℂ) : curve t (pp t) = t^6 * rem t := by
      simp only [curve, side, hpp, hrem]; ring
    have id2 (t : ℂ) : pp t^2 = 1 + (3/4)*t + (27/128)*t^2 - (27/256)*t^3 - (243/65536)*t^4
        + (13253/32768)*t^5 + t^6 * tail t := by
      simp only [hpp, htail]; ring
    have id3 (t : ℂ) : curve t (pp t) - curve t (v t) = (pp t - v t) * Q t := by
      simp only [curve, hQ]; ring
    have hv00 := hva 0 h0m
    have appp : AnalyticAt ℂ pp 0 := by rw [hpp]; fun_prop
    have arem : AnalyticAt ℂ rem 0 := by rw [hrem]; fun_prop
    have atail : AnalyticAt ℂ tail 0 := by rw [htail]; fun_prop
    have aQ : AnalyticAt ℂ Q 0 := by
      have : Q = fun t => pp t^4 + pp t^3*v t + pp t^2*v t^2 + pp t*v t^3 + v t^4
          - (15/8)*t*(pp t^2 + pp t*v t + v t^2) := hQ
      rw [this]
      exact ((((((appp.pow 4).add ((appp.pow 3).mul hv00)).add ((appp.pow 2).mul (hv00.pow 2))).add
        (appp.mul (hv00.pow 3))).add (hv00.pow 4)).sub
        ((analyticAt_const.mul analyticAt_id).mul (((appp.pow 2).add (appp.mul hv00)).add (hv00.pow 2))))
    have hQ0 : Q 0 ≠ 0 := by
      have h1 : pp 0 = 1 := by simp [hpp]
      simp only [hQ, h1, hv0]
      norm_num
    set h : ℂ → ℂ := fun t => tail t - rem t * (pp t + v t) / Q t with hh
    have ah : AnalyticAt ℂ h 0 := atail.sub ((arem.mul (appp.add hv00)).div aQ hQ0)
    set P : ℂ[X] := C 1 + C (27/128) * X^2 + C (-27/256) * X^3 + C (-243/65536) * X^4
      + C (13253/32768) * X^5 with hP
    have heq : profile g =ᶠ[𝓝 0] fun t => P.eval t + t^6 * h t := by
      filter_upwards [aQ.continuousAt.eventually_ne hQ0, isOpen_ball.mem_nhds h0m] with t hQt htm
      have h1 := id3 t
      rw [hv t htm, sub_zero, id1] at h1
      have h2 : pp t - v t = t^6 * rem t / Q t := by
        rw [h1]; field_simp
      have h3 : v t^2 = pp t^2 - (pp t - v t) * (pp t + v t) := by ring
      rw [hprof]
      simp only [hP, hh, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [h3, h2, id2]
      ring
    have aP : AnalyticAt ℂ (fun t => P.eval t) 0 :=
      (Polynomial.differentiable P).differentiableOn.analyticAt univ_mem
    have a6 : AnalyticAt ℂ (fun t => t^6 * h t) 0 := (analyticAt_id.pow 6).mul ah
    rw [taylorCoeff_congr heq, taylorCoeff_add aP a6, taylorCoeff_shift ah, ite_eq_right (by omega), add_zero,
      taylorCoeff_polynomial]
  have hcent : deriv (profile g) 0 = 0 := by
    have h := hcent_coeff 1 (by norm_num)
    have e : taylorCoeff (profile g) 1 = deriv (profile g) 0 := by
      simp [taylorCoeff, iteratedDeriv_one]
    rw [e] at h
    rw [h]
    simp [coeff_X_pow, coeff_C, coeff_one]
  refine ⟨g, ⟨hgan, huniv, hprofan, hcent⟩, ?_, ?_, ?_, ?_⟩
  · rw [forwardCoeff, hcent_coeff 2 (by norm_num)]
    simp [coeff_X_pow, coeff_C, coeff_one]
  · rw [forwardCoeff, hcent_coeff 3 (by norm_num)]
    simp [coeff_X_pow, coeff_C, coeff_one]
  · rw [forwardCoeff, hcent_coeff 4 (by norm_num)]
    simp [coeff_X_pow, coeff_C, coeff_one]
  · rw [forwardCoeff, hcent_coeff 5 (by norm_num)]
    simp [coeff_X_pow, coeff_C, coeff_one]

end KubotaMap

/-- **Kubota's extremal function exists.** Some map of the class has `b_1 = 27/128`, `b_2 = -27/256`,
`b_3 = -243/65536` and `Re b_4 = 2/5 + 729/163840`, and its fourth inverse coefficient has modulus `5533/16384`.
With `kubota_fourth_bound` the bound for `Re b_4` is attained. -/
theorem kubota_extremal_exists : ∃ g : ℂ → ℂ, Sigma g ∧ forwardCoeff g 1 = 27/128 ∧ forwardCoeff g 2 = -27/256 ∧
    forwardCoeff g 3 = -243/65536 ∧ (forwardCoeff g 4).re = 2/5 + 729/163840 ∧
    ‖inverseCoeff g 4‖ = 5533/16384 := by
  obtain ⟨g, hg, h1, h2, h3, h4⟩ := KubotaMap.exists_extremal
  have hre : (forwardCoeff g 4).re = 2/5 + 729/163840 := by
    have e : forwardCoeff g 4 = ((13253/32768 : ℝ) : ℂ) := by rw [h4]; push_cast; ring
    rw [e, ofReal_re]; norm_num
  have hx : forwardCoeff g 1 = ((27/128 : ℝ) : ℂ) := by rw [h1]; push_cast; ring
  exact ⟨g, hg, h1, h2, h3, hre, (kubota_fourth_inverse hg (by norm_num) hx hre).1⟩

end Springer
