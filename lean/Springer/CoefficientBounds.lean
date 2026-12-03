/-
The Grunsky inequality at order five, the Jenkins-Duren bound and, with them, the bound 2/3 for the second
coefficient and the exact range of the fifth inverse coefficient when the first coefficient vanishes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaFinal
public import Springer.Coefficients
public import Springer.Dilation
public import Springer.Consequences

set_option backward.proofsInPublic true
@[expose] public section

/-!
Coefficient bounds for the exterior class from the area inequality: Grunsky's inequality at order 5 and the
Jenkins-Duren bound, in particular `|b_2| ≤ 2/3`. With them the bounds of the paper that use these results
need no such argument.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer

variable {g : ℂ → ℂ}

theorem profile_analytic_zero (hg : Sigma g) : AnalyticAt ℂ (profile g) 0 :=
  hg.regular 0 (mem_disc_of_norm_lt (by simp))

theorem profile_taylor_zero (g : ℂ → ℂ) : taylorCoeff (profile g) 0 = 1 := by
  rw [taylorCoeff_zero, profile_zero]

theorem profile_taylor_one (hg : Sigma g) : taylorCoeff (profile g) 1 = 0 := by
  simp [taylorCoeff, iteratedDeriv_one, hg.centered]

theorem profile_taylor_succ (g : ℂ → ℂ) (n : ℕ) : taylorCoeff (profile g) (n+1) = forwardCoeff g n := rfl

theorem profile_of_ne {t : ℂ} (ht : t ≠ 0) : profile g t = t * g t⁻¹ := by
  simp only [profile, ite_eq_right ht]

/-- Grunsky's inequality at order 5. -/
theorem grunsky_order_five (hg : Sigma g) :
    ‖forwardCoeff g 5 + forwardCoeff g 1 * forwardCoeff g 3 + forwardCoeff g 2 ^ 2
      + forwardCoeff g 1 ^ 3 / 3‖ ≤ 1/3 := by
  set b1 := forwardCoeff g 1 with hb1
  set b2 := forwardCoeff g 2 with hb2
  set p := profile g with hp
  have hpa := profile_analytic_zero hg
  set P : ℂ[X] := X ^ 3 - C (3 * b1) * X - C (3 * b2) with hP
  set V : ℂ → ℂ := fun t => p t * p t * p t - 3 * b1 * (t ^ 2 * p t) - 3 * b2 * t ^ 3 with hV
  have hVa : AnalyticOnNhd ℂ V disc := by
    intro t ht
    have h := hg.regular t ht
    exact (((h.mul h).mul h).sub (analyticAt_const.mul ((analyticAt_id.pow 2).mul h))).sub
      (analyticAt_const.mul (analyticAt_id.pow 3))
  have rep : ∀ t ∈ disc, t ≠ 0 → t ^ 3 * P.eval (g t⁻¹) = V t := by
    intro t _ ht
    simp only [hP, hV, hp, profile_of_ne ht, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  have coef : ∀ n, taylorCoeff V n
      = (∑ i ∈ range (n+1), (∑ j ∈ range (i+1), taylorCoeff p j * taylorCoeff p (i-j))
            * taylorCoeff p (n-i))
        - 3 * b1 * (if 2 ≤ n then taylorCoeff p (n-2) else 0) - 3 * b2 * (if n = 3 then 1 else 0) := by
    intro n
    have a2 : AnalyticAt ℂ (fun t => p t * p t) 0 := hpa.mul hpa
    have a3 : AnalyticAt ℂ (fun t => p t * p t * p t) 0 := a2.mul hpa
    have a4 : AnalyticAt ℂ (fun t => t ^ 2 * p t) 0 := (analyticAt_id.pow 2).mul hpa
    have a5 : AnalyticAt ℂ (fun t => 3 * b1 * (t ^ 2 * p t)) 0 := analyticAt_const.mul a4
    have a6 : AnalyticAt ℂ (fun t : ℂ => 3 * b2 * t ^ 3) 0 := analyticAt_const.mul (analyticAt_id.pow 3)
    have a7 : AnalyticAt ℂ (fun t => p t * p t * p t - 3 * b1 * (t ^ 2 * p t)) 0 := a3.sub a5
    simp only [hV]
    rw [taylorCoeff_sub a7 a6, taylorCoeff_sub a3 a5, taylorCoeff_mul a2 hpa,
      taylorCoeff_const_mul, taylorCoeff_const_mul, taylorCoeff_shift hpa, taylorCoeff_pow]
    have hpp : AnalyticAt ℂ p 0 := hpa
    simp only [taylorCoeff_mul hpp hpp]
    rfl
  have p0 : taylorCoeff p 0 = 1 := profile_taylor_zero g
  have p1 : taylorCoeff p 1 = 0 := profile_taylor_one hg
  have p2 : taylorCoeff p 2 = b1 := rfl
  have p3 : taylorCoeff p 3 = b2 := rfl
  have p4 : taylorCoeff p 4 = forwardCoeff g 3 := rfl
  have p6 : taylorCoeff p 6 = forwardCoeff g 5 := rfl
  have h0 : taylorCoeff V 0 = 1 := by
    rw [coef]
    simp [sum_range_succ, p0]
  have hlow : ∀ k, 1 ≤ k → k ≤ 3 → taylorCoeff V k = 0 := by
    intro k hk hk3
    rw [coef]
    interval_cases k <;> simp [sum_range_succ, p0, p1, p2, p3] <;> ring
  have key := faber_coefficient_le hg P (n := 3) (by norm_num) hVa rep h0 hlow
  have six : taylorCoeff V (2*3)
      = 3 * (forwardCoeff g 5 + b1 * forwardCoeff g 3 + b2 ^ 2 + b1 ^ 3 / 3) := by
    rw [coef]
    simp [sum_range_succ, p0, p1, p2, p3, p4, p6]
    ring
  rw [six, norm_mul, Complex.norm_ofNat] at key
  linarith

/-- An analytic square root with value 1 at the origin. -/
theorem analytic_sqrt_disc {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u disc) (hne : ∀ t ∈ disc, u t ≠ 0)
    (h0 : u 0 = 1) :
    ∃ s : ℂ → ℂ, AnalyticOnNhd ℂ s disc ∧ s 0 = 1 ∧ ∀ t ∈ disc, s t ^ 2 = u t := by
  have h0m : (0:ℂ) ∈ disc := mem_disc_of_norm_lt (by simp)
  have hq : DifferentiableOn ℂ (fun z => deriv u z / u z) disc :=
    hu.deriv.differentiableOn.div hu.differentiableOn hne
  obtain ⟨M, hM⟩ := DifferentiableOn.isExactOn_ball (c := (0:ℂ)) (r := 1) hq
  set L : ℂ → ℂ := fun z => M z - M 0 with hLdef
  have hL : ∀ z ∈ disc, HasDerivAt L (deriv u z / u z) z := fun z hz => (hM z hz).sub_const _
  have hL0 : L 0 = 0 := sub_self _
  have hLa : AnalyticOnNhd ℂ L disc :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt)
      isOpen_disc'
  have hexp : ∀ z ∈ disc, u z * exp (-L z) = 1 := by
    have hP : ∀ z ∈ disc, HasDerivAt (fun x => u x * exp (-L x)) 0 z := by
      intro z hz
      have e := ((hu z hz).differentiableAt.hasDerivAt).mul ((hL z hz).neg.cexp)
      refine e.congr_deriv ?_
      have := hne z hz
      field_simp
      ring
    intro z hz
    have hc : IsPreconnected disc := (convex_ball (0:ℂ) 1).isPreconnected
    have := isOpen_disc'.is_const_of_deriv_eq_zero hc
      (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hP x hx).deriv)
      hz h0m
    rw [this, hL0, neg_zero, exp_zero, mul_one, h0]
  refine ⟨fun z => exp (L z / 2), fun z hz => ((hLa z hz).div_const).cexp, ?_, fun z hz => ?_⟩
  · simp only [hL0, zero_div, exp_zero]
  · have e := hexp z hz
    rw [exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at e
    rw [e, ← exp_nat_mul]
    congr 1
    push_cast
    ring

/-- The square-root transform of a map that omits `c`. -/
theorem sqrt_transform (hg : Sigma g) {c : ℂ} (hc : ∀ z ∈ exterior, g z ≠ c) :
    ∃ (h s : ℂ → ℂ), Sigma h ∧ AnalyticOnNhd ℂ s disc ∧ s 0 = 1 ∧
      (∀ t ∈ disc, s t ^ 2 = profile g (t ^ 2) - c * t ^ 2) ∧ ∀ t : ℂ, h t⁻¹ = t⁻¹ * s t := by
  have h0m : (0:ℂ) ∈ disc := mem_disc_of_norm_lt (by simp)
  have sq_mem : ∀ t ∈ disc, t ^ 2 ∈ disc := by
    intro t ht
    have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    refine mem_disc_of_norm_lt ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
  have outside : ∀ t ∈ disc, t ≠ 0 → (t ^ 2)⁻¹ ∈ exterior := by
    intro t ht h0
    have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    change 1 < ‖(t ^ 2)⁻¹‖
    rw [norm_inv, norm_pow]
    exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr h0) 2)).mpr
      (pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero)
  set u : ℂ → ℂ := fun t => profile g (t ^ 2) - c * t ^ 2 with hu
  have hua : AnalyticOnNhd ℂ u disc := fun t ht =>
    ((hg.regular _ (sq_mem t ht)).comp_of_eq (analyticAt_id.pow 2) rfl).sub
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hu0 : u 0 = 1 := by simp [hu]
  have uval : ∀ t : ℂ, t ≠ 0 → u t = t ^ 2 * (g (t ^ 2)⁻¹ - c) := by
    intro t ht
    simp only [hu, profile_of_ne (pow_ne_zero 2 ht)]
    ring
  have hne : ∀ t ∈ disc, u t ≠ 0 := by
    intro t ht
    by_cases h0 : t = 0
    · rw [h0, hu0]
      exact one_ne_zero
    · rw [uval t h0]
      exact mul_ne_zero (pow_ne_zero 2 h0) (sub_ne_zero.mpr (hc _ (outside t ht h0)))
  obtain ⟨s, hs, hs0, hssq⟩ := analytic_sqrt_disc hua hne hu0
  have neg_mem : ∀ t ∈ disc, -t ∈ disc := fun t ht => by
    have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    exact mem_disc_of_norm_lt (by rwa [norm_neg])
  have hsne : ∀ t ∈ disc, s t ≠ 0 := fun t ht h => hne t ht (by rw [← hssq t ht, h]; ring)
  have even : ∀ t ∈ disc, s (-t) = s t := by
    have hpre : IsPreconnected disc := (convex_ball (0:ℂ) 1).isPreconnected
    have h1 : ContinuousOn (fun t => s (-t)) disc :=
      hs.continuousOn.comp continuous_neg.continuousOn neg_mem
    have h2 : EqOn ((fun t => s (-t)) ^ 2) (s ^ 2) disc := by
      intro t ht
      simp only [Pi.pow_apply]
      rw [hssq _ (neg_mem t ht), hssq t ht]
      simp only [hu, neg_sq]
    rcases hpre.eq_or_eq_neg_of_sq_eq h1 hs.continuousOn h2 (fun {x} hx => hsne x hx) with h | h
    · exact h
    · exfalso
      have := h h0m
      simp only [neg_zero, Pi.neg_apply, hs0] at this
      norm_num at this
  set h : ℂ → ℂ := fun z => z * s z⁻¹ with hh
  have inv_mem : ∀ z ∈ exterior, z⁻¹ ∈ disc := fun z hz => by
    refine mem_disc_of_norm_lt ?_
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hinv : ∀ t : ℂ, h t⁻¹ = t⁻¹ * s t := fun t => by simp only [hh, inv_inv]
  have hsq : ∀ z ∈ exterior, h z ^ 2 = g (z ^ 2) - c := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    simp only [hh, mul_pow]
    rw [hssq _ (inv_mem z hz), uval _ (inv_ne_zero hz0), inv_pow, inv_inv]
    field_simp
  have prof : profile h = s := by
    funext t
    by_cases ht : t = 0
    · rw [ht, profile_zero, hs0]
    · rw [profile_of_ne ht, hinv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have sq_ext : ∀ z ∈ exterior, z ^ 2 ∈ exterior := fun z hz => by
    change 1 < ‖z ^ 2‖
    rw [norm_pow]
    exact one_lt_pow₀ hz two_ne_zero
  have hSigma : Sigma h := by
    refine ⟨fun z hz => ?_, fun z1 h1 z2 h2 e => ?_, prof ▸ hs, ?_⟩
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
      exact analyticAt_id.mul ((hs _ (inv_mem z hz)).comp (analyticAt_inv hz0))
    · have e2 : g (z1 ^ 2) = g (z2 ^ 2) := by
        have := congrArg (· ^ 2) e
        simp only [hsq z1 h1, hsq z2 h2] at this
        exact sub_left_injective this
      have e3 := hg.univalent (sq_ext z1 h1) (sq_ext z2 h2) e2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e3 with e4 | e4
      · exact e4
      · exfalso
        have odd : h (-z2) = -h z2 := by
          simp only [hh, inv_neg]
          rw [even _ (inv_mem z2 h2), neg_mul]
        rw [e4, odd] at e
        have hz : h z2 = 0 := by linear_combination (-(1:ℂ)/2) * e
        have := hsq z2 h2
        rw [hz] at this
        exact hc _ (sq_ext z2 h2) (by linear_combination -this)
    · rw [prof]
      have e : (fun t => s (-t)) =ᶠ[𝓝 0] s :=
        Filter.eventuallyEq_of_mem (isOpen_disc'.mem_nhds h0m) fun t ht => even t ht
      have d1 := e.deriv_eq
      rw [deriv_comp_neg, neg_zero] at d1
      linear_combination (-(1:ℂ)/2) * d1
  exact ⟨h, s, hSigma, hs, hs0, hssq, hinv⟩

/-- Taylor coefficients of `f(t²)`. -/
theorem taylorCoeff_comp_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff (fun t => f (t ^ 2)) n = if Even n then taylorCoeff f (n/2) else 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have h2 : (fun t : ℂ => t ^ 2) 0 = 0 := by simp
    have hd : AnalyticAt ℂ (dslope f 0) 0 := by
      obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
      have hF : AnalyticOnNhd ℂ f (Metric.ball 0 R) := fun z hz => hball hz
      exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ hR)).mpr
        hF.differentiableOn).analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hR)
    have hdc : AnalyticAt ℂ (fun t => dslope f 0 (t ^ 2)) 0 :=
      hd.comp_of_eq (analyticAt_id.pow 2) h2
    have e : (fun t => f (t ^ 2)) = fun t => f 0 + t ^ 2 * dslope f 0 (t ^ 2) := by
      funext t
      have := sub_smul_dslope f 0 (t ^ 2)
      rw [sub_zero, smul_eq_mul] at this
      rw [this]
      ring
    have a1 : AnalyticAt ℂ (fun t => t ^ 2 * dslope f 0 (t ^ 2)) 0 := (analyticAt_id.pow 2).mul hdc
    have const : taylorCoeff (fun _ : ℂ => f 0) n = if n = 0 then f 0 else 0 := by
      have h := taylorCoeff_const_mul (f 0) (fun t : ℂ => t ^ 0) n
      simp only [pow_zero, mul_one] at h
      have h1 := taylorCoeff_pow n 0
      simp only [pow_zero] at h1
      rw [h, h1]
      split_ifs <;> simp
    rw [e, taylorCoeff_add analyticAt_const a1, const, taylorCoeff_shift hdc]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp
      · simp
    · rw [ite_eq_right (by omega), ite_eq_left hn, zero_add, ih (n-2) (by omega) hd]
      have hev : Even (n-2) ↔ Even n := by
        rw [Nat.even_sub hn]
        simp
      by_cases h : Even n
      · rw [ite_eq_left (hev.mpr h), ite_eq_left h, taylorCoeff_dslope hf]
        congr 1
        obtain ⟨k, hk⟩ := h
        omega
      · rw [ite_eq_right (mt hev.mp h), ite_eq_right h]

section Series

open PowerSeries

/-- The Taylor series of a function at the origin. -/
def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (taylorCoeff f)

theorem coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) : coeff n (taylorSeries f) = taylorCoeff f n :=
  coeff_mk _ _

theorem taylorSeries_mul {f h : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    taylorSeries (fun t => f t * h t) = taylorSeries f * taylorSeries h := by
  ext n
  rw [coeff_taylorSeries, taylorCoeff_mul hf hh, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_taylorSeries]

theorem taylorSeries_sub {f h : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    taylorSeries (fun t => f t - h t) = taylorSeries f - taylorSeries h := by
  ext n
  rw [map_sub, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries, taylorCoeff_sub hf hh]

theorem taylorSeries_const_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorSeries (fun t => a * f t) = PowerSeries.C a * taylorSeries f := by
  ext n
  rw [coeff_taylorSeries, taylorCoeff_const_mul, PowerSeries.coeff_C_mul, coeff_taylorSeries]

theorem taylorSeries_X_pow (k : ℕ) : taylorSeries (fun t : ℂ => t ^ k) = PowerSeries.X ^ k := by
  ext n
  rw [coeff_taylorSeries, taylorCoeff_pow, PowerSeries.coeff_X_pow]

theorem taylorSeries_one : taylorSeries (fun _ : ℂ => (1:ℂ)) = 1 := by
  have h := taylorSeries_X_pow 0
  simpa only [pow_zero] using h

theorem taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    taylorSeries (fun t => f t ^ k) = taylorSeries f ^ k := by
  induction k with
  | zero => simp only [pow_zero, taylorSeries_one]
  | succ k ih =>
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    simp only [pow_succ]
    rw [taylorSeries_mul hk hf, ih]

theorem taylorSeries_sum {ι : Type*} (I : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ I, AnalyticAt ℂ (f i) 0) :
    taylorSeries (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, taylorSeries (f i) := by
  ext n
  rw [coeff_taylorSeries, taylorCoeff_sum I hf, map_sum]
  simp only [coeff_taylorSeries]

theorem taylorSeries_congr {f h : ℂ → ℂ} (e : f =ᶠ[𝓝 0] h) : taylorSeries f = taylorSeries h := by
  ext n
  rw [coeff_taylorSeries, coeff_taylorSeries, taylorCoeff_congr e]

/-- Two square roots of one series with constant term 1 agree. -/
theorem series_sqrt_unique {a b : PowerSeries ℂ} (h : a ^ 2 = b ^ 2) (ha : PowerSeries.constantCoeff a = 1)
    (hb : PowerSeries.constantCoeff b = 1) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · have := congrArg PowerSeries.constantCoeff h2
    rw [map_add, ha, hb, map_zero] at this
    norm_num at this

/-- The algebra behind the Faber polynomial of the square-root transform. `e` is the square root of
`1 - x²`, `f` its inverse, `A` the truncation of `f` and `B = m A - x A'/2`. -/
theorem series_truncation (m : ℕ) {e f A B G : PowerSeries ℂ} (he : e ^ 2 = 1 - PowerSeries.X ^ 2)
    (hef : e * f = 1) (hA : A = f + PowerSeries.X ^ (2*m+2) * G)
    (hB : PowerSeries.C 2 * B = PowerSeries.C (2*m : ℂ) * A - PowerSeries.X * PowerSeries.derivative (R := ℂ) A) :
    (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ A + 2 * (1 - PowerSeries.X ^ 2) * B
      - PowerSeries.C (2*m+1 : ℂ) * e := by
  set x : PowerSeries ℂ := PowerSeries.X with hx
  have hC2 : PowerSeries.C (2:ℂ) = 2 := map_ofNat _ 2
  have hCm : PowerSeries.C (2*m : ℂ) = 2 * (m : PowerSeries ℂ) := by
    rw [map_mul, map_natCast, hC2]
  have hCm1 : PowerSeries.C (2*m+1 : ℂ) = 2 * (m : PowerSeries ℂ) + 1 := by
    rw [map_add, map_one, hCm]
  rw [hC2, hCm] at hB
  rw [hCm1]
  have de : e * PowerSeries.derivative (R := ℂ) e = -x := by
    have h := congrArg (PowerSeries.derivative (R := ℂ)) he
    rw [pow_two, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, pow_two x,
      Derivation.leibniz, hx, PowerSeries.derivative_X] at h
    simp only [smul_eq_mul, mul_one, zero_sub] at h
    have h2 : (2:PowerSeries ℂ) ≠ 0 := by
      intro h0
      have := congrArg PowerSeries.constantCoeff h0
      rw [map_ofNat, map_zero] at this
      norm_num at this
    refine mul_left_cancel₀ h2 ?_
    try rw [← hx] at h
    linear_combination h
  have df : e * PowerSeries.derivative (R := ℂ) f + f * PowerSeries.derivative (R := ℂ) e = 0 := by
    have h := congrArg (PowerSeries.derivative (R := ℂ)) hef
    rwa [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have dA : ∃ K, x * PowerSeries.derivative (R := ℂ) A = x * PowerSeries.derivative (R := ℂ) f + x ^ (2*m+2) * K := by
    refine ⟨PowerSeries.C ((2*m+2 : ℕ) : ℂ) * G + x * PowerSeries.derivative (R := ℂ) G, ?_⟩
    rw [hA, map_add, Derivation.leibniz, PowerSeries.derivative_pow, hx, PowerSeries.derivative_X, ← hx]
    have e1 : 2*m+2-1 = 2*m+1 := by omega
    rw [e1, map_natCast, smul_eq_mul, smul_eq_mul, pow_succ x (2*m+1)]
    ring
  obtain ⟨K, hK⟩ := dA
  have main : f + 2 * (m:PowerSeries ℂ) * (1 - x ^ 2) * f - (1 - x ^ 2) * (x * PowerSeries.derivative (R := ℂ) f)
      - (2 * (m:PowerSeries ℂ) + 1) * e = 0 := by
    rw [← he]
    have k1 : e ^ 2 * f = e := by rw [pow_two, mul_assoc, hef, mul_one]
    have k2 : e ^ 2 * PowerSeries.derivative (R := ℂ) f = -(PowerSeries.derivative (R := ℂ) e) := by
      have : e ^ 2 * PowerSeries.derivative (R := ℂ) f = e * (e * PowerSeries.derivative (R := ℂ) f) := by ring
      rw [this, eq_neg_of_add_eq_zero_left df, mul_neg, ← mul_assoc, hef, one_mul]
    have k3 : PowerSeries.derivative (R := ℂ) e = -x * f := by
      have : PowerSeries.derivative (R := ℂ) e = (e * f) * PowerSeries.derivative (R := ℂ) e := by rw [hef, one_mul]
      rw [this]
      have : e * f * PowerSeries.derivative (R := ℂ) e = (e * PowerSeries.derivative (R := ℂ) e) * f := by ring
      rw [this, de]
    have k4 : f * (1 - x ^ 2) = e := by rw [← he, mul_comm, k1]
    have k5 : e ^ 2 * (x * PowerSeries.derivative (R := ℂ) f) = x * x * f := by
      rw [mul_left_comm, k2, k3]
      ring
    have k6 : 2 * (m:PowerSeries ℂ) * e ^ 2 * f = 2 * (m:PowerSeries ℂ) * e := by
      rw [mul_assoc, k1]
    rw [k5, k6]
    linear_combination k4
  refine ⟨G + 2 * (m:PowerSeries ℂ) * (1 - x ^ 2) * G - (1 - x ^ 2) * K, ?_⟩
  have hB' : 2 * (1 - x ^ 2) * B = (1 - x ^ 2) * (2 * (m:PowerSeries ℂ) * A - x * PowerSeries.derivative (R := ℂ) A) := by
    rw [← hB]
    ring
  rw [hB', hK, hA]
  linear_combination main

end Series

/-- For a map with `b_1 = ... = b_(m-1) = 0` that omits `c`, the Faber coefficient of order `2m+1` of its
square-root transform is `(m + 1/2) b_(2m) + κ c^(2m+1)`, with `κ` depending on `m` only. -/
theorem faber_sqrt_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ g : ℂ → ℂ, Sigma g → (∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0) →
      ∀ c : ℂ, (∀ z ∈ exterior, g z ≠ c) →
        ‖((m:ℂ) + 1/2) * forwardCoeff g (2*m) + κ * c ^ (2*m+1)‖ ≤ 1 := by
  have h0m : (0:ℂ) ∈ disc := mem_disc_of_norm_lt (by simp)
  -- the square root of `1 - x²`
  have h1a : AnalyticOnNhd ℂ (fun t : ℂ => 1 - t ^ 2) disc := fun t _ =>
    analyticAt_const.sub (analyticAt_id.pow 2)
  obtain ⟨s1, hs1, hs10, hs1sq⟩ := analytic_sqrt_disc h1a (fun t ht h => by
    have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    have h2 : t ^ 2 = 1 := (sub_eq_zero.mp h).symm
    have := congrArg (‖·‖) h2
    simp only [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero).ne) (by norm_num)
  have hs1a := hs1 0 h0m
  set e : PowerSeries ℂ := taylorSeries s1 with he
  have esq : e ^ 2 = 1 - PowerSeries.X ^ 2 := by
    rw [he, ← taylorSeries_pow hs1a, ← taylorSeries_one, ← taylorSeries_X_pow,
      ← taylorSeries_sub analyticAt_const (show AnalyticAt ℂ (fun t : ℂ => t ^ 2) 0 from analyticAt_id.pow 2)]
    exact taylorSeries_congr (Filter.eventuallyEq_of_mem (isOpen_disc'.mem_nhds h0m) hs1sq)
  have e0 : PowerSeries.constantCoeff e = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, he, coeff_taylorSeries, taylorCoeff_zero,
      hs10]
  set f : PowerSeries ℂ := e⁻¹ with hf
  have hef : e * f = 1 := PowerSeries.mul_inv_cancel e (by rw [e0]; exact one_ne_zero)
  have feven : ∀ j, Odd j → PowerSeries.coeff j f = 0 := by
    intro j hj
    have eneg : PowerSeries.rescale (-1 : ℂ) e = e := by
      refine series_sqrt_unique ?_ ?_ e0
      · rw [← map_pow, esq, map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
        norm_num
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, e0, pow_zero, one_mul]
    have fneg : PowerSeries.rescale (-1 : ℂ) f = f := by
      have h1 : e * PowerSeries.rescale (-1 : ℂ) f = 1 := by
        conv_lhs => rw [← eneg]
        rw [← map_mul, hef, map_one]
      calc PowerSeries.rescale (-1 : ℂ) f = (f * e) * PowerSeries.rescale (-1 : ℂ) f := by
            rw [mul_comm f, hef, one_mul]
        _ = f := by rw [mul_assoc, h1, mul_one]
    have := congrArg (PowerSeries.coeff j) fneg
    rw [PowerSeries.coeff_rescale, hj.neg_one_pow, neg_one_mul] at this
    linear_combination (-(1:ℂ)/2) * this
  set α : ℕ → ℂ := fun j => PowerSeries.coeff (2*j) f with hα
  set A1 : PowerSeries ℂ := ∑ j ∈ range (m+1), PowerSeries.C (α j) * PowerSeries.X ^ (2*j) with hA1
  set B1 : PowerSeries ℂ := ∑ j ∈ range (m+1),
    PowerSeries.C (α j * ((m:ℂ) - j)) * PowerSeries.X ^ (2*j) with hB1
  have trunc : (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ A1 - f := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, hA1, map_sum]
    simp only [PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
    · rw [sum_eq_single k]
      · rw [ite_eq_left (by omega), hα]
        simp only [two_mul, hk, sub_self]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [feven d hodd, sub_zero]
      refine sum_eq_zero fun j _ => ite_eq_right fun h => ?_
      exact Nat.not_odd_iff_even.mpr (even_two_mul j) (h ▸ hodd)
  obtain ⟨G, hG⟩ := trunc
  have hAf : A1 = f + PowerSeries.X ^ (2*m+2) * G := by rw [← hG]; ring
  have hBA : PowerSeries.C (2:ℂ) * B1 = PowerSeries.C (2*m : ℂ) * A1
      - PowerSeries.X * PowerSeries.derivative (R := ℂ) A1 := by
    have dX : PowerSeries.X * PowerSeries.derivative (R := ℂ) A1
        = ∑ j ∈ range (m+1), PowerSeries.C (α j * (2*j : ℕ)) * PowerSeries.X ^ (2*j) := by
      rw [hA1, map_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, map_mul, map_natCast]
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      have : (PowerSeries.X : PowerSeries ℂ) ^ (2*j)
          = PowerSeries.X * PowerSeries.X ^ (2*j-1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]
      ring
    rw [dX, hB1, hA1, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sub_mul, ← map_sub]
    congr 2
    push_cast
    ring
  have key1 := series_truncation m esq hef hAf hBA
  have hκ : PowerSeries.coeff (4*m+2) (e * A1) ≠ 0 := by
    have ode (u : PowerSeries ℂ) (n : ℕ) (a : ℂ)
        (h : PowerSeries.derivative (R := ℂ) u * (1 - PowerSeries.X ^ 2)
          = PowerSeries.C a * (PowerSeries.X * u)) :
        PowerSeries.coeff (n+2) u * (n+2) = PowerSeries.coeff n u * ((n:ℂ) + a) := by
      have h1 := congrArg (PowerSeries.coeff (n+1)) h
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h1
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [ite_eq_right (by omega), sub_zero] at h1
        push_cast at h1 ⊢
        linear_combination h1
      · rw [ite_eq_left (by omega), PowerSeries.coeff_derivative, show n+1-2+1 = n by omega] at h1
        have e2 : ((n+1-2 : ℕ) : ℂ) + 1 = n := by
          have : n+1-2+1 = n := by omega
          exact_mod_cast this
        rw [e2] at h1
        push_cast at h1 ⊢
        linear_combination h1
    have de : PowerSeries.derivative (R := ℂ) e * e = -PowerSeries.X := by
      have h := congrArg (PowerSeries.derivative (R := ℂ)) esq
      rw [PowerSeries.derivative_pow, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_pow,
        PowerSeries.derivative_X] at h
      have two : (2 : PowerSeries ℂ) ≠ 0 := fun h2 => by
        have h3 := congrArg PowerSeries.constantCoeff h2
        rw [map_ofNat, map_zero] at h3
        exact two_ne_zero h3
      have h2 : (2 : PowerSeries ℂ) * (PowerSeries.derivative (R := ℂ) e * e) = 2 * (-PowerSeries.X) := by
        simp only [Nat.cast_ofNat, show (2-1 : ℕ) = 1 by rfl, pow_one] at h
        linear_combination h
      exact mul_left_cancel₀ two h2
    have odee : PowerSeries.derivative (R := ℂ) e * (1 - PowerSeries.X ^ 2)
        = PowerSeries.C (-1) * (PowerSeries.X * e) := by
      rw [map_neg, map_one, ← esq]
      linear_combination e * de
    have odef : PowerSeries.derivative (R := ℂ) f * (1 - PowerSeries.X ^ 2)
        = PowerSeries.C 1 * (PowerSeries.X * f) := by
      have h := congrArg (PowerSeries.derivative (R := ℂ)) hef
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      rw [map_one, one_mul, ← esq]
      linear_combination e * h - f * de
    have erec (n : ℕ) := ode e n (-1) odee
    have frec (n : ℕ) := ode f n 1 odef
    have f00 : PowerSeries.coeff 0 f = 1 := by
      have h := congrArg PowerSeries.constantCoeff hef
      rw [map_mul, e0, one_mul, map_one] at h
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have fpos : ∀ k, ∃ x : ℝ, 0 < x ∧ PowerSeries.coeff (2*k) f = (x:ℂ) := by
      intro k
      induction k with
      | zero => exact ⟨1, one_pos, by rw [mul_zero, f00, Complex.ofReal_one]⟩
      | succ k ih =>
        obtain ⟨x, hx, hv⟩ := ih
        refine ⟨x * (2*k+1) / (2*k+2), by positivity, ?_⟩
        have h := frec (2*k)
        rw [hv] at h
        have hne : ((2*k+2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*k+2 : ℝ) ≠ 0)
        rw [show 2*(k+1) = 2*k+2 by ring, Complex.ofReal_div, eq_div_iff hne]
        push_cast at h ⊢
        linear_combination h
    have eneg : ∀ k, ∃ y : ℝ, 0 < y ∧ PowerSeries.coeff (2*(k+1)) e = -(y:ℂ) := by
      intro k
      induction k with
      | zero =>
        refine ⟨1/2, by norm_num, ?_⟩
        have h := erec 0
        have e00 : PowerSeries.coeff 0 e = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, e0]
        rw [e00] at h
        norm_num at h ⊢
        linear_combination (1/2:ℂ) * h
      | succ k ih =>
        obtain ⟨y, hy, hv⟩ := ih
        refine ⟨y * (2*k+1) / (2*k+4), by positivity, ?_⟩
        have h := erec (2*k+2)
        rw [show 2*k+2 = 2*(k+1) by ring, hv] at h
        have hne : ((2*k+4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*k+4 : ℝ) ≠ 0)
        rw [show 2*(k+1+1) = 2*(k+1)+2 by ring, Complex.ofReal_div, ← neg_div, eq_div_iff hne]
        push_cast at h ⊢
        linear_combination h
    choose x hx hxv using fpos
    choose y hy hyv using eneg
    have val : PowerSeries.coeff (4*m+2) (e * A1)
        = -((∑ j ∈ range (m+1), x j * y (2*m - j) : ℝ) : ℂ) := by
      rw [hA1, mul_sum, map_sum, Complex.ofReal_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega),
        show 4*m+2 - 2*j = 2*(2*m - j + 1) by omega, hyv, hα]
      simp only [hxv]
      push_cast
      ring
    rw [val, neg_ne_zero, Complex.ofReal_ne_zero]
    exact (sum_pos (fun j _ => mul_pos (hx j) (hy _)) ⟨0, Finset.mem_range.mpr (by omega)⟩).ne'
  refine ⟨PowerSeries.coeff (4*m+2) (e * A1), hκ, fun g hg hgap c hc => ?_⟩
  obtain ⟨h, s, hh, hs, hs0, hssq, hinv⟩ := sqrt_transform hg hc
  have hsa := hs 0 h0m
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  set p := profile g with hp
  have hpa := profile_analytic_zero hg
  set q : ℂ → ℂ := fun t => p (t ^ 2) with hq
  have hqa : AnalyticAt ℂ q 0 := hpa.comp_of_eq (analyticAt_id.pow 2) (by simp)
  have hqd : AnalyticOnNhd ℂ q disc := by
    intro t ht
    have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    refine (hg.regular (t ^ 2) (mem_disc_of_norm_lt ?_)).comp_of_eq (analyticAt_id.pow 2) rfl
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
  set P : ℂ[X] := Polynomial.X * ∑ j ∈ range (m+1),
    Polynomial.C (α j * c ^ j) * (Polynomial.X ^ 2 + Polynomial.C c) ^ (m - j) with hP
  set V : ℂ → ℂ := fun t => s t * ∑ j ∈ range (m+1), α j * c ^ j * (t ^ (2*j) * q t ^ (m - j)) with hV
  have hVa : AnalyticOnNhd ℂ V disc := by
    intro t ht
    refine (hs t ht).mul ?_
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    exact (analyticAt_id.pow _).mul ((hqd t ht).pow _)
  have rep : ∀ t ∈ disc, t ≠ 0 → t ^ (2*m+1) * P.eval (h t⁻¹) = V t := by
    intro t ht h0
    have hsq : (t⁻¹ * s t) ^ 2 + c = q t * (t ^ 2)⁻¹ := by
      rw [mul_pow, hssq t ht]
      simp only [hq, hp]
      field_simp
      ring
    rw [hinv, hP, hV]
    simp only [eval_mul, eval_X, eval_finsetSum, eval_C, eval_pow, eval_add, hsq]
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e1 : t ^ (2*m+1) = t * t ^ (2*j) * (t ^ 2) ^ (m - j) := by
      rw [← pow_mul, mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      omega
    have e2 : (t ^ 2) ^ (m-j) * ((t ^ 2)⁻¹) ^ (m-j) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 h0), one_pow]
    rw [e1, mul_pow]
    calc t * t ^ (2*j) * (t ^ 2) ^ (m - j)
          * (t⁻¹ * s t * (α j * c ^ j * (q t ^ (m - j) * ((t ^ 2)⁻¹) ^ (m - j))))
        = (t * t⁻¹) * ((t ^ 2) ^ (m-j) * ((t ^ 2)⁻¹) ^ (m-j))
            * (s t * (α j * c ^ j * (t ^ (2*j) * q t ^ (m - j)))) := by ring
      _ = s t * (α j * c ^ j * (t ^ (2*j) * q t ^ (m - j))) := by
          rw [mul_inv_cancel₀ h0, e2, one_mul, one_mul]
  -- the series identities
  set S : PowerSeries ℂ := taylorSeries s with hS
  set Sc : PowerSeries ℂ := PowerSeries.rescale d e with hSc
  set A : PowerSeries ℂ := PowerSeries.rescale d A1 with hA
  set B : PowerSeries ℂ := PowerSeries.rescale d B1 with hB
  set D : PowerSeries ℂ := taylorSeries q - 1 with hD
  have rX : ∀ k, PowerSeries.rescale d ((PowerSeries.X : PowerSeries ℂ) ^ k)
      = PowerSeries.C (d ^ k) * PowerSeries.X ^ k := by
    intro k
    rw [map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
  have rsum : ∀ w : ℕ → ℂ, PowerSeries.rescale d
        (∑ j ∈ range (m+1), PowerSeries.C (w j) * PowerSeries.X ^ (2*j))
      = ∑ j ∈ range (m+1), PowerSeries.C (w j * c ^ j) * PowerSeries.X ^ (2*j) := by
    intro w
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    have hCr : PowerSeries.rescale d (PowerSeries.C (w j)) = PowerSeries.C (w j) := by
      ext k
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
    rw [map_mul, hCr, rX, pow_mul, hd, map_mul, mul_assoc]
  have qgap : (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ D ∧
      PowerSeries.coeff (4*m+2) D = forwardCoeff g (2*m) := by
    have Dc : ∀ n, PowerSeries.coeff n D
        = (if Even n then taylorCoeff p (n/2) else 0) - if n = 0 then 1 else 0 := by
      intro n
      rw [hD, map_sub, coeff_taylorSeries, hq, taylorCoeff_comp_sq hpa, PowerSeries.coeff_one]
    constructor
    · rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [Dc]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, ite_eq_left Even.zero, ite_eq_left rfl, Nat.zero_div, hp, profile_taylor_zero,
          sub_self]
      · rw [ite_eq_right h0.ne', sub_zero]
        split_ifs with hev
        · obtain ⟨k, hk⟩ := hev
          have hk2 : n / 2 = k := by omega
          rw [hk2]
          obtain ⟨i, hi⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          rw [hi, hp]
          rcases Nat.eq_zero_or_pos i with h | h
          · rw [h, zero_add, profile_taylor_one hg]
          · rw [profile_taylor_succ]
            exact hgap i h (by omega)
        · rfl
    · rw [Dc, ite_eq_left ⟨2*m+1, by ring⟩, ite_eq_right (by omega), sub_zero,
        show (4*m+2)/2 = 2*m+1 by omega, hp, profile_taylor_succ]
  obtain ⟨hDdvd, hDc⟩ := qgap
  have Scsq : Sc ^ 2 = PowerSeries.rescale d (1 - PowerSeries.X ^ 2) := by
    rw [hSc, ← map_pow, esq]
  have Ssq : S ^ 2 = Sc ^ 2 + D := by
    have h1 : S ^ 2 = taylorSeries q - PowerSeries.C c * PowerSeries.X ^ 2 := by
      rw [hS, ← taylorSeries_pow hsa, ← taylorSeries_X_pow, ← taylorSeries_const_mul,
        ← taylorSeries_sub hqa (show AnalyticAt ℂ (fun t : ℂ => c * t ^ 2) 0 from
          analyticAt_const.mul (analyticAt_id.pow 2))]
      exact taylorSeries_congr (Filter.eventuallyEq_of_mem (isOpen_disc'.mem_nhds h0m) hssq)
    rw [h1, Scsq, map_sub, map_one, rX, hd, hD]
    ring
  have Sc0 : PowerSeries.constantCoeff Sc = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSc, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, e0, pow_zero, one_mul]
  have S0 : PowerSeries.constantCoeff S = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, coeff_taylorSeries, taylorCoeff_zero,
      hs0]
  have Edvd : (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣
      A + 2 * Sc ^ 2 * B - PowerSeries.C (2*m+1 : ℂ) * Sc := by
    have hC : PowerSeries.rescale d (PowerSeries.C (2*m+1 : ℂ)) = PowerSeries.C (2*m+1 : ℂ) := by
      ext k
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
    have e1 : PowerSeries.rescale d (A1 + 2 * (1 - PowerSeries.X ^ 2) * B1
          - PowerSeries.C (2*m+1 : ℂ) * e) = A + 2 * Sc ^ 2 * B - PowerSeries.C (2*m+1 : ℂ) * Sc := by
      rw [map_sub, map_add, map_mul, map_mul, map_mul, map_ofNat, hC, ← Scsq]
    rw [← e1]
    obtain ⟨K, hK⟩ := key1
    refine ⟨PowerSeries.C (d ^ (2*m+2)) * PowerSeries.rescale d K, ?_⟩
    rw [hK, map_mul, rX]
    ring
  have Sum : ∀ k : ℕ, ∃ R : PowerSeries ℂ, (1 + D) ^ k = 1 + (k:PowerSeries ℂ) * D + D ^ 2 * R := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨(k:PowerSeries ℂ) + R * (1 + D), ?_⟩
      rw [pow_succ, hR]
      push_cast
      ring
  choose Rr hRr using Sum
  have TV : taylorSeries V = S * (A + B * D + D ^ 2 * ∑ j ∈ range (m+1),
      PowerSeries.C (α j * c ^ j) * PowerSeries.X ^ (2*j) * Rr (m - j)) := by
    have term : ∀ j, AnalyticAt ℂ (fun t => α j * c ^ j * (t ^ (2*j) * q t ^ (m - j))) 0 := fun j =>
      analyticAt_const.mul ((analyticAt_id.pow _).mul (hqa.pow _))
    have hsumA : AnalyticAt ℂ (fun t => ∑ j ∈ range (m+1),
        α j * c ^ j * (t ^ (2*j) * q t ^ (m - j))) 0 := Finset.analyticAt_fun_sum _ fun j _ => term j
    rw [hV, taylorSeries_mul hsa hsumA, taylorSeries_sum _ (fun j _ => term j), ← hS]
    congr 1
    have hAs : A = ∑ j ∈ range (m+1), PowerSeries.C (α j * c ^ j) * PowerSeries.X ^ (2*j) := by
      rw [hA, hA1, rsum]
    have hBs : B = ∑ j ∈ range (m+1),
        PowerSeries.C (α j * c ^ j) * PowerSeries.X ^ (2*j) * ((m - j : ℕ) : PowerSeries ℂ) := by
      rw [hB, hB1, rsum (fun j => α j * ((m:ℂ) - j))]
      refine sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : α j * ((m:ℂ) - j) * c ^ j = (α j * c ^ j) * ((m - j : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]
        ring
      rw [this, map_mul, map_natCast]
      ring
    rw [hAs, hBs, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hq1 : taylorSeries q = 1 + D := by rw [hD]; ring
    have hqk : AnalyticAt ℂ (fun t => q t ^ (m - j)) 0 := hqa.pow _
    have hxk : AnalyticAt ℂ (fun t : ℂ => t ^ (2*j)) 0 := by
      exact analyticAt_id.pow _
    have hxq : AnalyticAt ℂ (fun t => t ^ (2*j) * q t ^ (m - j)) 0 := hxk.mul hqk
    rw [taylorSeries_const_mul, taylorSeries_mul hxk hqk, taylorSeries_X_pow, taylorSeries_pow hqa,
      hq1, hRr]
    ring
  have main : (PowerSeries.X : PowerSeries ℂ) ^ (4*m+3) ∣
      taylorSeries V - Sc * A - PowerSeries.C ((m:ℂ) + 1/2) * D := by
    have unit : IsUnit (S + Sc) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, S0, Sc0]
      exact IsUnit.mk0 _ (by norm_num)
    set Δ := S - Sc with hΔ
    have hDΔ : D = Δ * (2 * Sc + Δ) := by
      rw [hΔ]
      linear_combination -Ssq
    have hΔdvd : (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ Δ := by
      have : D = Δ * (S + Sc) := by rw [hDΔ, hΔ]; ring
      rw [this] at hDdvd
      exact unit.dvd_mul_right.mp hDdvd
    have big : ∀ a b : PowerSeries ℂ, (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ a →
        (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ b →
        (PowerSeries.X : PowerSeries ℂ) ^ (4*m+3) ∣ a * b := by
      intro a b ha hb
      refine (pow_dvd_pow _ (by omega : 4*m+3 ≤ (2*m+2) + (2*m+2))).trans ?_
      rw [pow_add]
      exact mul_dvd_mul ha hb
    have hC : PowerSeries.C (2*m+1 : ℂ) = 2 * PowerSeries.C ((m:ℂ) + 1/2) := by
      rw [← map_ofNat (PowerSeries.C : ℂ →+* PowerSeries ℂ) 2, ← map_mul]
      congr 1
      ring
    set K := PowerSeries.C ((m:ℂ) + 1/2) with hK
    set W := ∑ j ∈ range (m+1),
      PowerSeries.C (α j * c ^ j) * PowerSeries.X ^ (2*j) * Rr (m - j) with hW
    have hSΔ : S = Sc + Δ := by rw [hΔ]; ring
    have split : taylorSeries V - Sc * A - K * D
        = Δ * (A + 2 * Sc ^ 2 * B - PowerSeries.C (2*m+1 : ℂ) * Sc)
          + Δ * Δ * (Sc * B - K) + (Δ * D) * B + (D * D) * (S * W) := by
      rw [TV, hC, hSΔ]
      linear_combination (Sc * B - K) * hDΔ
    rw [split]
    have hDd := hDdvd
    refine dvd_add (dvd_add (dvd_add (big _ _ hΔdvd Edvd) ?_) ?_) ?_
    · exact (big _ _ hΔdvd hΔdvd).mul_right _
    · exact (big _ _ hΔdvd hDd).mul_right _
    · exact (big _ _ hDd hDd).mul_right _
  have ScA : (PowerSeries.X : PowerSeries ℂ) ^ (2*m+2) ∣ Sc * A - 1 := by
    have h1 : Sc * A - 1 = PowerSeries.rescale d (e * A1 - 1) := by
      rw [map_sub, map_mul, map_one]
    have h2 : e * A1 - 1 = PowerSeries.X ^ (2*m+2) * (e * G) := by
      rw [hAf, mul_add, hef]
      ring
    rw [h1, h2, map_mul, rX]
    exact ⟨PowerSeries.C (d ^ (2*m+2)) * PowerSeries.rescale d (e * G), by ring⟩
  have coeffV : ∀ k < 4*m+3, taylorCoeff V k
      = PowerSeries.coeff k (Sc * A) + ((m:ℂ) + 1/2) * PowerSeries.coeff k D := by
    intro k hk
    have := (PowerSeries.X_pow_dvd_iff.mp main) k hk
    rw [map_sub, map_sub, PowerSeries.coeff_C_mul, coeff_taylorSeries] at this
    linear_combination this
  have low : ∀ k ≤ 2*m+1, taylorCoeff V k = if k = 0 then 1 else 0 := by
    intro k hk
    have h1 := (PowerSeries.X_pow_dvd_iff.mp ScA) k (by omega)
    have h2 := (PowerSeries.X_pow_dvd_iff.mp hDdvd) k (by omega)
    rw [map_sub, PowerSeries.coeff_one, sub_eq_zero] at h1
    rw [coeffV k (by omega), h1, h2, mul_zero, add_zero]
  have bound := faber_coefficient_le hh P (n := 2*m+1) (by omega) hVa rep
    (by rw [low 0 (by omega), ite_eq_left rfl])
    (fun k hk hkn => by rw [low k hkn, ite_eq_right (by omega)])
  have top : taylorCoeff V (2*(2*m+1)) = ((m:ℂ) + 1/2) * forwardCoeff g (2*m)
      + PowerSeries.coeff (4*m+2) (e * A1) * c ^ (2*m+1) := by
    rw [show 2*(2*m+1) = 4*m+2 by ring, coeffV _ (by omega), hDc, hSc, hA, ← map_mul,
      PowerSeries.coeff_rescale]
    have : d ^ (4*m+2) = c ^ (2*m+1) := by
      rw [← hd, ← pow_mul]
      congr 1
      ring
    rw [this]
    ring
  rwa [top] at bound

/-- A closed curve with mean zero meets every half-plane of the form `Re(z₀ w^n) ≥ 0`. -/
theorem exists_aligned_power {γ : ℝ → ℂ} (hγ : Continuous γ) (hmean : ∫ θ in (-π)..π, γ θ = 0)
    {n : ℕ} (hn : 1 ≤ n) (z0 : ℂ) : ∃ θ, 0 ≤ (z0 * γ θ ^ n).re := by
  by_contra hcon
  push Not at hcon
  set w : ℝ → ℂ := fun θ => -(z0 * γ θ ^ n) with hw
  have wre : ∀ θ, 0 < (w θ).re := fun θ => by
    have := hcon θ
    simp only [hw, neg_re]
    linarith
  have wne : ∀ θ, w θ ≠ 0 := fun θ h => by
    have := wre θ
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  have z0ne : z0 ≠ 0 := fun h => wne 0 (by simp [hw, h])
  have γne : ∀ θ, γ θ ≠ 0 := fun θ h => wne θ (by
    simp only [hw, h, zero_pow (by omega : n ≠ 0), mul_zero, neg_zero])
  have hwc : Continuous w := (continuous_const.mul (hγ.pow n)).neg
  set ψ : ℝ → ℝ := fun θ => (w θ).arg / n with hψ
  have hψc : Continuous ψ := by
    refine Continuous.div_const (continuous_iff_continuousAt.mpr fun θ => ?_) _
    exact (continuousAt_arg (Or.inl (wre θ))).comp hwc.continuousAt
  set ω : ℝ → ℂ := fun θ => γ θ / ((‖γ θ‖ : ℂ) * exp (ψ θ * I)) with hω
  have den : ∀ θ, (‖γ θ‖ : ℂ) * exp (ψ θ * I) ≠ 0 := fun θ =>
    mul_ne_zero (by exact_mod_cast (norm_pos_iff.mpr (γne θ)).ne') (exp_ne_zero _)
  have hωc : Continuous ω :=
    hγ.div ((continuous_ofReal.comp hγ.norm).mul
      (((continuous_ofReal.comp hψc).mul continuous_const).cexp)) den
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have root : ∀ θ, ω θ ^ n = -(‖z0‖ : ℂ) / z0 := by
    intro θ
    have e1 : exp (ψ θ * I) ^ n = exp ((w θ).arg * I) := by
      rw [← exp_nat_mul]
      congr 1
      simp only [hψ]
      push_cast
      field_simp
    have e2 : w θ = ((‖z0‖ * ‖γ θ‖ ^ n : ℝ) : ℂ) * exp ((w θ).arg * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (w θ)]
      congr 2
      simp only [hw, norm_neg, norm_mul, norm_pow]
    have hn' : (‖γ θ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr (γne θ)).ne'
    have e3 : γ θ ^ n = -(w θ) / z0 := by
      simp only [hw, neg_neg]
      field_simp
    simp only [hω]
    rw [div_pow, mul_pow, e1, e3]
    conv_lhs => arg 1; arg 1; arg 1; rw [e2]
    push_cast
    field_simp
  have const : ∀ θ, ω θ = ω 0 := by
    intro θ
    have hfin : (range ω).Finite := by
      have hp : (Polynomial.X ^ n - Polynomial.C (-(‖z0‖ : ℂ) / z0) : ℂ[X]) ≠ 0 :=
        X_pow_sub_C_ne_zero (by omega) _
      refine (finite_setOf_isRoot hp).subset ?_
      rintro _ ⟨x, rfl⟩
      change (Polynomial.X ^ n - Polynomial.C (-(‖z0‖ : ℂ) / z0) : ℂ[X]).IsRoot (ω x)
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, root, sub_self]
    have hsub : (range ω).Subsingleton := by
      by_contra h
      rw [Set.not_subsingleton_iff] at h
      exact (isPreconnected_range hωc).infinite_of_nontrivial h hfin
    exact hsub (mem_range_self θ) (mem_range_self 0)
  have ω1 : ‖ω 0‖ = 1 := by
    simp only [hω, norm_div, norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact div_self (norm_pos_iff.mpr (γne 0)).ne'
  have value : ∀ θ, (γ θ * conj (ω 0)).re = ‖γ θ‖ * Real.cos (ψ θ) := by
    intro θ
    have e : γ θ = ω 0 * ((‖γ θ‖ : ℂ) * exp (ψ θ * I)) := by
      rw [← const θ]
      simp only [hω]
      rw [div_mul_cancel₀ _ (den θ)]
    have h1 : ω 0 * conj (ω 0) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, ω1]
      norm_num
    have h2 : γ θ * conj (ω 0) = (‖γ θ‖ : ℂ) * exp (ψ θ * I) := by
      conv_lhs => rw [e]
      linear_combination ((‖γ θ‖ : ℂ) * exp (ψ θ * I)) * h1
    rw [h2, re_ofReal_mul, exp_ofReal_mul_I_re]
  have pos : ∀ θ, 0 < (γ θ * conj (ω 0)).re := by
    intro θ
    rw [value]
    refine mul_pos (norm_pos_iff.mpr (γne θ)) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 : |(w θ).arg| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (wre θ))
    have h2 : |ψ θ| < π / 2 := by
      simp only [hψ]
      rw [abs_div, Nat.abs_cast]
      exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by exact_mod_cast hn)) h1
    exact abs_lt.mp h2
  have hint : ∫ θ in (-π)..π, (γ θ * conj (ω 0)).re = 0 := by
    have h1 : IntervalIntegrable (fun θ => γ θ * conj (ω 0)) volume (-π) π :=
      (hγ.mul continuous_const).intervalIntegrable _ _
    have h2 := reCLM.intervalIntegral_comp_comm h1
    simp only [reCLM_apply] at h2
    rw [h2, intervalIntegral.integral_mul_const, hmean, zero_mul, zero_re]
  have hpos : 0 < ∫ θ in (-π)..π, (γ θ * conj (ω 0)).re :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((continuous_re.comp (hγ.mul continuous_const)).intervalIntegrable _ _) pos
      (by linarith [Real.pi_pos])
  linarith

/-- The mean of a map of the class over a circle is zero. -/
theorem sigma_circle_mean (hg : Sigma g) {r : ℝ} (hr : 1 < r) :
    ∫ θ in (-π)..π, g ((r:ℂ) * exp (θ * I)) = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set E := outerRemainder g with hE
  have hEa := outerRemainder_analytic hg
  set ρ : ℝ := r⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.mpr hr0
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hr
  have mem : ∀ θ : ℝ, (ρ:ℂ) * exp (θ * I) ∈ disc := fun θ => by
    refine mem_disc_of_norm_lt ?_
    rw [norm_circle hρ0]
    exact hρ1
  have hcE : Continuous fun θ : ℝ => E ((ρ:ℂ) * exp (θ * I)) :=
    hEa.continuousOn.comp_continuous (by fun_prop) mem
  have hE0 : E 0 = 0 := by
    rw [hE, outerRemainder, dslope_same, hg.centered]
  have mean : ∫ θ in (0:ℝ)..2*π, E ((ρ:ℂ) * exp (θ * I)) = 0 := by
    have hd : DiffContOnCl ℂ E (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ0.ne']
      refine hEa.differentiableOn.mono fun z hz => mem_disc_of_norm_lt ?_
      rw [mem_closedBall_zero_iff] at hz
      exact lt_of_le_of_lt hz hρ1
    have h := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ0)
    simp only [sub_zero, hE0, smul_zero] at h
    have h2 : (∮ z in C(0, ρ), z⁻¹ • E z) = I * ∫ θ in (0:ℝ)..2*π, E ((ρ:ℂ) * exp (θ * I)) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, circleMap_zero, smul_eq_mul]
      have hne : (ρ:ℂ) * exp (θ * I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hρ0.ne') (exp_ne_zero _)
      field_simp
      exact mul_div_cancel_left₀ _ (by exact_mod_cast hρ0.ne')
    rw [h2] at h
    exact (mul_eq_zero.mp h).resolve_left I_ne_zero
  have per : Function.Periodic (fun θ : ℝ => E ((ρ:ℂ) * exp (θ * I))) (2*π) := by
    intro θ
    simp only
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  have mean' : ∫ θ in (-π)..π, E ((ρ:ℂ) * exp (θ * I)) = 0 := by
    have h := per.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2*π = π by ring, zero_add] at h
    rw [h]
    exact mean
  have split : ∀ θ : ℝ, g ((r:ℂ) * exp (θ * I))
      = (r:ℂ) * exp (θ * I) + E ((ρ:ℂ) * exp (((-θ : ℝ) : ℂ) * I)) := by
    intro θ
    have hz : 1 < ‖(r:ℂ) * exp (θ * I)‖ := by rwa [norm_circle hr0]
    rw [outer_eq (g := g) hz, ← hE, hρ, mul_inv, ← exp_neg]
    push_cast
    rw [neg_mul]
  simp only [split]
  have c1 : Continuous fun θ : ℝ => (r:ℂ) * exp (θ * I) := by fun_prop
  have c2 : Continuous fun θ : ℝ => E ((ρ:ℂ) * exp (((-θ : ℝ) : ℂ) * I)) := hcE.comp continuous_neg
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg (fun θ : ℝ => E ((ρ:ℂ) * exp (θ * I))), neg_neg, mean',
    add_zero, intervalIntegral.integral_const_mul]
  have h1 := integral_character 1
  simp only [Int.cast_one, one_mul, one_ne_zero, ite_false] at h1
  rw [h1, mul_zero]

/-- The Jenkins-Duren bound: if `b_1 = ... = b_(m-1) = 0` then `|b_(2m)| ≤ 2/(2m+1)`. -/
theorem jenkins_duren (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0) :
    ‖forwardCoeff g (2*m)‖ ≤ 2/(2*(m:ℝ)+1) := by
  obtain ⟨κ, _, hκ⟩ := faber_sqrt_bound m hm
  have hK : ‖(m:ℂ) + 1/2‖ = (m:ℝ) + 1/2 := by
    have : (m:ℂ) + 1/2 = (((m:ℝ) + 1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have radius : ∀ r : ℝ, 1 < r → ‖forwardCoeff g (2*m)‖ ≤ 2/(2*(m:ℝ)+1) * r ^ (2*m+1) := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    set G := dilateMap g r with hG
    have hGs : Sigma G := hg.dilateMap hr
    have hGgap : ∀ k, 1 ≤ k → k < m → forwardCoeff G k = 0 := fun k h1 h2 => by
      rw [hG, forwardCoeff_dilateMap g hr, hgap k h1 h2, zero_div]
    set γ : ℝ → ℂ := fun θ => g ((r:ℂ) * exp (θ * I)) / (r:ℂ) with hγ
    have on : ∀ θ : ℝ, (r:ℂ) * exp (θ * I) ∈ exterior := fun θ => by
      change 1 < ‖(r:ℂ) * exp (θ * I)‖
      rwa [norm_circle hr0]
    have hγc : Continuous γ :=
      (hg.analytic.continuousOn.comp_continuous (by fun_prop) on).div_const _
    have hmean : ∫ θ in (-π)..π, γ θ = 0 := by
      simp only [hγ]
      rw [intervalIntegral.integral_div, sigma_circle_mean hg hr, zero_div]
    have omitted : ∀ θ, ∀ z ∈ exterior, G z ≠ γ θ := by
      intro θ z hz h
      have hrz : (r:ℂ) * z ∈ exterior := by
        change 1 < ‖(r:ℂ) * z‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact one_lt_mul_of_lt_of_le hr (le_of_lt hz)
      have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      have h1 : g ((r:ℂ) * z) = g ((r:ℂ) * exp (θ * I)) := by
        have := congrArg (· * (r:ℂ)) h
        simpa only [hG, dilateMap, hγ, div_mul_cancel₀ _ hrc] using this
      have h2 := mul_left_cancel₀ hrc (hg.univalent hrz (on θ) h1)
      have h3 : (1:ℝ) < ‖z‖ := hz
      rw [h2, Complex.norm_exp_ofReal_mul_I] at h3
      exact lt_irrefl _ h3
    set b := forwardCoeff G (2*m) with hb
    obtain ⟨θ, hθ⟩ := exists_aligned_power hγc hmean (n := 2*m+1) (by omega)
      (conj (((m:ℂ) + 1/2) * b) * κ)
    have h1 := hκ G hGs hGgap (γ θ) (omitted θ)
    have h2 : ‖((m:ℂ) + 1/2) * b‖ ≤ ‖((m:ℂ) + 1/2) * b + κ * γ θ ^ (2*m+1)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add]
      have h3 : (((m:ℂ) + 1/2) * b * conj (κ * γ θ ^ (2*m+1))).re
          = (conj (((m:ℂ) + 1/2) * b) * κ * γ θ ^ (2*m+1)).re := by
        rw [← conj_re]
        congr 1
        rw [map_mul, conj_conj, mul_assoc]
      rw [h3]
      linarith [normSq_nonneg (κ * γ θ ^ (2*m+1))]
    have h4 := h2.trans h1
    rw [norm_mul, hK, hb, hG, forwardCoeff_dilateMap g hr, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le] at h4
    have hp : 0 < r ^ (2*m+1) := pow_pos hr0 _
    rw [← mul_div_assoc, div_le_one hp] at h4
    have h5 : (0:ℝ) < 2*(m:ℝ)+1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h5]
    nlinarith
  have lim : Tendsto (fun r : ℝ => 2/(2*(m:ℝ)+1) * r ^ (2*m+1)) (𝓝[>] 1) (𝓝 (2/(2*(m:ℝ)+1))) := by
    have hc : Continuous fun r : ℝ => 2/(2*(m:ℝ)+1) * r ^ (2*m+1) := by fun_prop
    have := hc.tendsto 1
    rw [one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact radius r hr

/-- `|b_2| ≤ 2/3` for every map of the class. -/
theorem second_forward_coeff_le (hg : Sigma g) : ‖forwardCoeff g 2‖ ≤ 2/3 := by
  have h := jenkins_duren hg (m := 1) le_rfl (fun k h1 h2 => by omega)
  norm_num at h
  exact h

/-- The conjectured inequality at the order `2 m` for maps with `b_1 = ... = b_(m-1) = 0`. -/
theorem even_bound_of_vanishing (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0) :
    ‖inverseCoeff g (2*m)‖ ≤ sigmaBound (2*m) :=
  even_bound_of_gap hg hm hgap (jenkins_duren hg hm hgap)

/-- `|B_5| ≤ 7/9` when `b_1 = 0`. -/
theorem fifth_bound_of_first_zero (hg : Sigma g) (h1 : forwardCoeff g 1 = 0) :
    ‖inverseCoeff g 5‖ ≤ 7/9 := by
  refine fifth_bound_of_classical hg h1 ?_ (second_forward_coeff_le hg)
  have h := grunsky_order_five hg
  rw [h1] at h
  simpa using h

/-- Over the maps of the class with `b_1 = 0` the values of `B_5` fill the closed disk of radius `7/9`. -/
theorem fifth_range_of_class :
    {w : ℂ | ∃ g : ℂ → ℂ, Sigma g ∧ forwardCoeff g 1 = 0 ∧ inverseCoeff g 5 = w}
      = Metric.closedBall 0 (7/9) := by
  refine fifth_range fun g hg h1 => ⟨?_, second_forward_coeff_le hg⟩
  have h := grunsky_order_five hg
  rw [h1] at h
  simpa using h

end Springer
