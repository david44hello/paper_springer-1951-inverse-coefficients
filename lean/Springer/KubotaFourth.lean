/-
Kubota's sharp bound for the real part of the fourth coefficient of a map of the class whose first coefficient is
real and nonnegative, with the coefficients of every map attaining it. The proof uses the area inequality for the
square-root transform at an omitted value, chosen on a vertical line that the boundary of the image crosses.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.CoefficientBounds
public import Springer.EqualityCases
public import Springer.LowCoefficients

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex MeasureTheory Metric Finset Polynomial
open scoped Real Topology Polynomial
namespace Springer

variable {g : ℂ → ℂ}

/-! ### The inequality from an omitted value -/

/-- The area inequality for the square-root transform at an omitted value `c`, with the polynomial
`w^5 + (5c/2) w^3 + (...) w` whose splitting starts with `z^5 + l z`. -/
private theorem kubota_data (hg : Sigma g) {c : ℂ} (hc : ∀ z ∈ exterior, g z ≠ c) (l : ℂ) :
    ∃ H1 H3 H5 : ℂ, ‖H1‖^2 + 3*‖H3‖^2 + 5*‖H5‖^2 ≤ ‖l‖^2 + 5 ∧
      H1 = (20*forwardCoeff g 1*c + 40*forwardCoeff g 2 - 5*c^3 - 8*c*l)/16 ∧
      H3 = 5*forwardCoeff g 1^2/8 + 5*forwardCoeff g 1*c^2/16 + forwardCoeff g 1*l/2 + 5*forwardCoeff g 3/2
        - 15*c^4/128 - c^2*l/8 ∧
      5*H5 + l*H1 = -25*forwardCoeff g 1^2*c/8 + 25*forwardCoeff g 1*forwardCoeff g 2/2
        + 25*forwardCoeff g 1*c^3/16 + 5*forwardCoeff g 1*c*l/2 + 5*forwardCoeff g 2*l + 25*forwardCoeff g 4/2
        - 45*c^5/128 - 5*c^3*l/8 - c*l^2/2 := by
  have h0m : (0:ℂ) ∈ disc := by simp [disc]
  set b1 := forwardCoeff g 1 with hb1
  set b2 := forwardCoeff g 2 with hb2
  set b3 := forwardCoeff g 3 with hb3
  set b4 := forwardCoeff g 4 with hb4
  set A := profile g with hA
  have hAa : AnalyticOnNhd ℂ A disc := hg.regular
  have hAat : AnalyticAt ℂ A 0 := hAa 0 h0m
  set q : ℂ → ℂ := fun u => A u - c*u with hq
  have hqa : AnalyticOnNhd ℂ q disc := fun u hu => (hAa u hu).sub (analyticAt_const.mul analyticAt_id)
  have hqne (u : ℂ) (hu : u ∈ disc) : q u ≠ 0 := by
    by_cases h0 : u = 0
    · simp [hq, h0, hA]
    have hz : u⁻¹ ∈ exterior := by
      change 1 < ‖u⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
      simpa [disc] using hu
    have e : q u = u * (g u⁻¹ - c) := by
      simp only [hq, hA, profile, ite_eq_right h0]; ring
    rw [e]
    exact mul_ne_zero h0 (sub_ne_zero.mpr (hc _ hz))
  have hq0 : q 0 = 1 := by simp [hq, hA]
  obtain ⟨σ, hσ, σ00, hσsq⟩ := analytic_sqrt_disc hqa hqne hq0
  obtain ⟨h, s, hh, hs, hs0, hssq, hinv⟩ := sqrt_transform hg hc
  have h00 : (0:ℂ)^2 = 0 := by simp
  have hσsqa : AnalyticAt ℂ (fun t => σ (t^2)) 0 := (hσ 0 h0m).comp_of_eq (analyticAt_id.pow 2) h00
  have hsa := hs 0 h0m
  have hsmem (t : ℂ) (ht : t ∈ disc) : t^2 ∈ disc := by
    rw [disc, mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by simpa [disc] using ht) two_ne_zero
  have hsσ : ∀ᶠ t in 𝓝 (0:ℂ), s t = σ (t^2) := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℂ), s t + σ (t^2) ≠ 0 := by
      refine (hsa.add hσsqa).continuousAt.eventually_ne ?_
      simp only [Pi.add_apply, hs0, h00, σ00]
      norm_num
    have h2 : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ disc := isOpen_ball.mem_nhds h0m
    filter_upwards [h1, h2] with t ht htd
    have e : (s t - σ (t^2)) * (s t + σ (t^2)) = 0 := by
      have e1 := hssq t htd
      have e2 := hσsq _ (hsmem t htd)
      simp only [hq, hA] at e2
      linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ht)
  set p3 : ℂ := 5*c/2 with hp3
  set p1 : ℂ := -5*b1/2 + 15*c^2/8 + l with hp1
  set R : ℂ → ℂ := fun u => q u * q u + p3 * (u^1 * q u) + p1 * u^2 with hR
  set W : ℂ → ℂ := fun u => σ u * R u with hW
  have hqat : AnalyticAt ℂ q 0 := hqa 0 h0m
  have hRat : AnalyticAt ℂ R 0 :=
    ((hqat.mul hqat).add (analyticAt_const.mul ((analyticAt_id.pow 1).mul hqat))).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hσat : AnalyticAt ℂ σ 0 := hσ 0 h0m
  have hWat : AnalyticAt ℂ W 0 := hσat.mul hRat
  set V : ℂ → ℂ := fun t => s t^5 + p3 * t^2 * s t^3 + p1 * t^4 * s t with hV
  have hVa : AnalyticOnNhd ℂ V disc := fun t ht =>
    (((hs t ht).pow 5).add ((analyticAt_const.mul (analyticAt_id.pow 2)).mul ((hs t ht).pow 3))).add
      ((analyticAt_const.mul (analyticAt_id.pow 4)).mul (hs t ht))
  have hVW : V =ᶠ[𝓝 0] fun t => W (t^2) := by
    have h2 : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ disc := isOpen_ball.mem_nhds h0m
    filter_upwards [hsσ, h2] with t ht htd
    have e : q (t^2) = σ (t^2)^2 := (hσsq _ (hsmem t htd)).symm
    simp only [hV, hW, hR]
    rw [e, ht]
    ring
  have Vc (n : ℕ) : taylorCoeff V n = if Even n then taylorCoeff W (n/2) else 0 := by
    rw [taylorCoeff_congr hVW, taylorCoeff_comp_sq hWat]
  -- coefficients of `q`
  have qc (j : ℕ) : taylorCoeff q j = taylorCoeff A j - c * (if j = 1 then 1 else 0) := by
    have h1 : AnalyticAt ℂ (fun u : ℂ => c*u) 0 := analyticAt_const.mul analyticAt_id
    have e : (fun u : ℂ => c*u) = fun u => c*u^1 := by funext u; rw [pow_one]
    rw [hq, taylorCoeff_sub hAat h1, e, taylorCoeff_const_mul, taylorCoeff_pow]
  have q0c : taylorCoeff q 0 = 1 := by rw [taylorCoeff_zero, hq0]
  have q1c : taylorCoeff q 1 = -c := by rw [qc, hA, profile_taylor_one hg]; simp
  have q2c : taylorCoeff q 2 = b1 := by rw [qc, hA, profile_taylor_succ, ← hb1]; simp
  have q3c : taylorCoeff q 3 = b2 := by rw [qc, hA, profile_taylor_succ, ← hb2]; simp
  have q4c : taylorCoeff q 4 = b3 := by rw [qc, hA, profile_taylor_succ, ← hb3]; simp
  have q5c : taylorCoeff q 5 = b4 := by rw [qc, hA, profile_taylor_succ, ← hb4]; simp
  -- coefficients of the square root
  have sqc (j : ℕ) : ∑ i ∈ range (j+1), taylorCoeff σ i * taylorCoeff σ (j-i) = taylorCoeff q j := by
    rw [← taylorCoeff_mul hσat hσat]
    refine taylorCoeff_congr ?_ j
    filter_upwards [isOpen_ball.mem_nhds h0m] with u hu
    rw [← hσsq u hu, sq]
  have s0c : taylorCoeff σ 0 = 1 := by rw [taylorCoeff_zero, σ00]
  have s1c : taylorCoeff σ 1 = -c/2 := by
    have e := sqc 1
    simp [sum_range_succ, σ00, q1c] at e
    linear_combination (1/2:ℂ) * e
  have s2c : taylorCoeff σ 2 = (b1 - c^2/4)/2 := by
    have e := sqc 2
    simp [sum_range_succ, σ00, s1c, q2c] at e
    linear_combination (1/2:ℂ) * e
  have s3c : taylorCoeff σ 3 = (b2 + c*(b1 - c^2/4)/2)/2 := by
    have e := sqc 3
    simp [sum_range_succ, σ00, s1c, s2c, q3c] at e
    linear_combination (1/2:ℂ) * e
  set t3 : ℂ := (b2 + c*(b1 - c^2/4)/2)/2 with ht3
  set t4 : ℂ := (b3 + c*t3 - ((b1 - c^2/4)/2)^2)/2 with ht4
  have s4c : taylorCoeff σ 4 = t4 := by
    have e := sqc 4
    simp [sum_range_succ, σ00, s1c, s2c, s3c, q4c] at e
    rw [ht4]
    linear_combination (1/2:ℂ) * e
  set t5 : ℂ := (b4 + c*t4 - 2*((b1 - c^2/4)/2)*t3)/2 with ht5
  have s5c : taylorCoeff σ 5 = t5 := by
    have e := sqc 5
    simp [sum_range_succ, σ00, s1c, s2c, s3c, s4c, q5c] at e
    rw [ht5]
    linear_combination (1/2:ℂ) * e
  -- coefficients of `R`
  have Rc (j : ℕ) : taylorCoeff R j = (∑ i ∈ range (j+1), taylorCoeff q i * taylorCoeff q (j-i))
      + p3 * (if 1 ≤ j then taylorCoeff q (j-1) else 0) + p1 * (if j = 2 then 1 else 0) := by
    have h1 : AnalyticAt ℂ (fun u => q u * q u) 0 := hqat.mul hqat
    have h2 : AnalyticAt ℂ (fun u => u^1 * q u) 0 := (analyticAt_id.pow 1).mul hqat
    have h3 : AnalyticAt ℂ (fun u => p3 * (u^1 * q u)) 0 := analyticAt_const.mul h2
    have h4 : AnalyticAt ℂ (fun u => q u * q u + p3 * (u^1 * q u)) 0 := h1.add h3
    have h5 : AnalyticAt ℂ (fun u : ℂ => p1 * u^2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
    rw [hR, taylorCoeff_add h4 h5, taylorCoeff_add h1 h3, taylorCoeff_mul hqat hqat, taylorCoeff_const_mul,
      taylorCoeff_shift hqat, taylorCoeff_const_mul, taylorCoeff_pow]
  have R0 : taylorCoeff R 0 = 1 := by rw [Rc]; simp [sum_range_succ, hq0]
  have R1 : taylorCoeff R 1 = c/2 := by
    rw [Rc]; simp [sum_range_succ, hq0, q1c, hp3]; ring
  have R2 : taylorCoeff R 2 = 3*c^2/8 - b1/2 + l := by
    rw [Rc]; simp [sum_range_succ, hq0, q1c, q2c, hp3, hp1]; ring
  have R3 : taylorCoeff R 3 = 2*b2 + c*b1/2 := by
    rw [Rc]; simp [sum_range_succ, hq0, q1c, q2c, q3c, hp3]; ring
  have R4 : taylorCoeff R 4 = 2*b3 + c*b2/2 + b1^2 := by
    rw [Rc]; simp [sum_range_succ, hq0, q1c, q2c, q3c, q4c, hp3]; ring
  have R5 : taylorCoeff R 5 = 2*b4 + c*b3/2 + 2*b1*b2 := by
    rw [Rc]; simp [sum_range_succ, hq0, q1c, q2c, q3c, q4c, q5c, hp3]; ring
  have Wc (j : ℕ) : taylorCoeff W j = ∑ i ∈ range (j+1), taylorCoeff σ i * taylorCoeff R (j-i) := by
    rw [hW, taylorCoeff_mul hσat hRat]
  have W0 : taylorCoeff W 0 = 1 := by rw [Wc]; simp [sum_range_succ, σ00, R0]
  have W1 : taylorCoeff W 1 = 0 := by rw [Wc]; simp [sum_range_succ, σ00, R0, R1, s1c]; ring
  have W2 : taylorCoeff W 2 = l := by rw [Wc]; simp [sum_range_succ, σ00, R0, R1, R2, s1c, s2c]; ring
  have W3 : taylorCoeff W 3 = (20*b1*c + 40*b2 - 5*c^3 - 8*c*l)/16 := by
    rw [Wc]; simp [sum_range_succ, σ00, R0, R1, R2, R3, s1c, s2c, s3c]; rw [ht3]; ring
  have W4 : taylorCoeff W 4 = 5*b1^2/8 + 5*b1*c^2/16 + b1*l/2 + 5*b3/2 - 15*c^4/128 - c^2*l/8 := by
    rw [Wc]; simp [sum_range_succ, σ00, R0, R1, R2, R3, R4, s1c, s2c, s3c, s4c]; rw [ht4, ht3]; ring
  have W5 : 5*taylorCoeff W 5 + l*taylorCoeff W 3 = -25*b1^2*c/8 + 25*b1*b2/2 + 25*b1*c^3/16
      + 5*b1*c*l/2 + 5*b2*l + 25*b4/2 - 45*c^5/128 - 5*c^3*l/8 - c*l^2/2 := by
    rw [W3, Wc]
    simp [sum_range_succ, σ00, R0, R1, R2, R3, R4, R5, s1c, s2c, s3c, s4c, s5c]
    rw [ht5, ht4, ht3]; ring
  -- the splitting
  set P : ℂ[X] := X^5 + Polynomial.C p3 * X^3 + Polynomial.C p1 * X with hP
  have rep : ∀ t ∈ disc, t ≠ 0 → t^5 * P.eval (h t⁻¹) = V t := by
    intro t _ ht
    simp only [hP, hV, eval_add, eval_mul, eval_C, eval_pow, eval_X, hinv]
    field_simp
  set U : ℂ → ℂ := fun t => V t - 1 - l * t^4 with hU
  have hUa : AnalyticOnNhd ℂ U disc := fun t ht =>
    ((hVa t ht).sub analyticAt_const).sub (analyticAt_const.mul (analyticAt_id.pow 4))
  have Uc (k : ℕ) : taylorCoeff U k = taylorCoeff V k - (if k = 0 then 1 else 0)
      - l * (if k = 4 then 1 else 0) := by
    have h1 : AnalyticAt ℂ V 0 := hVa 0 h0m
    have h2 : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    have h3 : AnalyticAt ℂ (fun t => V t - 1) 0 := h1.sub h2
    have h4 : AnalyticAt ℂ (fun t : ℂ => l * t^4) 0 := analyticAt_const.mul (analyticAt_id.pow 4)
    have hone : taylorCoeff (fun _ : ℂ => (1:ℂ)) k = if k = 0 then 1 else 0 := by
      simpa only [pow_zero] using taylorCoeff_pow k 0
    rw [hU, taylorCoeff_sub h3 h4, taylorCoeff_sub h1 h2, hone, taylorCoeff_const_mul, taylorCoeff_pow]
  have low : ∀ k < 6, taylorCoeff U k = 0 := by
    intro k hk
    rw [Uc, Vc]
    interval_cases k <;> simp [W0, W1, W2, show ¬ Even 1 by decide, show ¬ Even 3 by decide,
      show ¬ Even 5 by decide, show Even 2 by decide, show Even 4 by decide]
  obtain ⟨T, hT, hfac, hTc⟩ := divide_pow hUa 6 low
  set Hf : ℂ → ℂ := fun t => t^1 * T t with hHf
  set Q : ℂ[X] := X^5 + Polynomial.C l * X with hQ
  have split : LaurentSplit h P Q Hf := by
    refine ⟨fun t ht => (analyticAt_id.pow 1).mul (hT t ht), by simp [hHf], fun z hz => ?_⟩
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
    have ht : z⁻¹ ∈ disc := by
      rw [disc, mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hz1
    have e := rep z⁻¹ ht (inv_ne_zero hz0)
    rw [inv_inv] at e
    have e2 := hfac z⁻¹
    simp only [hU] at e2
    have e3 : P.eval (h z) = z^5 * V z⁻¹ := by
      rw [← e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
    have e4 : V z⁻¹ = 1 + l * (z⁻¹)^4 + (z⁻¹)^6 * T z⁻¹ := by linear_combination e2
    rw [e3, e4]
    simp only [hQ, hHf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
  have Hc (k : ℕ) (hk : 1 ≤ k) : taylorCoeff Hf k = taylorCoeff V (k+5) := by
    have hTat : AnalyticAt ℂ T 0 := hT 0 h0m
    rw [hHf, taylorCoeff_shift hTat, ite_eq_left hk, hTc, Uc, show k - 1 + 6 = k + 5 by omega,
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero, sub_zero]
  have H1 : taylorCoeff Hf 1 = taylorCoeff W 3 := by
    rw [Hc 1 le_rfl, Vc, ite_eq_left (by decide)]
  have H3 : taylorCoeff Hf 3 = taylorCoeff W 4 := by
    rw [Hc 3 (by norm_num), Vc, ite_eq_left (by decide)]
  have H5 : taylorCoeff Hf 5 = taylorCoeff W 5 := by
    rw [Hc 5 (by norm_num), Vc, ite_eq_left (by decide)]
  have H2 : taylorCoeff Hf 2 = 0 := by
    rw [Hc 2 (by norm_num), Vc, ite_eq_right (by decide)]
  have H4 : taylorCoeff Hf 4 = 0 := by
    rw [Hc 4 (by norm_num), Vc, ite_eq_right (by decide)]
  have hdeg : Q.natDegree ≤ 5 := by
    rw [hQ]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))
  have key := area_inequality hh split (N := 5) hdeg (by norm_num) 5
  have Q0 : Q.coeff 0 = 0 := by simp [hQ, coeff_X_pow, coeff_X]
  have Q1 : Q.coeff 1 = l := by simp [hQ, coeff_X_pow, coeff_X]
  have Q2 : Q.coeff 2 = 0 := by simp [hQ, coeff_X_pow, coeff_X]
  have Q3 : Q.coeff 3 = 0 := by simp [hQ, coeff_X_pow, coeff_X]
  have Q4 : Q.coeff 4 = 0 := by simp [hQ, coeff_X_pow, coeff_X]
  have Q5 : Q.coeff 5 = 1 := by simp [hQ, coeff_X_pow, coeff_X]
  simp only [sum_range_succ, sum_range_zero, Q0, Q1, Q2, Q3, Q4, Q5, H1, H2, H3, H4, H5, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add, one_mul, norm_zero, norm_one, one_pow, mul_one] at key
  refine ⟨taylorCoeff W 3, taylorCoeff W 4, taylorCoeff W 5, ?_, W3, W4, W5⟩
  simpa using key

/-! ### The two real polynomials -/

private def kubotaF (y s : ℝ) : ℝ := y^2*s - y/4*s^3 + 9/320*s^5

/-- With `y = x - mu / 5` the inequality for real `x = b_1`. -/
private theorem kubota_main (hg : Sigma g) {c : ℂ} (hc : ∀ z ∈ exterior, g z ≠ c) {x : ℝ}
    (hb : forwardCoeff g 1 = (x:ℂ)) (y : ℝ) :
    ∃ H1 H3 H5 : ℂ,
      H1 = (20*forwardCoeff g 1*c + 40*forwardCoeff g 2 - 5*c^3 - 8*c*((5*x/2 - 5*y : ℝ) : ℂ))/16 ∧
      H3 = 5*forwardCoeff g 1^2/8 + 5*forwardCoeff g 1*c^2/16 + forwardCoeff g 1*((5*x/2 - 5*y : ℝ) : ℂ)/2
        + 5*forwardCoeff g 3/2 - 15*c^4/128 - c^2*((5*x/2 - 5*y : ℝ) : ℂ)/8 ∧
      25/2*(forwardCoeff g 4).re
        + (‖H1 - ((5*x/2 - 5*y : ℝ) : ℂ)‖^2 + 3*‖H3‖^2 + 5*‖H5 - 1‖^2)/2
        ≤ (5*x/2 - 5*y)^2 + 5
          + 25/2*((y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5).re - 25*(x-y)*(forwardCoeff g 2).re ∧
      (‖H1 - ((5*x/2 - 5*y : ℝ) : ℂ)‖ = 0 → ‖H5 - 1‖ = 0 →
        5*H5 + ((5*x/2 - 5*y : ℝ) : ℂ)*H1 = 5 + ((5*x/2 - 5*y : ℝ) : ℂ)^2) ∧
      5*H5 + ((5*x/2 - 5*y : ℝ) : ℂ)*H1 = 25/2*(forwardCoeff g 4 - ((y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5))
        + 25*((x:ℂ) - y)*forwardCoeff g 2 := by
  set lr : ℝ := 5*x/2 - 5*y with hlr
  obtain ⟨H1, H3, H5, harea, e1, e3, e5⟩ := kubota_data hg hc (lr:ℂ)
  have comb : 5*H5 + (lr:ℂ)*H1 = 25/2*(forwardCoeff g 4 - ((y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5))
      + 25*((x:ℂ) - y)*forwardCoeff g 2 := by
    rw [e5, hb, hlr]
    push_cast
    ring
  refine ⟨H1, H3, H5, e1, e3, ?_, ?_, comb⟩
  swap
  · intro h1 h5
    rw [sub_eq_zero.mp (norm_eq_zero.mp h1), sub_eq_zero.mp (norm_eq_zero.mp h5)]
    ring
  have expand (H : ℂ) (a : ℝ) : ‖H - (a:ℂ)‖^2 = ‖H‖^2 - 2*a*H.re + a^2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  have h1 := expand H1 lr
  have h5 := expand H5 1
  rw [Complex.ofReal_one] at h5
  have hl : ‖(lr:ℂ)‖^2 = lr^2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hre := congrArg Complex.re comb
  have e25 : (25/2 : ℂ) = ((25/2 : ℝ) : ℂ) := by push_cast; ring
  have exy : 25*((x:ℂ) - y) = ((25*(x-y) : ℝ) : ℂ) := by push_cast; ring
  have e5c : (5:ℂ) = ((5:ℝ) : ℂ) := by norm_num
  rw [e25, exy, e5c] at hre
  simp only [add_re, re_ofReal_mul, sub_re] at hre
  rw [h1, h5]
  rw [hl] at harea
  simp only [add_re, sub_re]
  linarith

/-- On the line `Re c = s` the real part is largest at the real point. -/
private theorem kubota_line {y s : ℝ} (hy : 0 ≤ y) (hs : s ≤ 0) (hsy : s^2 ≤ 8*y/3) (c : ℂ) (hcs : c.re = s) :
    ((y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5).re ≤ kubotaF y s + s*c.im^2*(9*c.im^2/64) := by
  set v := c.im with hv
  have hc : c = (s:ℂ) + (v:ℂ)*Complex.I := by rw [← hcs, hv]; exact (re_add_im c).symm
  have e : ((y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5).re
      = kubotaF y s + s*v^2*(3*y/4 - 9*s^2/32 + 9*v^2/64) := by
    have expand : (y:ℂ)^2*c - (y:ℂ)/4*c^3 + 9/320*c^5
        = ((y^2*s - y/4*(s^3 - 3*s*v^2) + 9/320*(s^5 - 10*s^3*v^2 + 5*s*v^4) : ℝ) : ℂ)
          + ((y^2*v - y/4*(3*s^2*v - v^3) + 9/320*(5*s^4*v - 10*s^2*v^3 + v^5) : ℝ) : ℂ)*Complex.I := by
      have i2 : Complex.I^2 = -1 := I_sq
      have i3 : Complex.I^3 = -Complex.I := by rw [pow_succ, i2]; ring
      have i4 : Complex.I^4 = 1 := I_pow_four
      have i5 : Complex.I^5 = Complex.I := by rw [pow_succ, i4, one_mul]
      rw [hc]
      push_cast
      ring_nf
      rw [i2, i3, i4, i5]
      ring
    rw [expand, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, kubotaF]
    ring
  rw [e]
  have h1 : 0 ≤ 3*y/4 - 9*s^2/32 := by linarith
  have h2 : s*v^2*(3*y/4 - 9*s^2/32) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg v)) h1
  linear_combination h2

private theorem kubota_cubic {t : ℝ} (ht : 0 ≤ t) :
    (t - 3/4)^2 * (81/10240) ≤ 729/163840 - (9*t^4/128 - 3*t^5/40) := by
  have e : 729/163840 - (9*t^4/128 - 3*t^5/40)
      = (t - 3/4)^2 * (3*t^3/40 + 27*t^2/640 + 27*t/1280 + 81/10240) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have : 0 ≤ 3*t^3/40 + 27*t^2/640 + 27*t/1280 := by positivity
  linarith

private theorem kubota_large {x : ℝ} (h0 : 3/10 ≤ x) (h1 : x ≤ 1) :
    x^2/2 + kubotaF x (-((1+x)/2)) ≤ 729/163840 - 1/2000 := by
  have e : x^2/2 + kubotaF x (-((1+x)/2))
      = -x^3/2 + x*(1+x)^3/32 - 9*(1+x)^5/10240 := by unfold kubotaF; ring
  rw [e]
  have u : 0 ≤ x - 3/10 := by linarith
  have w : 0 ≤ 1 - x := by linarith
  nlinarith [mul_nonneg u w, mul_nonneg u (mul_nonneg u u), mul_nonneg u (mul_nonneg u w),
    mul_nonneg (mul_nonneg u u) (mul_nonneg u u), mul_nonneg (mul_nonneg u u) (mul_nonneg u w),
    pow_nonneg u 5, pow_nonneg u 3, pow_nonneg u 2]

/-! ### The boundary of a dilation -/

private theorem fourier_nonneg {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F disc) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (m : ℕ) : ∫ θ in (0:ℝ)..2*π, F (circleMap 0 ρ θ) * exp (-((m:ℂ)*θ*Complex.I))
      = 2*π*(ρ:ℂ)^m * taylorCoeff F m := by
  have hsub : closedBall (0:ℂ) ρ ⊆ disc := closedBall_subset_ball h1
  have hd : DiffContOnCl ℂ F (ball 0 ρ) :=
    ((hF.mono hsub).differentiableOn).diffContOnCl_ball Subset.rfl
  have h := taylorCoeff_contour h0 hd m
  have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e (θ : ℝ) : contourWeight ρ m θ * F (circleMap 0 ρ θ)
      = (2*π*(ρ:ℂ)^m)⁻¹ * (F (circleMap 0 ρ θ) * exp (-((m:ℂ)*θ*Complex.I))) := by
    have hc : circleMap 0 ρ θ = (ρ:ℂ) * exp (θ*Complex.I) := by simp [circleMap]
    have hdc : deriv (circleMap 0 ρ) θ = (ρ:ℂ) * exp (θ*Complex.I) * Complex.I := by
      rw [deriv_circleMap, hc]
    have hpow : (circleMap 0 ρ θ)^(m+1) = (ρ:ℂ)^(m+1) * exp ((m:ℂ)*θ*Complex.I) * exp (θ*Complex.I) := by
      rw [hc, mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    rw [contourWeight, hdc, hpow, exp_neg]
    have h1 := exp_ne_zero (θ*Complex.I)
    have h2 := exp_ne_zero ((m:ℂ)*θ*Complex.I)
    rw [pow_succ]
    field_simp
  rw [show (∫ θ, contourWeight ρ m θ * F (circleMap 0 ρ θ) ∂angleMeasure)
      = (2*π*(ρ:ℂ)^m)⁻¹ * ∫ θ in (0:ℝ)..2*π, F (circleMap 0 ρ θ) * exp (-((m:ℂ)*θ*Complex.I)) by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)] at h
  have hne : (2*π*(ρ:ℂ)^m) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) (pow_ne_zero _ hρc)
  rw [h, mul_inv_cancel_left₀ hne]

/-- Fourier coefficients of `F(ρ e^{-iθ})`. -/
private theorem fourier_reflected {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F disc) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) (m : ℕ) : ∫ θ in (0:ℝ)..2*π, F (circleMap 0 ρ (-θ)) * exp ((m:ℂ)*θ*Complex.I)
      = 2*π*(ρ:ℂ)^m * taylorCoeff F m := by
  rw [← fourier_nonneg hF h0 h1 m]
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π)
    (fun θ => F (circleMap 0 ρ θ) * exp (-((m:ℂ)*θ*Complex.I))) (2*π)
  rw [sub_self, sub_zero] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h2 : circleMap 0 ρ (2*π - θ) = circleMap 0 ρ (-θ) := by
    rw [sub_eq_neg_add]
    exact periodic_circleMap 0 ρ (-θ)
  have h3 : exp (-((m:ℂ)*((2*π - θ : ℝ):ℂ)*Complex.I)) = exp ((m:ℂ)*θ*Complex.I) := by
    have : -((m:ℂ)*((2*π - θ : ℝ):ℂ)*Complex.I) = (m:ℂ)*θ*Complex.I + ((-(m:ℤ) : ℤ):ℂ)*(2*π*Complex.I) := by
      push_cast; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [h2, h3]

private theorem fourier_reflected_neg {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F disc) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ in (0:ℝ)..2*π, F (circleMap 0 ρ (-θ)) * exp (-((m:ℂ)*θ*Complex.I)) = 0 := by
  have hG : AnalyticOnNhd ℂ (fun t => t^m * F t) disc := fun t ht => (analyticAt_id.pow m).mul (hF t ht)
  have h := fourier_reflected hG h0 h1 0
  have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h00 : taylorCoeff (fun t => t^m * F t) 0 = 0 := by
    rw [taylorCoeff_zero, zero_pow (by omega), zero_mul]
  rw [h00, mul_zero] at h
  have e (θ : ℝ) : (circleMap 0 ρ (-θ))^m * F (circleMap 0 ρ (-θ)) * exp (((0:ℕ):ℂ)*θ*Complex.I)
      = (ρ:ℂ)^m * (F (circleMap 0 ρ (-θ)) * exp (-((m:ℂ)*θ*Complex.I))) := by
    have hc : circleMap 0 ρ (-θ) = (ρ:ℂ) * exp (-(θ*Complex.I)) := by
      simp [circleMap, neg_mul]
    have hp : (circleMap 0 ρ (-θ))^m = (ρ:ℂ)^m * exp (-((m:ℂ)*θ*Complex.I)) := by
      rw [hc, mul_pow, ← exp_nat_mul]
      congr 2
      ring
    rw [hp, Nat.cast_zero, zero_mul, zero_mul, exp_zero, mul_one]
    ring
  rw [intervalIntegral.integral_congr (fun θ _ => e θ), intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hρc)

/-- The facts about the boundary values `g(r e^{iθ}) / r` of a dilation: they are omitted values; the left reach
of their real parts; every line in between is met. -/
private theorem boundary_facts (hg : Sigma g) {x : ℝ} (hb : forwardCoeff g 1 = (x:ℂ)) {r : ℝ} (hr : 1 < r) :
    ∃ R : ℝ, 0 ≤ R ∧ (1 + x/r^2)/2 ≤ R ∧
      3*(1 + x/r^2) - 17/4*R ≤ (forwardCoeff g 2 / (r:ℂ)^3).re ∧
      ∀ s ∈ Icc (-R) 0, ∃ c : ℂ, c.re = s ∧ ‖c‖ ≤ 2 ∧ (∀ z ∈ exterior, dilateMap g r z ≠ c) ∧
        ∃ θ : ℝ, c = g ((r:ℂ) * exp (θ*Complex.I)) / (r:ℂ) := by
  have h0m : (0:ℂ) ∈ disc := by simp [disc]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set ρ : ℝ := r⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.mpr hr0
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρc : (ρ:ℂ) = (r:ℂ)⁻¹ := by rw [hρ, Complex.ofReal_inv]
  set E : ℂ → ℂ := dslope (profile g) 0 with hE
  have hEa : AnalyticOnNhd ℂ E disc :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0m)).mpr
      hg.regular.differentiableOn).analyticOnNhd isOpen_ball
  have Ec (n : ℕ) : taylorCoeff E n = forwardCoeff g n := by
    rw [hE, taylorCoeff_dslope (hg.regular 0 h0m), profile_taylor_succ]
  have E0 : taylorCoeff E 0 = 0 := by
    rw [hE, taylorCoeff_dslope (hg.regular 0 h0m), zero_add, profile_taylor_one hg]
  set Γ : ℝ → ℂ := fun θ => g ((r:ℂ) * exp (θ*Complex.I)) / (r:ℂ) with hΓ
  have onr (θ : ℝ) : (r:ℂ) * exp (θ*Complex.I) ∈ exterior := by
    change 1 < ‖(r:ℂ) * exp (θ*Complex.I)‖
    rw [norm_circle hr0]; exact hr
  have hΓc : Continuous Γ := (hg.analytic.continuousOn.comp_continuous (by fun_prop) onr).div_const _
  have hΓE (θ : ℝ) : Γ θ = exp (θ*Complex.I) + (ρ:ℂ) * E (circleMap 0 ρ (-θ)) := by
    have hc : circleMap 0 ρ (-θ) = (ρ:ℂ) * exp (-(θ*Complex.I)) := by simp [circleMap, neg_mul]
    have hcm : circleMap 0 ρ (-θ) = ((r:ℂ) * exp (θ*Complex.I))⁻¹ := by
      rw [hc, hρc, mul_inv, exp_neg]
    have hne : circleMap 0 ρ (-θ) ≠ 0 := by
      rw [hcm]; exact inv_ne_zero (mul_ne_zero hrc (exp_ne_zero _))
    have e := sub_smul_dslope (profile g) 0 (circleMap 0 ρ (-θ))
    rw [sub_zero, smul_eq_mul, profile_zero, ← hE, profile_of_ne hne] at e
    have hinv : (circleMap 0 ρ (-θ))⁻¹ = (r:ℂ) * exp (θ*Complex.I) := by rw [hcm, inv_inv]
    rw [hinv, hcm] at e
    have he := exp_ne_zero (θ*Complex.I)
    simp only [hΓ]
    rw [hcm, hρc]
    field_simp at e ⊢
    linear_combination -e
  -- Fourier coefficients of the boundary values
  have hcircle (θ : ℝ) : circleMap 0 ρ (-θ) ∈ disc := by
    rw [disc, mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
  have hEc : Continuous fun θ : ℝ => E (circleMap 0 ρ (-θ)) :=
    hEa.continuousOn.comp_continuous ((continuous_circleMap _ _).comp continuous_neg) hcircle
  have hexp (k : ℤ) : ∫ θ in (0:ℝ)..2*π, exp ((k:ℂ)*θ*Complex.I) = if k = 0 then (2*π : ℂ) else 0 := by
    split_ifs with hk
    · simp [hk]
    have hne : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have e : (fun θ : ℝ => exp ((k:ℂ)*θ*Complex.I)) = fun θ : ℝ => exp ((k:ℂ)*Complex.I*θ) := by
      funext θ; congr 1; ring
    rw [e, integral_exp_mul_complex hne]
    have h2 : exp ((k:ℂ)*Complex.I*((2*π : ℝ):ℂ)) = 1 := by
      rw [show (k:ℂ)*Complex.I*((2*π : ℝ):ℂ) = (k:ℂ)*(2*π*Complex.I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
    rw [h2, Complex.ofReal_zero, mul_zero, exp_zero, sub_self, zero_div]
  have J (k : ℤ) : ∫ θ in (0:ℝ)..2*π, Γ θ * exp ((k:ℂ)*θ*Complex.I)
      = (if k+1 = 0 then (2*π : ℂ) else 0) + (ρ:ℂ) * ∫ θ in (0:ℝ)..2*π, E (circleMap 0 ρ (-θ)) * exp ((k:ℂ)*θ*Complex.I) := by
    have e (θ : ℝ) : Γ θ * exp ((k:ℂ)*θ*Complex.I) = exp (((k+1 : ℤ):ℂ)*θ*Complex.I)
        + (ρ:ℂ) * (E (circleMap 0 ρ (-θ)) * exp ((k:ℂ)*θ*Complex.I)) := by
      have h1 : exp (θ*Complex.I) * exp ((k:ℂ)*θ*Complex.I) = exp (((k+1 : ℤ):ℂ)*θ*Complex.I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [hΓE, add_mul, h1]
      ring
    have i1 : IntervalIntegrable (fun θ : ℝ => exp (((k+1 : ℤ):ℂ)*θ*Complex.I)) volume 0 (2*π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (ρ:ℂ) * (E (circleMap 0 ρ (-θ)) * exp ((k:ℂ)*θ*Complex.I))) volume 0 (2*π) :=
      Continuous.intervalIntegrable (continuous_const.mul (hEc.mul (by fun_prop))) _ _
    rw [intervalIntegral.integral_congr (fun θ _ => e θ), intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, hexp]
  have Jnat (m : ℕ) : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((m:ℤ):ℂ)*θ*Complex.I)
      = (ρ:ℂ) * (2*π*(ρ:ℂ)^m * forwardCoeff g m) := by
    rw [J, ite_eq_right (by omega), zero_add]
    have h := fourier_reflected hEa hρ0 hρ1 m
    rw [Ec] at h
    rw [← h]
    simp only [Int.cast_natCast]
  have J0 : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((0:ℤ):ℂ)*θ*Complex.I) = 0 := by
    have h := Jnat 0
    rw [Nat.cast_zero] at h
    rw [h, ← Ec, E0, mul_zero, mul_zero]
  have J1 : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((1:ℤ):ℂ)*θ*Complex.I) = 2*π*((x/r^2 : ℝ):ℂ) := by
    have h := Jnat 1
    rw [Nat.cast_one] at h
    rw [h, hb, hρc]
    push_cast
    field_simp
  have J2 : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((2:ℤ):ℂ)*θ*Complex.I) = 2*π*(forwardCoeff g 2 / (r:ℂ)^3) := by
    have h := Jnat 2
    rw [Nat.cast_two] at h
    rw [h, hρc]
    field_simp
  have Jm1 : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((-1:ℤ):ℂ)*θ*Complex.I) = 2*π := by
    rw [J, ite_eq_left (by norm_num)]
    have h := fourier_reflected_neg hEa hρ0 hρ1 (m := 1) le_rfl
    have e : ∫ θ in (0:ℝ)..2*π, E (circleMap 0 ρ (-θ)) * exp (((-1:ℤ):ℂ)*θ*Complex.I) = 0 := by
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans h
      push_cast; ring_nf
    rw [e, mul_zero, add_zero]
  have Jm2 : ∫ θ in (0:ℝ)..2*π, Γ θ * exp (((-2:ℤ):ℂ)*θ*Complex.I) = 0 := by
    rw [J, ite_eq_right (by norm_num), zero_add]
    have h := fourier_reflected_neg hEa hρ0 hρ1 (m := 2) (by norm_num)
    have e : ∫ θ in (0:ℝ)..2*π, E (circleMap 0 ρ (-θ)) * exp (((-2:ℤ):ℂ)*θ*Complex.I) = 0 := by
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans h
      push_cast; ring_nf
    rw [e, mul_zero]
  have hint (k : ℤ) : IntervalIntegrable (fun θ : ℝ => Γ θ * exp ((k:ℂ)*θ*Complex.I)) volume 0 (2*π) :=
    Continuous.intervalIntegrable (hΓc.mul (by fun_prop)) _ _
  -- the minimum of the real part
  have hre : Continuous fun θ => (Γ θ).re := Complex.continuous_re.comp hΓc
  obtain ⟨θ0, hθ0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.two_pi_pos.le)
    hre.continuousOn
  set R : ℝ := -(Γ θ0).re with hR
  have hlow (θ : ℝ) (hθ : θ ∈ Icc 0 (2*π)) : -R ≤ (Γ θ).re := by
    rw [hR, neg_neg]; exact hmin hθ
  -- weighted means
  have mean (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ θ, 0 ≤ w θ) (W0 M : ℝ)
      (hW : ∫ θ in (0:ℝ)..2*π, w θ = 2*π*W0) (hM : ∫ θ in (0:ℝ)..2*π, w θ * (Γ θ).re = 2*π*M) :
      -R*W0 ≤ M := by
    have i1 : IntervalIntegrable (fun θ => w θ * (-R)) volume 0 (2*π) :=
      (hw.mul continuous_const).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => w θ * (Γ θ).re) volume 0 (2*π) := (hw.mul hre).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on Real.two_pi_pos.le i1 i2
      fun θ hθ => mul_le_mul_of_nonneg_left (hlow θ hθ) (hw0 θ)
    rw [intervalIntegral.integral_mul_const, hW, hM] at h
    have h' : 2*π*(-R*W0) ≤ 2*π*M := by linear_combination h
    exact le_of_mul_le_mul_left h' Real.two_pi_pos
  have weighted (a : Fin 5 → ℝ) :
      ∫ θ in (0:ℝ)..2*π, (a 0 * (Γ θ * exp (((-2:ℤ):ℂ)*θ*Complex.I)) + a 1 * (Γ θ * exp (((-1:ℤ):ℂ)*θ*Complex.I))
        + a 2 * (Γ θ * exp (((0:ℤ):ℂ)*θ*Complex.I)) + a 3 * (Γ θ * exp (((1:ℤ):ℂ)*θ*Complex.I))
        + a 4 * (Γ θ * exp (((2:ℤ):ℂ)*θ*Complex.I)))
      = a 1 * (2*π) + a 3 * (2*π*((x/r^2 : ℝ):ℂ)) + a 4 * (2*π*(forwardCoeff g 2 / (r:ℂ)^3)) := by
    have i (k : ℤ) (z : ℂ) : IntervalIntegrable (fun θ : ℝ => z * (Γ θ * exp ((k:ℂ)*θ*Complex.I))) volume 0 (2*π) :=
      (hint k).const_mul z
    rw [intervalIntegral.integral_add ((((i _ _).add (i _ _)).add (i _ _)).add (i _ _)) (i _ _),
      intervalIntegral.integral_add (((i _ _).add (i _ _)).add (i _ _)) (i _ _),
      intervalIntegral.integral_add ((i _ _).add (i _ _)) (i _ _),
      intervalIntegral.integral_add (i _ _) (i _ _)]
    simp only [intervalIntegral.integral_const_mul, Jm2, Jm1, J0, J1, J2, mul_zero, zero_add, add_zero]
  have eI (θ : ℝ) : exp (((1:ℤ):ℂ)*θ*Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ)*Complex.I ∧
      exp (((-1:ℤ):ℂ)*θ*Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ)*Complex.I ∧
      exp (((2:ℤ):ℂ)*θ*Complex.I) = (Real.cos (2*θ) : ℂ) + (Real.sin (2*θ) : ℂ)*Complex.I ∧
      exp (((-2:ℤ):ℂ)*θ*Complex.I) = (Real.cos (2*θ) : ℂ) - (Real.sin (2*θ) : ℂ)*Complex.I ∧
      exp (((0:ℤ):ℂ)*θ*Complex.I) = 1 := by
    have pos (y : ℝ) : exp ((y:ℂ)*Complex.I) = (Real.cos y : ℂ) + (Real.sin y : ℂ)*Complex.I := by
      rw [exp_mul_I, ofReal_cos, ofReal_sin]
    have neg (y : ℝ) : exp (-((y:ℂ)*Complex.I)) = (Real.cos y : ℂ) - (Real.sin y : ℂ)*Complex.I := by
      have h := pos (-y)
      rw [Real.cos_neg, Real.sin_neg] at h
      push_cast at h ⊢
      rw [neg_mul] at h
      rw [h]; ring
    refine ⟨?_, ?_, ?_, ?_, by simp⟩
    · rw [← pos]; congr 1; push_cast; ring
    · rw [← neg]; congr 1; push_cast; ring
    · rw [← pos]; congr 1; push_cast; ring
    · rw [← neg]; congr 1; push_cast; ring
  have toReal (w : ℝ → ℝ) (a : Fin 5 → ℝ) (M : ℂ)
      (hw : ∀ θ, (w θ : ℂ) = a 0 * exp (((-2:ℤ):ℂ)*θ*Complex.I) + a 1 * exp (((-1:ℤ):ℂ)*θ*Complex.I)
        + a 2 * exp (((0:ℤ):ℂ)*θ*Complex.I) + a 3 * exp (((1:ℤ):ℂ)*θ*Complex.I) + a 4 * exp (((2:ℤ):ℂ)*θ*Complex.I))
      (hwc : Continuous w)
      (hM : (a 1 : ℂ) * (2*π) + a 3 * (2*π*((x/r^2 : ℝ):ℂ)) + a 4 * (2*π*(forwardCoeff g 2 / (r:ℂ)^3))
        = 2*π*M) :
      ∫ θ in (0:ℝ)..2*π, w θ * (Γ θ).re = 2*π*M.re := by
    have h := weighted a
    rw [hM] at h
    have e (θ : ℝ) : (a 0 * (Γ θ * exp (((-2:ℤ):ℂ)*θ*Complex.I)) + a 1 * (Γ θ * exp (((-1:ℤ):ℂ)*θ*Complex.I))
        + a 2 * (Γ θ * exp (((0:ℤ):ℂ)*θ*Complex.I)) + a 3 * (Γ θ * exp (((1:ℤ):ℂ)*θ*Complex.I))
        + a 4 * (Γ θ * exp (((2:ℤ):ℂ)*θ*Complex.I))) = (w θ : ℂ) * Γ θ := by
      rw [hw]; ring
    rw [intervalIntegral.integral_congr (fun θ _ => e θ)] at h
    have hi : IntervalIntegrable (fun θ => (w θ : ℂ) * Γ θ) volume 0 (2*π) :=
      Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp hwc).mul hΓc) _ _
    have h2 := Complex.reCLM.intervalIntegral_comp_comm hi
    simp only [reCLM_apply, re_ofReal_mul] at h2
    rw [h2, h]
    have e2 : (2*π*M : ℂ) = ((2*π : ℝ):ℂ) * M := by push_cast; ring
    rw [e2, re_ofReal_mul]
  -- the first weight
  have W1 : -R*1 ≤ -(1 + x/r^2)/2 := by
    refine mean (fun θ => 1 - Real.cos θ) (by fun_prop)
      (fun θ => by linarith [Real.cos_le_one θ]) 1 _ ?_ ?_
    · rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _), integral_cos]
      simp
    · have h := toReal (fun θ => 1 - Real.cos θ) ![0, -1/2, 1, -1/2, 0] (-(1 + ((x/r^2 : ℝ):ℂ))/2)
        (fun θ => by
          obtain ⟨e1, em1, _, _, e0⟩ := eI θ
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, em1, e0]
          push_cast; ring) (by fun_prop)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
      rw [h]
      have e : (-(1 + ((x/r^2 : ℝ):ℂ))/2) = ((-(1 + x/r^2)/2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, ofReal_re]
  -- the second weight
  have W2 : -R*(17/4) ≤ (forwardCoeff g 2 / (r:ℂ)^3).re - 3*(1 + x/r^2) := by
    refine mean (fun θ => (2*Real.cos θ - 3/2)^2) (by fun_prop) (fun θ => sq_nonneg _) (17/4) _ ?_ ?_
    · have e : (fun θ => (2*Real.cos θ - 3/2)^2)
          = fun θ => 2*Real.cos (2*θ) - 6*Real.cos θ + 17/4 := by
        funext θ
        rw [Real.cos_two_mul]; ring
      have i1 : IntervalIntegrable (fun θ => 2*Real.cos (2*θ)) volume 0 (2*π) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i2 : IntervalIntegrable (fun θ => 6*Real.cos θ) volume 0 (2*π) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i12 : IntervalIntegrable (fun θ => 2*Real.cos (2*θ) - 6*Real.cos θ) volume 0 (2*π) := i1.sub i2
      rw [e, intervalIntegral.integral_add i12 intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun θ => Real.cos θ) two_ne_zero, integral_cos, integral_cos]
      have s4 : Real.sin (2*(2*π)) = 0 := by
        rw [show 2*(2*π) = ((4:ℕ):ℝ)*π by push_cast; ring]
        exact Real.sin_nat_mul_pi 4
      rw [s4]
      simp
      ring
    · have h := toReal (fun θ => (2*Real.cos θ - 3/2)^2) ![1, -3, 17/4, -3, 1]
        (forwardCoeff g 2 / (r:ℂ)^3 - 3*(1 + ((x/r^2 : ℝ):ℂ)))
        (fun θ => by
          obtain ⟨e1, em1, e2, em2, e0⟩ := eI θ
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, em1, e2, em2, e0]
          have hc : (Real.cos (2*θ) : ℂ) = 2*(Real.cos θ : ℂ)^2 - 1 := by
            exact_mod_cast congrArg (fun t : ℝ => (t:ℂ)) (Real.cos_two_mul θ)
          push_cast at hc ⊢
          rw [hc]; ring) (by fun_prop)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
      rw [h]
      have e : 3*(1 + ((x/r^2 : ℝ):ℂ)) = ((3*(1 + x/r^2) : ℝ) : ℂ) := by push_cast; ring
      rw [e, sub_re, ofReal_re]
  -- a point with nonnegative real part
  have hpos : ∃ θ1 ∈ Icc 0 (2*π), 0 ≤ (Γ θ1).re := by
    by_contra hcon
    push Not at hcon
    have h0 : ∫ θ in (0:ℝ)..2*π, (Γ θ).re = 0 := by
      have hi : IntervalIntegrable Γ volume 0 (2*π) := hΓc.intervalIntegrable _ _
      have h := Complex.reCLM.intervalIntegral_comp_comm hi
      simp only [reCLM_apply] at h
      have h' : ∫ θ in (0:ℝ)..2*π, Γ θ = 0 := by
        rw [← J0]
        exact intervalIntegral.integral_congr fun θ _ => by simp
      rw [h, h', zero_re]
    have hneg : 0 < ∫ θ in (0:ℝ)..2*π, -(Γ θ).re :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hre.neg.intervalIntegrable _ _)
        (fun θ hθ => by
          have := hcon θ (Ioo_subset_Icc_self hθ)
          linarith) Real.two_pi_pos
    rw [intervalIntegral.integral_neg, h0, neg_zero] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨θ1, hθ1, hθ1p⟩ := hpos
  have hx0 : (1 + x/r^2)/2 ≤ R := by linarith
  have hR0 : 0 ≤ R := by
    have h1 := hlow θ1 hθ1
    by_contra h
    push Not at h
    have h2 : 0 ≤ (Γ θ0).re := by
      by_contra h3
      push Not at h3
      rw [hR] at h
      linarith
    have h4 : ∫ θ in (0:ℝ)..2*π, (Γ θ).re = 0 := by
      have hi : IntervalIntegrable Γ volume 0 (2*π) := hΓc.intervalIntegrable _ _
      have h5 := Complex.reCLM.intervalIntegral_comp_comm hi
      simp only [reCLM_apply] at h5
      have h' : ∫ θ in (0:ℝ)..2*π, Γ θ = 0 := by
        rw [← J0]
        exact intervalIntegral.integral_congr fun θ _ => by simp
      rw [h5, h', zero_re]
    have h6 : 0 < ∫ θ in (0:ℝ)..2*π, (Γ θ).re :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hre.intervalIntegrable _ _)
        (fun θ hθ => by
          have := hlow θ (Ioo_subset_Icc_self hθ)
          linarith) Real.two_pi_pos
    rw [h4] at h6
    exact lt_irrefl _ h6
  refine ⟨R, hR0, hx0, by linarith, fun s hs => ?_⟩
  have hsub : uIcc θ0 θ1 ⊆ Icc 0 (2*π) := (ordConnected_Icc).uIcc_subset hθ0 hθ1
  have hmem : s ∈ uIcc ((Γ θ0).re) ((Γ θ1).re) := by
    have h0 : (Γ θ0).re = -R := by rw [hR, neg_neg]
    rw [h0, uIcc_of_le (by linarith : -R ≤ (Γ θ1).re)]
    exact ⟨hs.1, hs.2.trans hθ1p⟩
  obtain ⟨θ, _, hθs⟩ := intermediate_value_uIcc (f := fun θ => (Γ θ).re) hre.continuousOn hmem
  have omitted : ∀ z ∈ exterior, dilateMap g r z ≠ Γ θ := by
    intro z hz h
    have hrz : (r:ℂ) * z ∈ exterior := by
      change 1 < ‖(r:ℂ) * z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact one_lt_mul_of_lt_of_le hr (le_of_lt hz)
    have h1 : g ((r:ℂ) * z) = g ((r:ℂ) * exp (θ*Complex.I)) := (div_left_inj' hrc).mp h
    have h2 := mul_left_cancel₀ hrc (hg.univalent hrz (onr θ) h1)
    have h3 : (1:ℝ) < ‖z‖ := hz
    rw [h2, Complex.norm_exp_ofReal_mul_I] at h3
    exact lt_irrefl _ h3
  exact ⟨Γ θ, hθs, omitted_norm_le_two (hg.dilateMap hr) omitted, omitted, θ, rfl⟩

/-! ### The bound and its equality case -/

/-- For every dilation there is an omitted value for which the inequality gives the bound with a margin. -/
private theorem kubota_dilation (hg : Sigma g) {x : ℝ} (hx0 : 0 ≤ x) (hb : forwardCoeff g 1 = (x:ℂ))
    {r : ℝ} (hr : 1 < r) :
    (3/10 < x/r^2 → (forwardCoeff g 4).re / r^5 ≤ 2/5 + 729/163840 - 1/2000) ∧
    (x/r^2 ≤ 3/10 → ∃ σ : ℝ, 0 ≤ σ ∧ 3*σ^2/8 ≤ x/r^2 ∧
      (forwardCoeff g 4).re / r^5 ≤ 2/5 + (9*σ^4/128 - 3*σ^5/40) - (x/r^2 - 3*σ^2/8)/25 ∧
      ∃ c : ℂ, c.re = -σ ∧ ‖c‖ ≤ 2 ∧ ∃ θ : ℝ, c = g ((r:ℂ) * exp (θ*Complex.I)) / (r:ℂ)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set G := dilateMap g r with hG
  have hGs : Sigma G := hg.dilateMap hr
  set X := x/r^2 with hX
  have hX0 : 0 ≤ X := div_nonneg hx0 (sq_nonneg _)
  have hGb1 : forwardCoeff G 1 = (X:ℂ) := by
    rw [hG, forwardCoeff_dilateMap g hr, hb, hX]
    push_cast
    ring
  have hX1 : X ≤ 1 := by
    have h := hGs.first_coeff_norm_le_one
    rwa [hGb1, Complex.norm_real, Real.norm_of_nonneg hX0] at h
  have hGb2 : forwardCoeff G 2 = forwardCoeff g 2 / (r:ℂ)^3 := by rw [hG, forwardCoeff_dilateMap g hr]
  have hGb4 : (forwardCoeff G 4).re = (forwardCoeff g 4).re / r^5 := by
    rw [hG, forwardCoeff_dilateMap g hr, show (4+1 : ℕ) = 5 by rfl, ← Complex.ofReal_pow, div_ofReal_re]
  obtain ⟨R, hR0, hR1, hR2, hline⟩ := boundary_facts hg hb hr
  rw [← hX] at hR1 hR2
  -- the inequality for an omitted value on a line
  have use (y s : ℝ) (hy : 0 ≤ y) (hs : s ∈ Icc (-R) 0) (hsy : s^2 ≤ 8*y/3) (hyX : y ≤ X) :
      ∃ c : ℂ, c.re = s ∧ ‖c‖ ≤ 2 ∧ (∃ θ : ℝ, c = g ((r:ℂ) * exp (θ*Complex.I)) / (r:ℂ)) ∧
        (forwardCoeff g 4).re / r^5 ≤ 2/5 + (X^2/2 - 2*X*y + 2*y^2) + kubotaF y s
          - 2*(X-y)*(forwardCoeff g 2 / (r:ℂ)^3).re := by
    obtain ⟨c, hcs, hc2, homit, hθ⟩ := hline s hs
    refine ⟨c, hcs, hc2, hθ, ?_⟩
    obtain ⟨H1, H3, H5, _, _, hineq, _, _⟩ := kubota_main hGs homit hGb1 y
    have hl := kubota_line hy hs.2 hsy c hcs
    have hneg : s*c.im^2*(9*c.im^2/64) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs.2 (sq_nonneg _))
        (by positivity)
    rw [hGb4, hGb2] at hineq
    have hsq : 0 ≤ ‖H1 - ((5*X/2 - 5*y : ℝ) : ℂ)‖^2 + 3*‖H3‖^2 + 5*‖H5 - 1‖^2 := by positivity
    linarith
  constructor
  · intro hlarge
    have hs : -((1+X)/2) ∈ Icc (-R) 0 := ⟨by linarith, by linarith⟩
    have hsy : (-((1+X)/2))^2 ≤ 8*X/3 := by nlinarith
    obtain ⟨c, _, _, _, h⟩ := use X _ hX0 hs hsy le_rfl
    have hk := kubota_large hlarge.le hX1
    rw [sub_self, mul_zero, zero_mul, sub_zero] at h
    linarith
  · intro hsmall
    set m := Real.sqrt (8*X/3) with hm
    have hm0 : 0 ≤ m := Real.sqrt_nonneg _
    have hm2 : m^2 = 8*X/3 := Real.sq_sqrt (by positivity)
    set σ := min R m with hσ
    have hσ0 : 0 ≤ σ := le_min hR0 hm0
    have hσm : σ ≤ m := min_le_right _ _
    set y := 3*σ^2/8 with hy
    have hy0 : 0 ≤ y := by positivity
    have hyX : y ≤ X := by
      have : σ^2 ≤ m^2 := pow_le_pow_left₀ hσ0 hσm 2
      rw [hy]; linarith
    have hs : -σ ∈ Icc (-R) 0 := ⟨neg_le_neg (min_le_left _ _), by linarith⟩
    have hsy : (-σ)^2 ≤ 8*y/3 := by rw [neg_sq, hy]; linarith
    obtain ⟨c, hcs, hc2, hθ, h⟩ := use y (-σ) hy0 hs hsy hyX
    refine ⟨σ, hσ0, hyX, ?_, c, hcs, hc2, hθ⟩
    have hF : (X^2/2 - 2*X*y + 2*y^2) + kubotaF y (-σ)
        = (9*σ^4/128 - 3*σ^5/40) + (X-y)^2/2 - (X-y)*y := by
      unfold kubotaF; rw [hy]; ring
    have key : (X-y) * ((X-y)/2 - y - 2*(forwardCoeff g 2 / (r:ℂ)^3).re) ≤ -(X-y)/25 := by
      have hd : 0 ≤ X - y := by linarith
      rcases le_total R m with hRm | hRm
      · have hσR : σ = R := min_eq_left hRm
        have hRm2 : R^2 ≤ 8*X/3 := by
          rw [← hm2]; exact pow_le_pow_left₀ hR0 hRm 2
        have hRle : R ≤ 9/10 := by
          by_contra h
          push Not at h
          nlinarith
        have h1 : (X-y)/2 - y - 2*(forwardCoeff g 2 / (r:ℂ)^3).re ≤ -(1/25) := by
          rw [hy, hσR]
          have hXl : 3*R^2/8 ≤ X := by linarith
          nlinarith
        have := mul_le_mul_of_nonneg_left h1 hd
        linarith
      · have hσm' : σ = m := min_eq_right hRm
        have hyX' : y = X := by rw [hy, hσm', hm2]; ring
        rw [hyX']; simp
    have hsum : (forwardCoeff g 4).re / r^5 ≤ 2/5 + (9*σ^4/128 - 3*σ^5/40)
        + (X-y) * ((X-y)/2 - y - 2*(forwardCoeff g 2 / (r:ℂ)^3).re) := by
      have e : 2/5 + (X^2/2 - 2*X*y + 2*y^2) + kubotaF y (-σ) - 2*(X-y)*(forwardCoeff g 2 / (r:ℂ)^3).re
          = 2/5 + (9*σ^4/128 - 3*σ^5/40) + (X-y) * ((X-y)/2 - y - 2*(forwardCoeff g 2 / (r:ℂ)^3).re) := by
        linear_combination hF
      rwa [e] at h
    linarith

private theorem tendsto_dilation_radius : Tendsto (fun n : ℕ => 1 + 1/((n:ℝ)+1)) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  rwa [add_zero] at h

private theorem one_lt_dilation_radius (n : ℕ) : 1 < 1 + 1/((n:ℝ)+1) := by
  have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  linarith

/-- **Kubota.** If `b_1` is real and nonnegative then `Re b_4 ≤ 2/5 + 729/163840`. -/
theorem kubota_fourth_bound (hg : Sigma g) {x : ℝ} (hx0 : 0 ≤ x) (hb : forwardCoeff g 1 = (x:ℂ)) :
    (forwardCoeff g 4).re ≤ 2/5 + 729/163840 := by
  have bound (r : ℝ) (hr : 1 < r) : (forwardCoeff g 4).re / r^5 ≤ 2/5 + 729/163840 := by
    obtain ⟨hlarge, hsmall⟩ := kubota_dilation hg hx0 hb hr
    rcases lt_or_ge (3/10 : ℝ) (x/r^2) with h | h
    · linarith [hlarge h]
    · obtain ⟨σ, hσ0, hy, hle, _⟩ := hsmall h
      have hc := kubota_cubic hσ0
      have : 0 ≤ (σ - 3/4)^2 * (81/10240) := by positivity
      linarith
  have ht : Tendsto (fun r : ℝ => (forwardCoeff g 4).re / r^5) (𝓝[>] 1) (𝓝 (forwardCoeff g 4).re) := by
    have hc : ContinuousAt (fun r : ℝ => (forwardCoeff g 4).re / r^5) 1 :=
      continuousAt_const.div (continuousAt_id.pow _) (by norm_num)
    have h := hc.tendsto
    rw [one_pow, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact bound r hr

/-- **Kubota, equality.** A map with real nonnegative `b_1` and `Re b_4 = 2/5 + 729/163840` has the first four
coefficients of Kubota's extremal function. -/
theorem kubota_fourth_equality (hg : Sigma g) {x : ℝ} (hx0 : 0 ≤ x) (hb : forwardCoeff g 1 = (x:ℂ))
    (heq : (forwardCoeff g 4).re = 2/5 + 729/163840) :
    forwardCoeff g 1 = 27/128 ∧ forwardCoeff g 2 = -27/256 ∧ forwardCoeff g 3 = -243/65536 ∧
      forwardCoeff g 4 = 2/5 + 729/163840 := by
  set M : ℝ := 2/5 + 729/163840 with hM
  set r : ℕ → ℝ := fun n => 1 + 1/((n:ℝ)+1) with hr
  have hr1 (n : ℕ) : 1 < r n := one_lt_dilation_radius n
  have hr0 (n : ℕ) : 0 < r n := zero_lt_one.trans (hr1 n)
  have hrlim : Tendsto r atTop (𝓝 1) := tendsto_dilation_radius
  set u : ℕ → ℝ := fun n => (forwardCoeff g 4).re / (r n)^5 with hu
  have hulim : Tendsto u atTop (𝓝 M) := by
    have h : Tendsto u atTop (𝓝 ((forwardCoeff g 4).re / 1^5)) :=
      tendsto_const_nhds.div (hrlim.pow 5) (by norm_num)
    rwa [one_pow, div_one, heq] at h
  have hXlim : Tendsto (fun n => x/(r n)^2) atTop (𝓝 x) := by
    have h : Tendsto (fun n => x/(r n)^2) atTop (𝓝 (x/1^2)) :=
      tendsto_const_nhds.div (hrlim.pow 2) (by norm_num)
    rwa [one_pow, div_one] at h
  -- the large case cannot occur near equality
  have hxsmall : x ≤ 3/10 := by
    by_contra h
    push Not at h
    have h1 : ∀ᶠ n in atTop, 3/10 < x/(r n)^2 := hXlim.eventually (lt_mem_nhds h)
    have h2 : ∀ᶠ n in atTop, M - 1/2000 < u n := hulim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have h3 := (kubota_dilation hg hx0 hb (hr1 n)).1 hn1
    simp only [hu] at hn2
    linarith
  have hXs (n : ℕ) : x/(r n)^2 ≤ 3/10 := by
    refine (div_le_self hx0 ?_).trans hxsmall
    exact one_le_pow₀ (hr1 n).le
  choose σ hσ0 hσy hσu c hcs hc2 θ hcθ using fun n => (kubota_dilation hg hx0 hb (hr1 n)).2 (hXs n)
  -- the reach tends to 3/4 and the distance to zero
  have hgap (n : ℕ) : (σ n - 3/4)^2 * (81/10240) + (x/(r n)^2 - 3*(σ n)^2/8)/25 ≤ M - u n := by
    have h1 := hσu n
    have h2 := kubota_cubic (hσ0 n)
    simp only [hu]
    linarith
  have hdiff : Tendsto (fun n => M - u n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := M)).sub hulim
    rwa [sub_self] at h
  have hsq : Tendsto (fun n => (σ n - 3/4)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n => (M - u n) * (10240/81)) atTop (𝓝 0) := by
      simpa using hdiff.mul_const (10240/81 : ℝ)
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h
    have h1 := hgap n
    have h2 := hσy n
    linarith
  have hσlim : Tendsto σ atTop (𝓝 (3/4)) := by
    have h1 : Tendsto (fun n => |σ n - 3/4|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h
      exact h.congr fun n => Real.sqrt_sq_eq_abs _
    have h2 := (tendsto_zero_iff_abs_tendsto_zero (fun n => σ n - 3/4)).mpr h1
    have h3 := h2.add_const (3/4 : ℝ)
    simpa using h3
  have hdlim : Tendsto (fun n => x/(r n)^2 - 3*(σ n)^2/8) atTop (𝓝 0) := by
    have h : Tendsto (fun n => (M - u n) * 25) atTop (𝓝 0) := by simpa using hdiff.mul_const (25:ℝ)
    refine squeeze_zero (fun n => by linarith [hσy n]) (fun n => ?_) h
    have h1 := hgap n
    have h2 : 0 ≤ (σ n - 3/4)^2 * (81/10240) := by positivity
    linarith
  have hx : x = 27/128 := by
    have h1 : Tendsto (fun n => x/(r n)^2 - 3*(σ n)^2/8) atTop (𝓝 (x - 3*(3/4)^2/8)) :=
      hXlim.sub (((hσlim.pow 2).const_mul 3).div_const 8)
    have h2 := tendsto_nhds_unique h1 hdlim
    norm_num at h2
    linarith
  -- the limit of the chosen omitted values
  have hcb (n : ℕ) : c n ∈ closedBall (0:ℂ) 2 := mem_closedBall_zero_iff.mpr (hc2 n)
  obtain ⟨c0, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq hcb
  have hc0re : c0.re = -(3/4) := by
    have h1 : Tendsto (fun n => (c (φ n)).re) atTop (𝓝 c0.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun n => (c (φ n)).re) atTop (𝓝 (-(3/4))) :=
      ((hσlim.comp hφ.tendsto_atTop).neg).congr fun n => (hcs (φ n)).symm
    exact tendsto_nhds_unique h1 h2
  have hrφ : Tendsto (fun n => r (φ n)) atTop (𝓝 1) := hrlim.comp hφ.tendsto_atTop
  have homit : ∀ z ∈ exterior, g z ≠ c0 := by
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
    set w : ℕ → ℂ := fun n => (r n : ℂ) * exp (θ n * Complex.I) with hw
    have onw (n : ℕ) : w n ∈ exterior := by
      change 1 < ‖(r n : ℂ) * exp (θ n * Complex.I)‖
      rw [norm_circle (hr0 n)]; exact hr1 n
    have hval : Tendsto (fun j => g (w (φ j))) atTop (𝓝 c0) := by
      have h : Tendsto (fun j => c (φ j) * (r (φ j) : ℂ)) atTop (𝓝 (c0 * ((1:ℝ):ℂ))) :=
        hlim.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hrφ)
      rw [Complex.ofReal_one, mul_one] at h
      refine h.congr fun j => ?_
      have : (r (φ j) : ℂ) ≠ 0 := by exact_mod_cast (hr0 (φ j)).ne'
      simp only [hcθ (φ j), hw, div_mul_cancel₀ _ this]
    rw [hgy] at him
    have h1 : ∀ᶠ j in atTop, r (φ j) < 1 + δ := hrφ.eventually (gt_mem_nhds (by linarith))
    obtain ⟨j, hj, hjr⟩ := ((hval.eventually him).and h1).exists
    obtain ⟨v, hv, hgv⟩ := hj
    have e : v = w (φ j) := hg.univalent (hSe hv) (onw _) hgv
    have h2 : 1 + δ < ‖w (φ j)‖ := e ▸ hv
    simp only [hw] at h2
    rw [norm_circle (hr0 _)] at h2
    linarith
  -- equality in the inequality for the map itself
  obtain ⟨H1, H3, H5, e1, e3, hineq, hcomb, hfive⟩ := kubota_main hg homit hb x
  have hline := kubota_line (y := x) (s := -(3/4)) (by rw [hx]; norm_num) (by norm_num)
    (by rw [hx]; norm_num) c0 hc0re
  have hval : kubotaF x (-(3/4)) = 729/163840 - x^2/2 := by
    unfold kubotaF; rw [hx]; norm_num
  rw [heq] at hineq
  rw [hval] at hline
  set v := c0.im with hv
  have hl : (5*x/2 - 5*x)^2 = 25*x^2/4 := by ring
  have hz : (‖H1 - ((5*x/2 - 5*x : ℝ) : ℂ)‖^2 + 3*‖H3‖^2 + 5*‖H5 - 1‖^2)/2 + 25/2*(3/4*v^2*(9*v^2/64)) ≤ 0 := by
    rw [sub_self, mul_zero, zero_mul, sub_zero, hl] at hineq
    rw [hM] at hineq
    linarith
  have n1 : 0 ≤ ‖H1 - ((5*x/2 - 5*x : ℝ) : ℂ)‖^2 := sq_nonneg _
  have n3 : 0 ≤ ‖H3‖^2 := sq_nonneg _
  have n5 : 0 ≤ ‖H5 - 1‖^2 := sq_nonneg _
  have nv : 0 ≤ 25/2*(3/4*v^2*(9*v^2/64)) := by positivity
  have z1 : ‖H1 - ((5*x/2 - 5*x : ℝ) : ℂ)‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) n1)
  have z3 : ‖H3‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) n3)
  have z5 : ‖H5 - 1‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) n5)
  have zv : v = 0 := by
    have h : 25/2*(3/4*v^2*(9*v^2/64)) ≤ 0 := by linarith
    have h4 : v^4 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (by norm_num : (4:ℕ) ≠ 0) |>.mp
      (le_antisymm h4 (by positivity))
  have hc0 : c0 = -(3/4) := by
    apply Complex.ext
    · rw [hc0re]; norm_num
    · rw [← hv, zv]; norm_num
  have hl2 : ((5*x/2 - 5*x : ℝ) : ℂ) = -135/256 := by rw [hx]; push_cast; ring
  have hb1 : forwardCoeff g 1 = 27/128 := by rw [hb, hx]; push_cast; ring
  have H1v : H1 = -135/256 := by rw [← hl2]; exact sub_eq_zero.mp (norm_eq_zero.mp z1)
  have H3v : H3 = 0 := norm_eq_zero.mp z3
  have hb2 : forwardCoeff g 2 = -27/256 := by
    rw [H1v, hb1, hc0, hl2] at e1
    linear_combination (-(2:ℂ)/5) * e1
  have hb3 : forwardCoeff g 3 = -243/65536 := by
    rw [H3v, hb1, hc0, hl2] at e3
    linear_combination (-(2:ℂ)/5) * e3
  refine ⟨hb1, hb2, hb3, ?_⟩
  have h5 := hcomb z1 z5
  rw [hfive, hl2, hc0, hb2, hx] at h5
  push_cast at h5 ⊢
  linear_combination (2/25:ℂ) * h5

/-- With these coefficients the fourth inverse coefficient has modulus `5533/16384 < 2/5`. -/
theorem kubota_fourth_inverse (hg : Sigma g) {x : ℝ} (hx0 : 0 ≤ x) (hb : forwardCoeff g 1 = (x:ℂ))
    (heq : (forwardCoeff g 4).re = 2/5 + 729/163840) :
    ‖inverseCoeff g 4‖ = 5533/16384 ∧ (5533/16384 : ℝ) < 2/5 := by
  obtain ⟨h1, h2, _, h4⟩ := kubota_fourth_equality hg hx0 hb heq
  refine ⟨?_, by norm_num⟩
  have e : inverseCoeff g 4 = -((5533/16384 : ℝ) : ℂ) := by
    rw [inverseCoeff_four hg, h1, h2, h4]
    push_cast
    ring
  rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

end Springer
