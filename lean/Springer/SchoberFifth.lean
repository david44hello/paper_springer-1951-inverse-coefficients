/-
The weak Grunsky inequality from the area inequality, the Grunsky inequality for the indices 1 and 3, and Schober's
bound `|B_5| ≤ 1 + |b_1|^2`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.CoefficientBounds

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Finset Polynomial
open scoped Topology Polynomial
namespace Springer

variable {g : ℂ → ℂ} {P Q : ℂ[X]} {H : ℂ → ℂ}

/-- If `P(g(z)) = Q(z) + H(1/z)` then `|Σ k q_k h_k| ≤ Σ k |q_k|^2`. -/
theorem grunsky_weak (hg : Sigma g) (h : LaurentSplit g P Q H) {N : ℕ} (hN : Q.natDegree ≤ N) (hN1 : 1 ≤ N) :
    ‖∑ k ∈ range (N+1), (k:ℂ) * Q.coeff k * taylorCoeff H k‖ ≤ ∑ k ∈ range (N+1), (k:ℝ) * ‖Q.coeff k‖ ^ 2 := by
  set A := ∑ k ∈ range (N+1), (k:ℝ) * ‖Q.coeff k‖ ^ 2 with hA
  set B := ∑ k ∈ range (N+1), (k:ℝ) * ‖taylorCoeff H k‖ ^ 2 with hB
  have hA0 : 0 ≤ A := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hBA : B ≤ A := area_inequality hg h hN hN1 N
  have term (k : ℕ) : ‖(k:ℂ) * Q.coeff k * taylorCoeff H k‖
      = Real.sqrt ((k:ℝ) * ‖Q.coeff k‖ ^ 2) * Real.sqrt ((k:ℝ) * ‖taylorCoeff H k‖ ^ 2) := by
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [norm_mul, norm_mul, Complex.norm_natCast, Real.sqrt_mul hk, Real.sqrt_mul hk,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    linear_combination (-(‖Q.coeff k‖ * ‖taylorCoeff H k‖)) * (Real.mul_self_sqrt hk)
  calc _ ≤ ∑ k ∈ range (N+1), ‖(k:ℂ) * Q.coeff k * taylorCoeff H k‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (N+1), Real.sqrt ((k:ℝ) * ‖Q.coeff k‖ ^ 2) * Real.sqrt ((k:ℝ) * ‖taylorCoeff H k‖ ^ 2) :=
        sum_congr rfl fun k _ => term k
    _ ≤ Real.sqrt A * Real.sqrt B :=
        Real.sum_sqrt_mul_sqrt_le _ (fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ ≤ Real.sqrt A * Real.sqrt A := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBA) (Real.sqrt_nonneg _)
    _ = A := Real.mul_self_sqrt hA0

/-- The splitting of `g` itself. -/
private theorem split_linear (hg : Sigma g) :
    ∃ E : ℂ → ℂ, LaurentSplit g X X E ∧ ∀ k, 1 ≤ k → taylorCoeff E k = forwardCoeff g k := by
  have rep : ∀ t ∈ disc, t ≠ 0 → t ^ 1 * (X : ℂ[X]).eval (g t⁻¹) = profile g t := by
    intro t _ ht
    rw [pow_one, eval_X, profile_of_ne ht]
  obtain ⟨E, hE, hc, _⟩ := faber_split g X (n := 1) le_rfl hg.regular rep (profile_taylor_zero g)
    (fun k h1 h2 => by
      have : k = 1 := by omega
      rw [this, profile_taylor_one hg])
  refine ⟨E, by rwa [pow_one] at hE, fun k hk => ?_⟩
  rw [hc k hk, profile_taylor_succ]

/-- The splitting of the third Faber polynomial of `g`. -/
private theorem split_cubic (hg : Sigma g) :
    ∃ W : ℂ → ℂ, LaurentSplit g (X ^ 3 - C (3 * forwardCoeff g 1) * X - C (3 * forwardCoeff g 2)) (X ^ 3) W ∧
      taylorCoeff W 1 = 3 * forwardCoeff g 3 ∧
      taylorCoeff W 3 = 3 * (forwardCoeff g 5 + forwardCoeff g 1 * forwardCoeff g 3 + forwardCoeff g 2 ^ 2
        + forwardCoeff g 1 ^ 3 / 3) := by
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
  obtain ⟨W, hW, hc, _⟩ := faber_split g P (n := 3) (by norm_num) hVa rep h0 hlow
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hc 1 le_rfl, coef]
    simp [sum_range_succ, p0, p1, p2, p4]
    ring
  · rw [hc 3 (by norm_num), coef]
    simp [sum_range_succ, p0, p1, p2, p3, p4, p6]
    ring

/-- **Grunsky's inequality** for the indices `1` and `3`: a bound for the whole quadratic form. -/
theorem grunsky_one_three (hg : Sigma g) (a : ℂ) :
    ‖forwardCoeff g 5 + forwardCoeff g 1 * forwardCoeff g 3 + forwardCoeff g 2 ^ 2
      + forwardCoeff g 1 ^ 3 / 3 + 2 * a * forwardCoeff g 3 + a ^ 2 * forwardCoeff g 1‖ ≤ 1/3 + ‖a‖^2 := by
  obtain ⟨E, hE, hEc⟩ := split_linear hg
  obtain ⟨W, hW, hW1, hW3⟩ := split_cubic hg
  set b1 := forwardCoeff g 1
  set b3 := forwardCoeff g 3
  set R : ℂ[X] := X ^ 3 - C (3 * b1) * X - C (3 * forwardCoeff g 2) with hR
  have hEa : AnalyticAt ℂ E 0 := hE.analytic 0 (by simp [disc])
  have hWa : AnalyticAt ℂ W 0 := hW.analytic 0 (by simp [disc])
  set Q : ℂ[X] := C (1/3) * X ^ 3 + C a * X with hQ
  set H : ℂ → ℂ := fun t => 1/3 * W t + a * E t with hH
  have split : LaurentSplit g (C (1/3) * R + C a * X) Q H := by
    refine ⟨fun t ht => (analyticAt_const.mul (hW.analytic t ht)).add (analyticAt_const.mul (hE.analytic t ht)),
      by simp [hH, hW.zero, hE.zero], fun z hz => ?_⟩
    have h1 := hW.split z hz
    have h2 := hE.split z hz
    rw [eval_X, eval_X] at h2
    rw [eval_pow, eval_X] at h1
    simp only [hQ, hH, eval_add, eval_mul, eval_C, eval_pow, eval_X, h1]
    rw [h2]
    ring
  have hdeg : Q.natDegree ≤ 3 := by
    rw [hQ]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))
  have key := grunsky_weak hg split hdeg (by norm_num)
  have q0 : Q.coeff 0 = 0 := by simp [hQ, coeff_X]
  have q1 : Q.coeff 1 = a := by simp [hQ, coeff_X]
  have q2 : Q.coeff 2 = 0 := by simp [hQ, coeff_X]
  have q3 : Q.coeff 3 = 1/3 := by simp [hQ, coeff_X]
  have hcomb (k : ℕ) : taylorCoeff H k = 1/3 * taylorCoeff W k + a * taylorCoeff E k := by
    have h1 : AnalyticAt ℂ (fun t => 1/3 * W t) 0 := analyticAt_const.mul hWa
    have h2 : AnalyticAt ℂ (fun t => a * E t) 0 := analyticAt_const.mul hEa
    rw [hH, taylorCoeff_add h1 h2, taylorCoeff_const_mul, taylorCoeff_const_mul]
  have c1 : taylorCoeff H 1 = b3 + a * b1 := by
    rw [hcomb, hW1, hEc 1 le_rfl]; ring
  have c3 : taylorCoeff H 3 = (forwardCoeff g 5 + b1 * b3 + forwardCoeff g 2 ^ 2 + b1 ^ 3 / 3) + a * b3 := by
    rw [hcomb, hW3, hEc 3 (by norm_num)]; ring
  have n3 : ‖(1/3 : ℂ)‖ = 1/3 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
  simp only [sum_range_succ, sum_range_zero, q0, q1, q2, q3, c1, c3, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, mul_zero, zero_add, add_zero, one_mul, norm_zero, n3] at key
  refine le_trans (le_of_eq (congrArg norm ?_)) (key.trans_eq ?_)
  · ring
  · ring

/-- **Grunsky's inequality** for the index `2`: `|b_3 + b_1^2 / 2| ≤ 1/2`. -/
theorem grunsky_two (hg : Sigma g) : ‖forwardCoeff g 3 + forwardCoeff g 1 ^ 2 / 2‖ ≤ 1/2 := by
  set b1 := forwardCoeff g 1 with hb1
  set p := profile g with hp
  have hpa := profile_analytic_zero hg
  set R : ℂ[X] := X ^ 2 - C (2 * b1) with hR
  set V : ℂ → ℂ := fun t => p t * p t - 2 * b1 * t ^ 2 with hV
  have hVa : AnalyticOnNhd ℂ V disc := fun t ht =>
    ((hg.regular t ht).mul (hg.regular t ht)).sub (analyticAt_const.mul (analyticAt_id.pow 2))
  have rep : ∀ t ∈ disc, t ≠ 0 → t ^ 2 * R.eval (g t⁻¹) = V t := by
    intro t _ ht
    simp only [hR, hV, hp, profile_of_ne ht, eval_sub, eval_pow, eval_X, eval_C]
    ring
  have coef : ∀ n, taylorCoeff V n
      = (∑ i ∈ range (n+1), taylorCoeff p i * taylorCoeff p (n-i)) - 2 * b1 * (if n = 2 then 1 else 0) := by
    intro n
    have a2 : AnalyticAt ℂ (fun t => p t * p t) 0 := hpa.mul hpa
    have a6 : AnalyticAt ℂ (fun t : ℂ => 2 * b1 * t ^ 2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
    have hpp : AnalyticAt ℂ p 0 := hpa
    simp only [hV]
    rw [taylorCoeff_sub a2 a6, taylorCoeff_mul hpp hpp, taylorCoeff_const_mul, taylorCoeff_pow]
  have p0 : taylorCoeff p 0 = 1 := profile_taylor_zero g
  have p1 : taylorCoeff p 1 = 0 := profile_taylor_one hg
  have p2 : taylorCoeff p 2 = b1 := rfl
  have p4 : taylorCoeff p 4 = forwardCoeff g 3 := rfl
  have h0 : taylorCoeff V 0 = 1 := by
    rw [coef]
    simp [sum_range_succ, p0]
  have hlow : ∀ k, 1 ≤ k → k ≤ 2 → taylorCoeff V k = 0 := by
    intro k hk hk2
    rw [coef]
    interval_cases k <;> simp [sum_range_succ, p0, p1, p2] <;> ring
  have key := faber_coefficient_le hg R (n := 2) (by norm_num) hVa rep h0 hlow
  have four : taylorCoeff V (2*2) = 2 * (forwardCoeff g 3 + b1 ^ 2 / 2) := by
    rw [coef]
    simp [sum_range_succ, p0, p1, p2, p4]
    ring
  rw [four, norm_mul, RCLike.norm_ofNat] at key
  linarith

/-- The first two terms of the area theorem. -/
theorem area_two_terms (hg : Sigma g) : ‖forwardCoeff g 1‖^2 + 2 * ‖forwardCoeff g 2‖^2 ≤ 1 := by
  obtain ⟨E, hE, hEc⟩ := split_linear hg
  have h := area_inequality hg hE (N := 1) natDegree_X_le le_rfl 2
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
    one_mul, coeff_X_one, norm_one, one_pow, hEc 1 le_rfl, hEc 2 (by norm_num)] at h
  exact h

/-- **Schober's bound** `|B_5| ≤ 1 + |b_1|^2`. -/
theorem schober_fifth (hg : Sigma g) : ‖inverseCoeff g 5‖ ≤ 1 + ‖forwardCoeff g 1‖^2 := by
  set b1 := forwardCoeff g 1 with hb1
  set b2 := forwardCoeff g 2 with hb2
  set b3 := forwardCoeff g 3 with hb3
  set b5 := forwardCoeff g 5 with hb5
  have formula : inverseCoeff g 5 = -(b5 + 4 * b1 * b3 + 2 * b2^2 + 2 * b1^3) := by
    set p := profile g with hp
    have hpa := profile_analytic_zero hg
    have h := inverse_residue hg (n := 5) (by norm_num)
    have p0 : taylorCoeff p 0 = 1 := profile_taylor_zero g
    have p1 : taylorCoeff p 1 = 0 := profile_taylor_one hg
    have p2 : taylorCoeff p 2 = b1 := rfl
    have p3 : taylorCoeff p 3 = b2 := rfl
    have p4 : taylorCoeff p 4 = b3 := rfl
    have p6 : taylorCoeff p 6 = b5 := rfl
    have hpp : AnalyticAt ℂ p 0 := hpa
    have a2 : AnalyticAt ℂ (fun t => p t * p t) 0 := hpp.mul hpp
    have a3 : AnalyticAt ℂ (fun t => p t * p t * p t) 0 := a2.mul hpp
    have a4 : AnalyticAt ℂ (fun t => p t * p t * p t * p t) 0 := a3.mul hpp
    have e : (fun t => p t^5) = fun t => p t * p t * p t * p t * p t := by funext t; ring
    rw [← hp, e, taylorCoeff_mul a4 hpp] at h
    simp only [taylorCoeff_mul a3 hpp, taylorCoeff_mul a2 hpp, taylorCoeff_mul hpp hpp] at h
    simp [sum_range_succ, p0, p1, p2, p3, p4, p6] at h
    linear_combination (1/5:ℂ) * h
  set x := ‖b1‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have area := area_two_terms hg
  rw [← hb1, ← hb2, ← hx] at area
  have hx1 : x ≤ 1 := by
    have : x^2 ≤ 1 := by nlinarith [sq_nonneg ‖b2‖]
    exact (sq_le_one_iff₀ hx0).mp this
  have G := grunsky_one_three hg b1
  rw [← hb1, ← hb2, ← hb3, ← hb5, ← hx] at G
  have G2 := grunsky_two hg
  rw [← hb1, ← hb3] at G2
  set U : ℂ := b5 + b1 * b3 + b2 ^ 2 + b1 ^ 3 / 3 + 2 * b1 * b3 + b1 ^ 2 * b1 with hU
  set W : ℂ := b1 * (b3 + b1 ^ 2 / 2) with hW
  set V : ℂ := b2^2 + 1/6 * b1^3 with hV
  have split : inverseCoeff g 5 = -(U + (W + V)) := by rw [formula, hU, hW, hV]; ring
  have hWn : ‖W‖ ≤ x/2 := by
    rw [hW, norm_mul, ← hx]
    have := mul_le_mul_of_nonneg_left G2 hx0
    linarith
  have hVn : ‖V‖ ≤ ‖b2‖^2 + 1/6 * x^3 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_pow, norm_pow, norm_div, norm_one, RCLike.norm_ofNat]
  have last : x/2 + (‖b2‖^2 + 1/6 * x^3) ≤ 2/3 := by
    have h2 : (x-1)^3 ≤ 0 := by
      have : x - 1 ≤ 0 := by linarith
      calc (x-1)^3 = (x-1) * (x-1)^2 := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    nlinarith
  rw [split, norm_neg]
  have t1 := norm_add_le U (W + V)
  have t2 := norm_add_le W V
  linarith

end Springer
