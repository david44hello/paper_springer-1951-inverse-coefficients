/-
The inverse coefficients of low order in terms of the coefficients of the map, the case of vanishing initial
coefficients, and the size of the conjectured bound at even orders.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.Residue
public import Springer.AbstractClaims

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Complex Finset
open scoped Topology
namespace Springer

private theorem profile_analyticAt {g : ℂ → ℂ} (hg : Sigma g) : AnalyticAt ℂ (profile g) 0 :=
  hg.regular _ (by simp [disc])

private theorem profile_coeff_zero (g : ℂ → ℂ) : taylorCoeff (profile g) 0 = 1 := by
  simp [taylorCoeff]

private theorem profile_coeff_one {g : ℂ → ℂ} (hg : Sigma g) : taylorCoeff (profile g) 1 = 0 := by
  simp [taylorCoeff, hg.centered]

private theorem profile_coeff_succ (g : ℂ → ℂ) (k : ℕ) :
    taylorCoeff (profile g) (k+1) = forwardCoeff g k := rfl

/-- When the coefficients of orders `1` to `m` of `P` vanish and `P 0 = 1`, the coefficients of `P ^ n` up to order
`2 m + 1` are `n` times those of `P`. -/
private theorem taylorCoeff_pow_of_gap {P : ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (h0 : taylorCoeff P 0 = 1) {m : ℕ}
    (hgap : ∀ j, 1 ≤ j → j ≤ m → taylorCoeff P j = 0) (n : ℕ) :
    ∀ j ≤ 2*m+1, taylorCoeff (fun t => P t^n) j = if j = 0 then 1 else (n:ℂ) * taylorCoeff P j := by
  induction n with
  | zero =>
    intro j _
    have h : (fun t : ℂ => P t^0) = fun t : ℂ => t^0 := by funext t; simp
    rw [h, taylorCoeff_pow]
    simp
  | succ n ih =>
    intro j hj
    have hpow : AnalyticAt ℂ (fun t => P t^n) 0 := hP.pow n
    have hsplit : (fun t => P t^(n+1)) = fun t => P t^n * P t := by funext t; rw [pow_succ]
    rw [hsplit, taylorCoeff_mul hpow hP]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [ih 0 (by omega), h0]
    rw [ite_eq_right (by omega : j ≠ 0), sum_range_succ]
    have hlast : taylorCoeff (fun t => P t^n) j * taylorCoeff P (j-j) = (n:ℂ) * taylorCoeff P j := by
      rw [ih j hj, ite_eq_right (by omega : j ≠ 0), Nat.sub_self, h0, mul_one]
    have hrest : ∑ i ∈ range j, taylorCoeff (fun t => P t^n) i * taylorCoeff P (j-i) = taylorCoeff P j := by
      rw [sum_eq_single 0]
      · rw [ih 0 (by omega), ite_eq_left rfl, one_mul, Nat.sub_zero]
      · intro i hi hi0
        have hij : i < j := mem_range.mp hi
        by_cases hsmall : i ≤ m
        · rw [ih i (by omega), ite_eq_right hi0, hgap i (by omega) hsmall, mul_zero, zero_mul]
        · rw [hgap (j-i) (by omega) (by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr hpos) h
    rw [hlast, hrest]
    push_cast
    ring

/-- If `b_1 = ... = b_(m-1) = 0`, then `B_(2m) = -b_(2m)`. -/
theorem inverseCoeff_even_of_gap {g : ℂ → ℂ} (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0) :
    inverseCoeff g (2*m) = -forwardCoeff g (2*m) := by
  have hz : ∀ j, 1 ≤ j → j ≤ m → taylorCoeff (profile g) j = 0 := by
    intro j hj hjm
    obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact profile_coeff_one hg
    · exact hgap k hk (by omega)
  have hpow := taylorCoeff_pow_of_gap (profile_analyticAt hg) (profile_coeff_zero g) hz (2*m) (2*m+1) le_rfl
  rw [ite_eq_right (by omega : 2*m+1 ≠ 0), profile_coeff_succ] at hpow
  have H := inverse_residue hg (by omega : 2*m ≠ 0)
  rw [hpow] at H
  have hne : ((2*m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2*m ≠ 0)
  exact mul_left_cancel₀ hne (by rw [H]; ring)

/-- `B_2 = -b_2`. -/
theorem inverseCoeff_two {g : ℂ → ℂ} (hg : Sigma g) : inverseCoeff g 2 = -forwardCoeff g 2 :=
  inverseCoeff_even_of_gap hg (m := 1) le_rfl (fun k hk hk1 => by omega)

private theorem square_coeffs {g : ℂ → ℂ} (hg : Sigma g) :
    taylorCoeff (fun t => profile g t^2) 0 = 1 ∧ taylorCoeff (fun t => profile g t^2) 1 = 0 ∧
    taylorCoeff (fun t => profile g t^2) 2 = 2 * forwardCoeff g 1 ∧
    taylorCoeff (fun t => profile g t^2) 3 = 2 * forwardCoeff g 2 ∧
    taylorCoeff (fun t => profile g t^2) 4 = 2 * forwardCoeff g 3 + forwardCoeff g 1^2 ∧
    taylorCoeff (fun t => profile g t^2) 5 = 2 * forwardCoeff g 4 + 2 * forwardCoeff g 1 * forwardCoeff g 2 ∧
    taylorCoeff (fun t => profile g t^2) 6 =
      2 * forwardCoeff g 5 + 2 * forwardCoeff g 1 * forwardCoeff g 3 + forwardCoeff g 2^2 := by
  have hP := profile_analyticAt hg
  have hsq : (fun t => profile g t^2) = fun t => profile g t * profile g t := by funext t; rw [sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hsq, taylorCoeff_mul hP hP]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      profile_coeff_zero, profile_coeff_one hg, profile_coeff_succ, mul_zero, zero_mul, add_zero, mul_one, one_mul]
    try ring

/-- `B_3 = -(b_3 + b_1^2)`. -/
theorem inverseCoeff_three {g : ℂ → ℂ} (hg : Sigma g) :
    inverseCoeff g 3 = -(forwardCoeff g 3 + forwardCoeff g 1^2) := by
  have hP := profile_analyticAt hg
  obtain ⟨s0, s1, s2, s3, s4, -, -⟩ := square_coeffs hg
  have hcube : (fun t => profile g t^3) = fun t => profile g t^2 * profile g t := by funext t; rw [pow_succ]
  have hc : taylorCoeff (fun t => profile g t^3) 4 = 3 * forwardCoeff g 3 + 3 * forwardCoeff g 1^2 := by
    have hP2 : AnalyticAt ℂ (fun t => profile g t^2) 0 := hP.pow 2
    rw [hcube, taylorCoeff_mul hP2 hP]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, s4, profile_coeff_zero, profile_coeff_one hg, profile_coeff_succ,
      mul_zero, zero_mul, add_zero, mul_one, one_mul]
    ring
  have H := inverse_residue hg (by decide : 3 ≠ 0)
  rw [hc] at H
  push_cast at H
  linear_combination H/3

/-- `B_4 = -(b_4 + 3 b_1 b_2)`. -/
theorem inverseCoeff_four {g : ℂ → ℂ} (hg : Sigma g) :
    inverseCoeff g 4 = -(forwardCoeff g 4 + 3 * forwardCoeff g 1 * forwardCoeff g 2) := by
  have hP := profile_analyticAt hg
  obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := square_coeffs hg
  have hfour : (fun t => profile g t^4) = fun t => profile g t^2 * profile g t^2 := by
    funext t; rw [← pow_add]
  have hc : taylorCoeff (fun t => profile g t^4) 5 =
      4 * forwardCoeff g 4 + 12 * forwardCoeff g 1 * forwardCoeff g 2 := by
    have hP2 : AnalyticAt ℂ (fun t => profile g t^2) 0 := hP.pow 2
    rw [hfour, taylorCoeff_mul hP2 hP2]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, s4, s5, mul_zero, zero_mul, add_zero, mul_one, one_mul]
    ring
  have H := inverse_residue hg (by decide : 4 ≠ 0)
  rw [hc] at H
  push_cast at H
  linear_combination H/4

/-- If `b_1 = 0`, then `B_5 = -(b_5 + 2 b_2^2)`. -/
theorem inverseCoeff_five_of_first_zero {g : ℂ → ℂ} (hg : Sigma g) (h1 : forwardCoeff g 1 = 0) :
    inverseCoeff g 5 = -(forwardCoeff g 5 + 2 * forwardCoeff g 2^2) := by
  have hP := profile_analyticAt hg
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := square_coeffs hg
  rw [h1] at s2 s4 s5 s6
  have c2 : taylorCoeff (profile g) 2 = 0 := h1
  have hfour : (fun t => profile g t^4) = fun t => profile g t^2 * profile g t^2 := by
    funext t; rw [← pow_add]
  have q : ∀ j ≤ 6, taylorCoeff (fun t => profile g t^4) j =
      ∑ i ∈ range (j+1), taylorCoeff (fun t => profile g t^2) i * taylorCoeff (fun t => profile g t^2) (j-i) := by
    intro j _
    have hP2 : AnalyticAt ℂ (fun t => profile g t^2) 0 := hP.pow 2
    rw [hfour, taylorCoeff_mul hP2 hP2]
  have q0 : taylorCoeff (fun t => profile g t^4) 0 = 1 := by
    rw [q 0 (by omega)]; simp [s0]
  have q3 : taylorCoeff (fun t => profile g t^4) 3 = 4 * forwardCoeff g 2 := by
    rw [q 3 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, mul_zero, zero_mul, add_zero, mul_one, one_mul]
    ring
  have q4 : taylorCoeff (fun t => profile g t^4) 4 = 4 * forwardCoeff g 3 := by
    rw [q 4 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, s4, mul_zero, zero_mul, add_zero, mul_one, one_mul, zero_pow two_ne_zero]
    ring
  have q5 : taylorCoeff (fun t => profile g t^4) 5 = 4 * forwardCoeff g 4 := by
    rw [q 5 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, s4, s5, mul_zero, zero_mul, add_zero, mul_one, one_mul, zero_pow two_ne_zero]
    ring
  have q6 : taylorCoeff (fun t => profile g t^4) 6 = 4 * forwardCoeff g 5 + 6 * forwardCoeff g 2^2 := by
    rw [q 6 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      s0, s1, s2, s3, s4, s5, s6, mul_zero, zero_mul, add_zero, mul_one, one_mul, zero_pow two_ne_zero]
    ring
  have q1 : taylorCoeff (fun t => profile g t^4) 1 = 0 := by
    rw [q 1 (by omega)]; simp [sum_range_succ, s0, s1]
  have q2 : taylorCoeff (fun t => profile g t^4) 2 = 0 := by
    rw [q 2 (by omega)]; simp [sum_range_succ, s0, s1, s2]
  have hfive : (fun t => profile g t^5) = fun t => profile g t^4 * profile g t := by funext t; rw [pow_succ]
  have hc : taylorCoeff (fun t => profile g t^5) 6 = 5 * forwardCoeff g 5 + 10 * forwardCoeff g 2^2 := by
    have hP4 : AnalyticAt ℂ (fun t => profile g t^4) 0 := hP.pow 4
    rw [hfive, taylorCoeff_mul hP4 hP]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_self, Nat.sub_zero,
      q0, q1, q2, q3, q4, q5, q6, c2, profile_coeff_zero, profile_coeff_one hg, profile_coeff_succ,
      mul_zero, zero_mul, add_zero, mul_one, one_mul]
    ring
  have H := inverse_residue hg (by decide : 5 ≠ 0)
  rw [hc] at H
  push_cast at H
  linear_combination H/5

/-- The values `b_1 = 27/128`, `b_2 = -27/256`, `b_4 = 2/5 + 729/163840` give `|B_4| = 5533/16384 < 2/5`. -/
theorem fourth_inverse_of_values {g : ℂ → ℂ} (hg : Sigma g) (h1 : forwardCoeff g 1 = 27/128)
    (h2 : forwardCoeff g 2 = -(27/256)) (h4 : forwardCoeff g 4 = 2/5 + 729/163840) :
    ‖inverseCoeff g 4‖ = 5533/16384 ∧ ‖inverseCoeff g 4‖ < 2/5 := by
  have hv : inverseCoeff g 4 = -(((5533/16384 : ℝ)) : ℂ) := by
    rw [inverseCoeff_four hg, h1, h2, h4]; push_cast; ring
  have hn : ‖inverseCoeff g 4‖ = 5533/16384 := by
    rw [hv, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  exact ⟨hn, by rw [hn]; norm_num⟩

/-- When `n + 1` is not prime and `n` is even, the conjectured bound exceeds `2 / (n + 1)`. -/
theorem two_div_lt_sigmaBound {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (hp : ¬(n+1).Prime) :
    2/((n:ℝ)+1) < sigmaBound n := by
  set q := (n+1).minFac with hq
  set k := (n+1)/q with hk
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hodd : ¬2 ∣ n+1 := by
    obtain ⟨r, hr⟩ := hn; omega
  have hq3 : 3 ≤ q := by
    have h2q : q ≠ 2 := fun h => hodd (h ▸ Nat.minFac_dvd (n+1))
    have := hqp.two_le; omega
  have hkq : q*k = n+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hqk : q ≤ k := by
    have h := Nat.minFac_le_div (n := n+1) (by omega) hp
    exact h
  have hk3 : 3 ≤ k := hq3.trans hqk
  have hqR : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq3
  have hkR : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk3
  have hqpos : (0:ℝ) < q := by linarith
  have hx : (k:ℝ)+1 ≤ 2*(n:ℝ)/(q:ℝ) := by
    have hnR : (n:ℝ) = q*k - 1 := by
      have : ((q*k : ℕ):ℝ) = ((n+1 : ℕ):ℝ) := by rw [hkq]
      push_cast at this; linarith
    rw [le_div_iff₀ hqpos, hnR]
    nlinarith [mul_le_mul hqR hkR (by norm_num) (by linarith : (0:ℝ) ≤ q)]
  have hprod : (((k+1).factorial : ℕ):ℝ) ≤ ∏ j ∈ range k, (2*(n:ℝ)/(q:ℝ) - j) := by
    have hfac : (((k+1).factorial : ℕ):ℝ) = ∏ j ∈ range k, ((k:ℝ)+1 - j) := by
      have h : ∀ r ≤ k, ∏ j ∈ range r, ((k:ℝ)+1 - j) = (((k+1).descFactorial r : ℕ):ℝ) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ih =>
          rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
            Nat.cast_sub (by omega : r ≤ k+1)]
          push_cast; ring
      rw [h k le_rfl]
      have hd : (k+1).descFactorial k = (k+1).factorial := by
        have := Nat.factorial_mul_descFactorial (n := k+1) (k := k) (by omega)
        simpa using this
      rw [hd]
    rw [hfac]
    apply Finset.prod_le_prod₀
    · intro j hj
      have : (j:ℝ) < k := by exact_mod_cast mem_range.mp hj
      linarith
    · intro j _; linarith
  have hbin : (k:ℝ)+1 ≤ realBinom (2*(n:ℝ)/(q:ℝ)) k := by
    unfold realBinom
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
    refine le_trans (le_of_eq ?_) hprod
    rw [Nat.factorial_succ]; push_cast; ring
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hσ : sigmaBound n = realBinom (2*(n:ℝ)/(q:ℝ)) k / n := rfl
  rw [hσ, div_lt_div_iff₀ (by positivity) hnpos]
  nlinarith

/-- At every even order the conjectured bound is at least `2 / (n + 1)`, with equality exactly when `n + 1` is
prime. -/
theorem two_div_le_sigmaBound {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    2/((n:ℝ)+1) ≤ sigmaBound n ∧ (sigmaBound n = 2/((n:ℝ)+1) ↔ (n+1).Prime) := by
  by_cases hp : (n+1).Prime
  · have h := sigmaBound_of_prime (by omega : 1 ≤ n) hp
    exact ⟨h.ge, fun _ => hp, fun _ => h⟩
  · have h := two_div_lt_sigmaBound hn h2 hp
    exact ⟨h.le, fun e => absurd e h.ne', fun e => absurd e hp⟩

/-- For maps with `b_1 = ... = b_(m-1) = 0` that satisfy the Jenkins-Duren bound `|b_(2m)| ≤ 2 / (2m+1)`, taken
here as an argument, the conjectured inequality holds at the order `2 m`. -/
theorem even_bound_of_gap {g : ℂ → ℂ} (hg : Sigma g) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ k, 1 ≤ k → k < m → forwardCoeff g k = 0)
    (hJD : ‖forwardCoeff g (2*m)‖ ≤ 2/(2*(m:ℝ)+1)) :
    ‖inverseCoeff g (2*m)‖ ≤ sigmaBound (2*m) := by
  rw [inverseCoeff_even_of_gap hg hm hgap, norm_neg]
  have h := (two_div_le_sigmaBound (n := 2*m) (even_two_mul m) (by omega)).1
  push_cast at h
  exact hJD.trans h

end Springer
