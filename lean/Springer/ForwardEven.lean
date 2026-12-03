/-
The analogue `|b_n| ≤ 2/(n+1)` of Springer's conjecture fails at every even `n ≥ 6` (in fact every `n ≥ 6`).
For `m = n + 1 ≥ 7` and small `a > 0` with `b = a²/(2m)`, the algebraic map `g(z) = z v(1/z)² - 2a/m` defined
by `v^m - a t v^{m-2} = 1 - b(t² + t^{m-2}) + t^m`, `v(0) = 1`, belongs to the class and satisfies
`b_{m-1} = 2/m + ((m-2)/(2m⁴)) a⁴ + O(a⁵) > 2/m`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.CoefficientBounds

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric Finset Polynomial
open scoped Real Topology Polynomial ComplexConjugate
namespace Springer
namespace ForwardEven

/-! ### Chebyshev polynomials and roots on the unit circle -/

private def chebT : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => C 2 * X * chebT (k + 1) - chebT k

private def chebU : ℕ → ℂ[X]
  | 0 => 1
  | 1 => C 2 * X
  | k + 2 => C 2 * X * chebU (k + 1) - chebU k

private theorem chebT_eval_mean {s : ℂ} (hs : s ≠ 0) :
    ∀ k : ℕ, (chebT k).eval ((s + s⁻¹) / 2) = (s ^ k + s⁻¹ ^ k) / 2
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
    simp only [chebT, eval_sub, eval_mul, eval_C, eval_X]
    rw [chebT_eval_mean hs (k + 1), chebT_eval_mean hs k]
    have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
    calc 2 * ((s + s⁻¹) / 2) * ((s ^ (k + 1) + s⁻¹ ^ (k + 1)) / 2) - (s ^ k + s⁻¹ ^ k) / 2
        = (s ^ (k + 2) + s⁻¹ ^ (k + 2) + (s * s⁻¹) * (s ^ k + s⁻¹ ^ k) - (s ^ k + s⁻¹ ^ k)) / 2 := by ring
      _ = (s ^ (k + 2) + s⁻¹ ^ (k + 2)) / 2 := by rw [hss]; ring

private theorem chebT_eval_cos (k : ℕ) (φ : ℝ) :
    (chebT k).eval (Real.cos φ : ℂ) = (Real.cos ((k : ℝ) * φ) : ℂ) := by
  set s : ℂ := exp ((φ : ℂ) * I) with hs
  have hs0 : s ≠ 0 := exp_ne_zero _
  have hmean : (s + s⁻¹) / 2 = (Real.cos φ : ℂ) := by
    rw [hs, ← Complex.exp_neg, Complex.exp_mul_I,
      show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hpow : (s ^ k + s⁻¹ ^ k) / 2 = (Real.cos ((k : ℝ) * φ) : ℂ) := by
    rw [hs, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have e1 : (k : ℂ) * ((φ : ℂ) * I) = (((k : ℝ) * φ : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : (k : ℂ) * -((φ : ℂ) * I) = ((-((k : ℝ) * φ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [← hmean, chebT_eval_mean hs0 k, hpow]

private theorem chebT_deg_coeff :
    ∀ k : ℕ, (chebT k).natDegree ≤ k ∧ (1 ≤ k → (chebT k).coeff k = (2 : ℂ) ^ (k - 1))
  | 0 => ⟨by simp [chebT], fun h => by omega⟩
  | 1 => ⟨by simp [chebT], fun _ => by simp [chebT]⟩
  | k + 2 => by
    obtain ⟨hd1, hc1⟩ := chebT_deg_coeff (k + 1)
    obtain ⟨hd0, _⟩ := chebT_deg_coeff k
    constructor
    · simp only [chebT]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hd0.trans (by omega)))
      have h1 : (C (2 : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      exact (natDegree_mul_le).trans (by omega)
    · intro _
      simp only [chebT, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
      have h0 : (chebT k).coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, sub_zero, hc1 (by omega)]
      rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ]
      ring

private theorem chebU_eval_mean {s : ℂ} (hs : s ≠ 0) :
    ∀ k : ℕ, (s⁻¹ - s) * (chebU k).eval ((s + s⁻¹) / 2) = s⁻¹ ^ (k + 1) - s ^ (k + 1)
  | 0 => by simp [chebU]
  | 1 => by simp only [chebU, eval_mul, eval_C, eval_X]; ring
  | k + 2 => by
    simp only [chebU, eval_sub, eval_mul, eval_C, eval_X]
    have h1 := chebU_eval_mean hs (k + 1)
    have h0 := chebU_eval_mean hs k
    have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
    calc (s⁻¹ - s) * (2 * ((s + s⁻¹) / 2) * (chebU (k + 1)).eval ((s + s⁻¹) / 2)
            - (chebU k).eval ((s + s⁻¹) / 2))
        = (s + s⁻¹) * ((s⁻¹ - s) * (chebU (k + 1)).eval ((s + s⁻¹) / 2))
            - (s⁻¹ - s) * (chebU k).eval ((s + s⁻¹) / 2) := by ring
      _ = (s + s⁻¹) * (s⁻¹ ^ (k + 2) - s ^ (k + 2)) - (s⁻¹ ^ (k + 1) - s ^ (k + 1)) := by rw [h1, h0]
      _ = s⁻¹ ^ (k + 3) - s ^ (k + 3) + (s * s⁻¹ - 1) * (s⁻¹ ^ (k + 1) - s ^ (k + 1)) := by ring
      _ = s⁻¹ ^ (k + 3) - s ^ (k + 3) := by rw [hss]; ring

private theorem chebU_eval_cos (k : ℕ) (φ : ℝ) :
    (Real.sin φ : ℂ) * (chebU k).eval (Real.cos φ : ℂ) = (Real.sin (((k + 1 : ℕ) : ℝ) * φ) : ℂ) := by
  set s : ℂ := exp ((φ : ℂ) * I) with hs
  have hs0 : s ≠ 0 := exp_ne_zero _
  have hmean : (s + s⁻¹) / 2 = (Real.cos φ : ℂ) := by
    rw [hs, ← Complex.exp_neg, Complex.exp_mul_I,
      show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hdiff (n : ℕ) : s⁻¹ ^ n - s ^ n = -((2 * Real.sin ((n : ℝ) * φ) : ℝ) : ℂ) * I := by
    rw [hs, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have e1 : (n : ℂ) * ((φ : ℂ) * I) = (((n : ℝ) * φ : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : (n : ℂ) * -((φ : ℂ) * I) = ((-((n : ℝ) * φ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have h1 := chebU_eval_mean hs0 k
  rw [hmean, show s⁻¹ - s = s⁻¹ ^ 1 - s ^ 1 by simp, hdiff 1, hdiff (k + 1)] at h1
  simp only [Nat.cast_one, one_mul] at h1
  have h2I : -((2 : ℂ) * I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero I_ne_zero)
  apply mul_left_cancel₀ h2I
  push_cast at h1 ⊢
  linear_combination h1

private theorem chebU_deg_coeff :
    ∀ k : ℕ, (chebU k).natDegree ≤ k ∧ (chebU k).coeff k = (2 : ℂ) ^ k
  | 0 => ⟨by simp [chebU], by simp [chebU]⟩
  | 1 => ⟨by
      simp only [chebU]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le,
    by simp [chebU]⟩
  | k + 2 => by
    obtain ⟨hd1, hc1⟩ := chebU_deg_coeff (k + 1)
    obtain ⟨hd0, _⟩ := chebU_deg_coeff k
    constructor
    · simp only [chebU]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hd0.trans (by omega)))
      have h1 : (C (2 : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      exact (natDegree_mul_le).trans (by omega)
    · simp only [chebU, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
      have h0 : (chebU k).coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, sub_zero, hc1, pow_succ]
      ring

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

/-- Alternating signs at `d + 1` points in `[0, π]` force every complex root of a degree-`d` polynomial
evaluated at `cos` to be real in `[-1, 1]`. -/
private theorem all_roots_real_of_alt {d : ℕ} (P : ℂ[X]) (hdeg : P.natDegree ≤ d) (hlead : P.coeff d ≠ 0)
    (f : ℝ → ℝ) (hfc : Continuous f)
    (heval : ∀ φ ∈ Ioo (0 : ℝ) π, P.eval (Real.cos φ : ℂ) = 0 ↔ f φ = 0)
    (pts : Fin (d + 1) → ℝ) (hmono : StrictMono pts)
    (h0 : 0 ≤ pts 0) (hπ : pts ⟨d, Nat.lt_succ_self d⟩ ≤ π)
    (halt : ∀ j : Fin (d + 1), if Even (j : ℕ) then 0 < f (pts j) else f (pts j) < 0)
    {x : ℂ} (hx : P.eval x = 0) : ∃ a : ℝ, x = a ∧ |a| ≤ 1 := by
  have hex : ∀ j : Fin d, ∃ r ∈ Ioo (pts j.castSucc) (pts j.succ), f r = 0 := by
    intro j
    have hlt : pts j.castSucc < pts j.succ := hmono Fin.castSucc_lt_succ
    have h1 := halt j.castSucc
    have h2 := halt j.succ
    simp only [Fin.val_castSucc] at h1
    simp only [Fin.val_succ, Nat.even_add_one] at h2
    by_cases he : Even (j : ℕ)
    · simp only [he, ite_true, not_true_eq_false, ite_false] at h1 h2
      exact intermediate_value_Ioo' hlt.le hfc.continuousOn ⟨h2, h1⟩
    · simp only [he, ite_false, not_false_eq_true, ite_true] at h1 h2
      exact intermediate_value_Ioo hlt.le hfc.continuousOn ⟨h1, h2⟩
  choose r hr_mem hr_zero using hex
  have hr_mono : StrictMono r := fun i j hij => by
    have h1 : r i < pts i.succ := (hr_mem i).2
    have h2 : pts i.succ ≤ pts j.castSucc :=
      hmono.monotone (show i.succ ≤ j.castSucc by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    exact h1.trans_le (h2.trans (hr_mem j).1.le)
  have hr_in : ∀ j : Fin d, r j ∈ Ioo (0 : ℝ) π := fun j => by
    have h1 : pts 0 ≤ pts j.castSucc := hmono.monotone (Fin.zero_le _)
    have h2 : pts j.succ ≤ pts ⟨d, Nat.lt_succ_self d⟩ := hmono.monotone (Fin.le_last _)
    exact ⟨by linarith [(hr_mem j).1], by linarith [(hr_mem j).2]⟩
  have hcos_inj : Injective (fun j : Fin d => Real.cos (r j)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.strictAntiOn_cos (Ioo_subset_Icc_self (hr_in i)) (Ioo_subset_Icc_self (hr_in j)) (hr_mono hlt)
      linarith
    · have := Real.strictAntiOn_cos (Ioo_subset_Icc_self (hr_in j)) (Ioo_subset_Icc_self (hr_in i)) (hr_mono hgt)
      linarith
  by_contra hno
  have hinj : Injective (Fin.cons x (fun j : Fin d => (Real.cos (r j) : ℂ)) : Fin (d + 1) → ℂ) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, Complex.ofReal_injective.comp hcos_inj⟩
    rintro ⟨j, hj⟩
    exact hno ⟨Real.cos (r j), hj.symm, Real.abs_cos_le_one _⟩
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun i => ?_) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]; exact hx
      · rw [Fin.cons_succ]
        exact (heval (r j) (hr_in j)).mpr (hr_zero j)
    · rw [Fintype.card_fin]; omega
  rw [hP0, coeff_zero] at hlead
  exact hlead rfl

/-! ### The algebraic curve and its critical points -/

private def paramB (m : ℕ) (a : ℝ) : ℝ := a ^ 2 / (2 * (m : ℝ))

private def side (m : ℕ) (a : ℝ) (t : ℂ) : ℂ :=
  1 - (paramB m a : ℂ) * t ^ 2 - (paramB m a : ℂ) * t ^ (m - 2) + t ^ m

private def sideDeriv (m : ℕ) (a : ℝ) (t : ℂ) : ℂ :=
  -(2 : ℂ) * (paramB m a : ℂ) * t - ((m - 2 : ℕ) : ℂ) * (paramB m a : ℂ) * t ^ (m - 3)
    + (m : ℂ) * t ^ (m - 1)

private def curve (m : ℕ) (a : ℝ) (t w : ℂ) : ℂ :=
  w ^ m - (a : ℂ) * t * w ^ (m - 2) - side m a t

private def trig (m : ℕ) (a : ℝ) (s : ℂ) : ℂ :=
  s ^ m - (paramB m a : ℂ) * s ^ (m - 4) - (paramB m a : ℂ) * s⁻¹ ^ (m - 4) + s⁻¹ ^ m

private def outer (m : ℕ) (a : ℝ) (w : ℂ) : ℂ :=
  (w + (2 * a / (m : ℝ) : ℂ)) ^ (m - 2) * (w + (2 * a / (m : ℝ) : ℂ) - (a : ℂ)) ^ 2

private def level (m : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z ^ m * side m a z⁻¹ ^ 2

private theorem paramB_bounds {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    0 < paramB m a ∧ paramB m a ≤ 1 / 4 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨div_pos (sq_pos_of_pos ha0) (by positivity), ?_⟩
  rw [paramB, div_le_iff₀ (by positivity)]
  nlinarith

private theorem trig_ne {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) {c : ℝ} (hc : |c| ≤ 1) : trig m a s ≠ c := by
  intro h
  obtain ⟨hb0, hb4⟩ := paramB_bounds hm ha0 ha1
  set b := paramB m a
  set P : ℂ[X] := C 2 * chebT m - C (2 * (b : ℂ)) * chebT (m - 4) - C (c : ℂ) with hP
  have hdeg : P.natDegree ≤ m := by
    rw [hP]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (by simp))
    · exact (natDegree_C_mul_le _ _).trans (chebT_deg_coeff m).1
    · exact (natDegree_C_mul_le _ _).trans ((chebT_deg_coeff (m - 4)).1.trans (by omega))
  have hlead : P.coeff m ≠ 0 := by
    rw [hP, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C, ite_eq_right (by omega), sub_zero]
    have h0 : (chebT (m - 4)).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt ((chebT_deg_coeff (m - 4)).1.trans_lt (by omega))
    rw [h0, mul_zero, sub_zero, (chebT_deg_coeff m).2 (by omega)]
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ two_ne_zero)
  have hev : P.eval ((s + s⁻¹) / 2) = 0 := by
    simp only [hP, eval_sub, eval_mul, eval_C]
    rw [chebT_eval_mean hs m, chebT_eval_mean hs (m - 4)]
    have e : 2 * ((s ^ m + s⁻¹ ^ m) / 2) - 2 * (b : ℂ) * ((s ^ (m - 4) + s⁻¹ ^ (m - 4)) / 2)
        = trig m a s := by unfold trig; ring
    rw [e, h, sub_self]
  set f : ℝ → ℝ := fun φ => 2 * Real.cos ((m : ℝ) * φ) - 2 * b * Real.cos (((m - 4 : ℕ) : ℝ) * φ) - c with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have heval : ∀ φ ∈ Ioo (0 : ℝ) π, P.eval (Real.cos φ : ℂ) = 0 ↔ f φ = 0 := fun φ _ => by
    have e : P.eval (Real.cos φ : ℂ) = (f φ : ℂ) := by
      simp only [hP, eval_sub, eval_mul, eval_C, chebT_eval_cos, hf]
      push_cast; ring
    rw [e, Complex.ofReal_eq_zero]
  set pts : Fin (m + 1) → ℝ := fun j => (j : ℝ) * π / (m : ℝ) with hpts
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmono : StrictMono pts := fun i j hij => by
    simp only [hpts]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hm0
  have h0 : 0 ≤ pts 0 := by simp [hpts]
  have hπ : pts ⟨m, Nat.lt_succ_self m⟩ ≤ π := by
    simp only [hpts]; rw [mul_div_cancel_left₀ _ hm0.ne']
  have halt : ∀ j : Fin (m + 1), if Even (j : ℕ) then 0 < f (pts j) else f (pts j) < 0 := by
    intro j
    have hmφ : (m : ℝ) * pts j = (j : ℕ) * π := by
      simp only [hpts]; rw [mul_div_cancel₀ _ hm0.ne']
    have hcos1 : Real.cos ((m : ℝ) * pts j) = (-1 : ℝ) ^ (j : ℕ) := by
      rw [hmφ, Real.cos_nat_mul_pi]
    have hrem : |2 * b * Real.cos (((m - 4 : ℕ) : ℝ) * pts j) + c| ≤ 3 / 2 := by
      have h1 : |2 * b * Real.cos (((m - 4 : ℕ) : ℝ) * pts j)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * b)]
        have := Real.abs_cos_le_one (((m - 4 : ℕ) : ℝ) * pts j)
        nlinarith
      linarith [abs_add_le (2 * b * Real.cos (((m - 4 : ℕ) : ℝ) * pts j)) c]
    have ⟨hr0, hr1⟩ := abs_le.mp hrem
    split_ifs with he
    · simp only [hf]; rw [hcos1, Even.neg_one_pow he]; linarith
    · simp only [hf]; rw [hcos1, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]; linarith
  obtain ⟨x0, hx0, hx1⟩ := all_roots_real_of_alt P hdeg hlead f hfc heval pts hmono h0 hπ halt hev
  exact h1 (norm_one_of_mean hs hx1 hx0)

private theorem trig_level {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) :
    trig m a s ^ 2 ≠ 0 ∧
      trig m a s ^ 2 ≠ (4 : ℂ) * ((m - 2 : ℕ) : ℂ) ^ (m - 2) / (m : ℂ) ^ m * (a : ℂ) ^ m := by
  constructor
  · intro h
    exact trig_ne hm ha0 ha1 hs h1 (c := 0) (by norm_num) (by simpa using pow_eq_zero_iff two_ne_zero |>.mp h)
  · intro h
    set C : ℝ := 4 * ((m - 2 : ℕ) : ℝ) ^ (m - 2) / (m : ℝ) ^ m * a ^ m with hC
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hC0 : 0 ≤ C := by positivity
    have hCle1 : C ≤ 1 := by
      have hratio : ((m - 2 : ℕ) : ℝ) ^ (m - 2) ≤ (m : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m - 2 ≤ m)) _
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith
      have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - 2) * (m : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hfrac : ((m - 2 : ℕ) : ℝ) ^ (m - 2) / (m : ℝ) ^ m ≤ 1 := by
        rw [div_le_one (by positivity), hpow_m]
        exact hratio.trans (le_mul_of_one_le_right (by positivity) hm2)
      have ha_pow : a ^ m ≤ (1 / 2 : ℝ) ^ 7 := by
        have h1 : a ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ ha0.le ha1 m
        have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        exact h1.trans h2
      have h4a : 4 * a ^ m ≤ 1 := by norm_num at ha_pow; linarith
      calc C = (((m - 2 : ℕ) : ℝ) ^ (m - 2) / (m : ℝ) ^ m) * (4 * a ^ m) := by rw [hC]; ring
        _ ≤ 1 * 1 := mul_le_mul hfrac h4a (by positivity) zero_le_one
        _ = 1 := one_mul 1
    set k : ℝ := Real.sqrt C with hk
    have hk0 : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k ^ 2 = C := Real.sq_sqrt hC0
    have hk1 : k ≤ 1 := by nlinarith
    have e : trig m a s ^ 2 = (k : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hk2, hC, h]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h' | h'
    · exact trig_ne hm ha0 ha1 hs h1 (c := k) (by rw [abs_of_nonneg hk0]; exact hk1) h'
    · exact trig_ne hm ha0 ha1 hs h1 (c := -k) (by rw [abs_neg, abs_of_nonneg hk0]; exact hk1) (by simpa using h')

private theorem trig_deriv_ne {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≠ 1) :
    (m : ℂ) * (s⁻¹ ^ m - s ^ m) - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * (s⁻¹ ^ (m - 4) - s ^ (m - 4)) ≠ 0 := by
  intro h
  obtain ⟨hb0, hb4⟩ := paramB_bounds hm ha0 ha1
  set b := paramB m a
  have hsd : s⁻¹ - s ≠ 0 := by
    intro h0
    have hs2 : s ^ 2 = 1 := by
      have e : s = s⁻¹ := (sub_eq_zero.mp h0).symm
      calc s ^ 2 = s * s := sq s
        _ = s * s⁻¹ := by rw [← e]
        _ = 1 := mul_inv_cancel₀ hs
    have hn : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs2, norm_one]
    exact h1 (by nlinarith [norm_nonneg s])
  set Q : ℂ[X] := C (m : ℂ) * chebU (m - 1) - C (((m - 4 : ℕ) : ℂ) * (b : ℂ)) * chebU (m - 5) with hQ
  have hdeg : Q.natDegree ≤ m - 1 := by
    rw [hQ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (chebU_deg_coeff (m - 1)).1
    · exact (natDegree_C_mul_le _ _).trans ((chebU_deg_coeff (m - 5)).1.trans (by omega))
  have hlead : Q.coeff (m - 1) ≠ 0 := by
    rw [hQ, coeff_sub, coeff_C_mul, coeff_C_mul]
    have h0 : (chebU (m - 5)).coeff (m - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((chebU_deg_coeff (m - 5)).1.trans_lt (by omega))
    rw [h0, mul_zero, sub_zero, (chebU_deg_coeff (m - 1)).2]
    exact mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (pow_ne_zero _ two_ne_zero)
  have hev : Q.eval ((s + s⁻¹) / 2) = 0 := by
    apply mul_left_cancel₀ hsd
    rw [mul_zero]
    simp only [hQ, eval_sub, eval_mul, eval_C]
    have e1 := chebU_eval_mean hs (m - 1)
    have e2 := chebU_eval_mean hs (m - 5)
    rw [show m - 1 + 1 = m by omega] at e1
    rw [show m - 5 + 1 = m - 4 by omega] at e2
    calc (s⁻¹ - s) * ((m : ℂ) * (chebU (m - 1)).eval ((s + s⁻¹) / 2)
            - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * (chebU (m - 5)).eval ((s + s⁻¹) / 2))
        = (m : ℂ) * ((s⁻¹ - s) * (chebU (m - 1)).eval ((s + s⁻¹) / 2))
          - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * ((s⁻¹ - s) * (chebU (m - 5)).eval ((s + s⁻¹) / 2)) := by ring
      _ = (m : ℂ) * (s⁻¹ ^ m - s ^ m) - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * (s⁻¹ ^ (m - 4) - s ^ (m - 4)) := by rw [e1, e2]
      _ = 0 := h
  set f : ℝ → ℝ := fun φ => (m : ℝ) * Real.sin ((m : ℝ) * φ) - ((m - 4 : ℕ) : ℝ) * b * Real.sin (((m - 4 : ℕ) : ℝ) * φ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have heval : ∀ φ ∈ Ioo (0 : ℝ) π, Q.eval (Real.cos φ : ℂ) = 0 ↔ f φ = 0 := fun φ hφ => by
    have hsin : (Real.sin φ : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
    have e : (Real.sin φ : ℂ) * Q.eval (Real.cos φ : ℂ) = (f φ : ℂ) := by
      simp only [hQ, eval_sub, eval_mul, eval_C]
      have e1 := chebU_eval_cos (m - 1) φ
      have e2 := chebU_eval_cos (m - 5) φ
      rw [show m - 1 + 1 = m by omega] at e1
      rw [show m - 5 + 1 = m - 4 by omega] at e2
      calc (Real.sin φ : ℂ) * ((m : ℂ) * (chebU (m - 1)).eval (Real.cos φ : ℂ)
              - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * (chebU (m - 5)).eval (Real.cos φ : ℂ))
          = (m : ℂ) * ((Real.sin φ : ℂ) * (chebU (m - 1)).eval (Real.cos φ : ℂ))
            - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * ((Real.sin φ : ℂ) * (chebU (m - 5)).eval (Real.cos φ : ℂ)) := by ring
        _ = (m : ℂ) * (Real.sin ((m : ℝ) * φ) : ℂ)
            - ((m - 4 : ℕ) : ℂ) * (b : ℂ) * (Real.sin (((m - 4 : ℕ) : ℝ) * φ) : ℂ) := by rw [e1, e2]
        _ = (f φ : ℂ) := by simp only [hf]; push_cast; ring
    rw [← Complex.ofReal_eq_zero, ← e]
    exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.mp h0).resolve_left hsin⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set pts : Fin ((m - 1) + 1) → ℝ := fun j => ((2 * (j : ℝ) + 1) * π) / (2 * (m : ℝ)) with hpts
  have hmono : StrictMono pts := fun i j hij => by
    simp only [hpts]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ Real.pi_pos) (by positivity)
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have h0 : 0 ≤ pts 0 := by simp [hpts]; positivity
  have hπ : pts ⟨m - 1, Nat.lt_succ_self (m - 1)⟩ ≤ π := by
    simp only [hpts]
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    rw [h1]
    nlinarith [Real.pi_pos]
  have halt : ∀ j : Fin ((m - 1) + 1), if Even (j : ℕ) then 0 < f (pts j) else f (pts j) < 0 := by
    intro j
    have hmφ : (m : ℝ) * pts j = (j : ℕ) * π + π / 2 := by
      simp only [hpts]; field_simp [hm0.ne']
    have hsin1 : Real.sin ((m : ℝ) * pts j) = (-1 : ℝ) ^ (j : ℕ) := by
      rw [hmφ, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hrem : |((m - 4 : ℕ) : ℝ) * b * Real.sin (((m - 4 : ℕ) : ℝ) * pts j)| ≤ (m : ℝ) / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h1 : |Real.sin (((m - 4 : ℕ) : ℝ) * pts j)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : ((m - 4 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : m - 4 ≤ m)
      have h3 : (0 : ℝ) ≤ ((m - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb0' : 0 ≤ b := hb0.le
      have hb4' : b ≤ 1 / 4 := hb4
      calc ((m - 4 : ℕ) : ℝ) * b * |Real.sin (((m - 4 : ℕ) : ℝ) * pts j)|
          ≤ ((m - 4 : ℕ) : ℝ) * b * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (m : ℝ) * (1 / 4) := by rw [mul_one]; exact mul_le_mul h2 hb4' hb0' hm0.le
        _ = (m : ℝ) / 4 := by ring
    have ⟨hr0, hr1⟩ := abs_le.mp hrem
    split_ifs with he
    · simp only [hf]; rw [hsin1, Even.neg_one_pow he]; linarith
    · simp only [hf]; rw [hsin1, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]; linarith
  obtain ⟨x0, hx0, hx1⟩ := all_roots_real_of_alt Q hdeg hlead f hfc heval pts hmono h0 hπ halt hev
  exact h1 (norm_one_of_mean hs hx1 hx0)

private theorem side_facts {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {t : ℂ} (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    side m a t ≠ 0 ∧
      side m a t ^ 2 ≠ (4 : ℂ) * ((m - 2 : ℕ) : ℂ) ^ (m - 2) / (m : ℂ) ^ m * (a : ℂ) ^ m * t ^ m ∧
      (m : ℂ) * side m a t - 2 * t * sideDeriv m a t ≠ 0 := by
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq t⁻¹ (n := 2) two_pos
  have hs : s ≠ 0 := by rintro rfl; simp [eq_comm, ht0] at hs2
  have hsn : ‖s‖ ≠ 1 := by
    intro h
    have h2 : ‖t⁻¹‖ = 1 := by rw [← hs2, norm_pow, h, one_pow]
    rw [norm_inv, inv_eq_one] at h2
    linarith
  have htt : t = (s ^ 2)⁻¹ := by rw [hs2, inv_inv]
  have e1 : trig m a s = s ^ m * side m a t := by
    rw [htt]; unfold trig side
    have hm2 : s ^ m * ((s ^ 2)⁻¹) ^ (m - 2) = s⁻¹ ^ (m - 4) := by
      rw [inv_pow, inv_pow, ← pow_mul, show 2 * (m - 2) = m + (m - 4) by omega, pow_add, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hs), one_mul]
    have hm0 : s ^ m * ((s ^ 2)⁻¹) ^ m = s⁻¹ ^ m := by
      rw [inv_pow, inv_pow, ← pow_mul, show 2 * m = m + m by omega, pow_add, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hs), one_mul]
    have h2' : s ^ m * ((s ^ 2)⁻¹) ^ 2 = s ^ (m - 4) := by
      rw [inv_pow, ← pow_mul]
      conv_lhs => arg 1; rw [show m = (m - 4) + 2 * 2 by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
    calc s ^ m - (paramB m a : ℂ) * s ^ (m - 4) - (paramB m a : ℂ) * s⁻¹ ^ (m - 4) + s⁻¹ ^ m
        = s ^ m - (paramB m a : ℂ) * (s ^ m * ((s ^ 2)⁻¹) ^ 2)
          - (paramB m a : ℂ) * (s ^ m * ((s ^ 2)⁻¹) ^ (m - 2)) + s ^ m * ((s ^ 2)⁻¹) ^ m := by rw [h2', hm2, hm0]
      _ = s ^ m * (1 - (paramB m a : ℂ) * ((s ^ 2)⁻¹) ^ 2 - (paramB m a : ℂ) * ((s ^ 2)⁻¹) ^ (m - 2)
          + ((s ^ 2)⁻¹) ^ m) := by ring
  have e2 : trig m a s ^ 2 * t ^ m = side m a t ^ 2 := by
    rw [e1, htt]
    have hcancel : (s ^ m) ^ 2 * ((s ^ 2)⁻¹) ^ m = 1 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_pow]
    calc (s ^ m * side m a (s ^ 2)⁻¹) ^ 2 * ((s ^ 2)⁻¹) ^ m
        = ((s ^ m) ^ 2 * ((s ^ 2)⁻¹) ^ m) * side m a (s ^ 2)⁻¹ ^ 2 := by ring
      _ = side m a (s ^ 2)⁻¹ ^ 2 := by rw [hcancel, one_mul]
  obtain ⟨l1, l2⟩ := trig_level hm ha0 ha1 hs hsn
  refine ⟨fun h => l1 ?_, fun h => l2 ?_, fun h => trig_deriv_ne hm ha0 ha1 hs hsn ?_⟩
  · rw [e1, h, mul_zero, zero_pow two_ne_zero]
  · exact mul_right_cancel₀ (pow_ne_zero m ht0) (e2.trans h)
  · have hm4 : ((m : ℂ) - 2 * 2) = ((m - 4 : ℕ) : ℂ) := by
      have : (m : ℂ) = ((m - 4 : ℕ) : ℂ) + 4 := by exact_mod_cast (by omega : m = m - 4 + 4)
      linear_combination this
    have hm4' : (2 * ((m - 2 : ℕ) : ℂ) - (m : ℂ)) = ((m - 4 : ℕ) : ℂ) := by
      have h1 : (m : ℂ) = ((m - 4 : ℕ) : ℂ) + 4 := by exact_mod_cast (by omega : m = m - 4 + 4)
      have h2 : ((m - 2 : ℕ) : ℂ) = ((m - 4 : ℕ) : ℂ) + 2 := by exact_mod_cast (by omega : m - 2 = m - 4 + 2)
      linear_combination 2 * h2 - h1
    have hpoly : (m : ℂ) * side m a t - 2 * t * sideDeriv m a t
        = (m : ℂ) - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * t ^ 2
          + ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * t ^ (m - 2) - (m : ℂ) * t ^ m := by
      unfold side sideDeriv
      have ht2 : t * t ^ (m - 3) = t ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
      have htm : t * t ^ (m - 1) = t ^ m := by rw [← pow_succ']; congr 1; omega
      calc (m : ℂ) * (1 - (paramB m a : ℂ) * t ^ 2 - (paramB m a : ℂ) * t ^ (m - 2) + t ^ m)
            - 2 * t * (-(2 : ℂ) * (paramB m a : ℂ) * t - ((m - 2 : ℕ) : ℂ) * (paramB m a : ℂ) * t ^ (m - 3)
              + (m : ℂ) * t ^ (m - 1))
          = (m : ℂ) - ((m : ℂ) - 2 * 2) * (paramB m a : ℂ) * t ^ 2
            + (2 * ((m - 2 : ℕ) : ℂ) * (paramB m a : ℂ) * (t * t ^ (m - 3))
              - (m : ℂ) * (paramB m a : ℂ) * t ^ (m - 2))
            + ((m : ℂ) * t ^ m - 2 * (m : ℂ) * (t * t ^ (m - 1))) := by ring
        _ = (m : ℂ) - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * t ^ 2
            + (2 * ((m - 2 : ℕ) : ℂ) - (m : ℂ)) * (paramB m a : ℂ) * t ^ (m - 2)
            - (m : ℂ) * t ^ m := by rw [ht2, htm, hm4]; ring
        _ = _ := by rw [hm4']
    have e3 : (m : ℂ) * (s⁻¹ ^ m - s ^ m) - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * (s⁻¹ ^ (m - 4) - s ^ (m - 4))
        = -s ^ m * ((m : ℂ) * side m a t - 2 * t * sideDeriv m a t) := by
      rw [hpoly, htt]
      have hm2 : s ^ m * ((s ^ 2)⁻¹) ^ (m - 2) = s⁻¹ ^ (m - 4) := by
        rw [inv_pow, ← pow_mul, show 2 * (m - 2) = (m - 4) + m by omega, pow_add, mul_inv,
          mul_comm ((s ^ (m - 4))⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hs), one_mul, inv_pow]
      have hm0 : s ^ m * ((s ^ 2)⁻¹) ^ m = s⁻¹ ^ m := by
        rw [inv_pow, ← pow_mul, show 2 * m = m + m by omega, pow_add, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hs), one_mul, inv_pow]
      have h2' : s ^ m * ((s ^ 2)⁻¹) ^ 2 = s ^ (m - 4) := by
        rw [inv_pow, ← pow_mul]
        conv_lhs => arg 1; rw [show m = (m - 4) + 2 * 2 by omega]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
      calc (m : ℂ) * (s⁻¹ ^ m - s ^ m) - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ) * (s⁻¹ ^ (m - 4) - s ^ (m - 4))
          = (m : ℂ) * (s ^ m * ((s ^ 2)⁻¹) ^ m - s ^ m)
            - ((m - 4 : ℕ) : ℂ) * (paramB m a : ℂ)
              * (s ^ m * ((s ^ 2)⁻¹) ^ (m - 2) - s ^ m * ((s ^ 2)⁻¹) ^ 2) := by rw [hm0, hm2, h2']
        _ = _ := by ring
    rw [e3, h, mul_zero]

private theorem side_ne {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {t : ℂ} (ht : ‖t‖ < 1) : side m a t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [side, zero_pow (by omega : m - 2 ≠ 0), zero_pow (by omega : m ≠ 0)]
  · exact (side_facts hm ha0 ha1 ht h0).1

private theorem root_ne {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {t w : ℂ} (ht : ‖t‖ < 1) (h : curve m a t w = 0) : w ≠ 0 := by
  rintro rfl
  refine side_ne hm ha0 ha1 ht ?_
  unfold curve at h
  rw [zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 2 ≠ 0)] at h
  linear_combination -h

private theorem noncritical {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {t w : ℂ} (ht : ‖t‖ < 1) (h : curve m a t w = 0) :
    (m : ℂ) * w ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * w ^ (m - 3) ≠ 0 := by
  intro hd
  have hw := root_ne hm ha0 ha1 ht h
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hfac : w ^ (m - 3) * ((m : ℂ) * w ^ 2 - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t) = 0 := by
    have hp : w ^ (m - 3) * w ^ 2 = w ^ (m - 1) := by rw [← pow_add]; congr 1; omega
    calc w ^ (m - 3) * ((m : ℂ) * w ^ 2 - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t)
        = (m : ℂ) * (w ^ (m - 3) * w ^ 2) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * w ^ (m - 3) := by ring
      _ = 0 := by rw [hp]; exact hd
  have h3 : w ^ 2 = ((m - 2 : ℕ) : ℂ) / (m : ℂ) * (a : ℂ) * t := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero (m - 3) hw)
    rw [eq_comm]; field_simp [hmc]; linear_combination -h0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h3
    exact hw (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have h4 : side m a t = -(2 : ℂ) / (m : ℂ) * (a : ℂ) * t * w ^ (m - 2) := by
    have hwm : w ^ m = w ^ (m - 2) * w ^ 2 := by rw [← pow_add]; congr 1; omega
    have hsub : ((m - 2 : ℕ) : ℂ) / (m : ℂ) - 1 = -(2 : ℂ) / (m : ℂ) := by
      have hm_eq : (m : ℂ) = ((m - 2 : ℕ) : ℂ) + 2 := by exact_mod_cast (by omega : m = m - 2 + 2)
      field_simp [hmc]
      linear_combination -hm_eq
    unfold curve at h
    have e : side m a t = w ^ (m - 2) * (w ^ 2 - (a : ℂ) * t) := by
      calc side m a t = w ^ m - (a : ℂ) * t * w ^ (m - 2) := by linear_combination -h
        _ = w ^ (m - 2) * w ^ 2 - (a : ℂ) * t * w ^ (m - 2) := by rw [hwm]
        _ = w ^ (m - 2) * (w ^ 2 - (a : ℂ) * t) := by ring
    rw [e, h3]
    calc w ^ (m - 2) * (((m - 2 : ℕ) : ℂ) / (m : ℂ) * (a : ℂ) * t - (a : ℂ) * t)
        = (((m - 2 : ℕ) : ℂ) / (m : ℂ) - 1) * (a : ℂ) * t * w ^ (m - 2) := by ring
      _ = -(2 : ℂ) / (m : ℂ) * (a : ℂ) * t * w ^ (m - 2) := by rw [hsub]
  refine (side_facts hm ha0 ha1 ht ht0).2.1 ?_
  rw [h4]
  have hsq : (-(2 : ℂ) / (m : ℂ) * (a : ℂ) * t * w ^ (m - 2)) ^ 2
      = (4 : ℂ) / (m : ℂ) ^ 2 * (a : ℂ) ^ 2 * t ^ 2 * (w ^ 2) ^ (m - 2) := by
    rw [← pow_mul, mul_comm 2 (m - 2), pow_mul]; ring
  rw [hsq, h3]
  have hm_pow : (m : ℂ) ^ m = (m : ℂ) ^ 2 * (m : ℂ) ^ (m - 2) := by rw [← pow_add]; congr 1; omega
  have ha_pow : (a : ℂ) ^ m = (a : ℂ) ^ 2 * (a : ℂ) ^ (m - 2) := by rw [← pow_add]; congr 1; omega
  have ht_pow : t ^ m = t ^ 2 * t ^ (m - 2) := by rw [← pow_add]; congr 1; omega
  rw [hm_pow, ha_pow, ht_pow]
  simp only [mul_pow, div_pow]
  field_simp [hmc]

private theorem root_bound {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {t w : ℂ} (ht : ‖t‖ < 1) (h : curve m a t w = 0) : ‖w‖ ≤ 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨hb0, hb4⟩ := paramB_bounds hm ha0 ha1
  have e : w ^ m = (a : ℂ) * t * w ^ (m - 2) + side m a t := by unfold curve at h; linear_combination h
  have hs : ‖side m a t‖ ≤ 4 := by
    unfold side
    have cb : ‖(paramB m a : ℂ)‖ = paramB m a := by rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]
    have h1 := norm_add_le (1 - (paramB m a : ℂ) * t ^ 2 - (paramB m a : ℂ) * t ^ (m - 2)) (t ^ m)
    have h2 := norm_sub_le (1 - (paramB m a : ℂ) * t ^ 2) ((paramB m a : ℂ) * t ^ (m - 2))
    have h3 := norm_sub_le (1 : ℂ) ((paramB m a : ℂ) * t ^ 2)
    have p2 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
    have pm2 : ‖t ^ (m - 2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
    have pm : ‖t ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
    rw [norm_one] at h3
    rw [norm_mul, cb] at h2 h3
    nlinarith
  have h1 : ‖w‖ ^ m ≤ a * ‖w‖ ^ (m - 2) + 4 := by
    rw [← norm_pow, e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hs)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have : a * ‖t‖ ≤ a := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h9 : 9 ≤ ‖w‖ ^ 2 := by nlinarith
  have h27 : 27 ≤ ‖w‖ ^ (m - 2) := by
    have h3 : (3 : ℝ) ^ 3 ≤ (3 : ℝ) ^ (m - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (3 : ℝ) ^ (m - 2) ≤ ‖w‖ ^ (m - 2) := pow_le_pow_left₀ (by norm_num) hc.le _
    norm_num at h3; linarith
  have h2 : 9 * ‖w‖ ^ (m - 2) ≤ ‖w‖ ^ m := by
    rw [show ‖w‖ ^ m = ‖w‖ ^ 2 * ‖w‖ ^ (m - 2) by rw [← pow_add]; congr 1; omega]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  nlinarith

/-! ### Covering-space branch and univalence -/

private theorem local_solution {m : ℕ} (hm : 7 ≤ m) {a : ℝ} {t0 w0 : ℂ} (h0 : curve m a t0 w0 = 0)
    (hd : (m : ℂ) * w0 ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t0 * w0 ^ (m - 3) ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ t0 = w0 ∧ (∀ᶠ t in 𝓝 t0, ContDiffAt ℂ 1 ψ t ∧ curve m a t (ψ t) = 0) ∧
      ∀ᶠ q : ℂ × ℂ in 𝓝 (t0, w0), curve m a q.1 q.2 = 0 ↔ ψ q.1 = q.2 := by
  set F : ℂ × ℂ → ℂ := fun q => curve m a q.1 q.2 with hF
  have hcd : ContDiffAt ℂ 1 F (t0, w0) := by rw [hF]; unfold curve side; fun_prop
  have hinv : (fderiv ℂ F (t0, w0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => F (t0, w)) (fderiv ℂ F (t0, w0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w0 :=
      ((hcd.differentiableAt one_ne_zero).hasFDerivAt).comp w0 (hasFDerivAt_prodMk_right t0 w0)
    have h2 : HasDerivAt (fun w => F (t0, w))
        ((m : ℂ) * w0 ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t0 * w0 ^ (m - 3)) w0 := by
      have d := ((hasDerivAt_pow m w0).sub ((hasDerivAt_pow (m - 2) w0).const_mul ((a : ℂ) * t0))).sub_const
        (side m a t0)
      refine d.congr_deriv ?_
      rw [show m - 2 - 1 = m - 3 by omega]
      ring
    rw [h1.unique h2.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), by ext; simp⟩
  refine ⟨hcd.implicitFunction one_ne_zero hinv, hcd.implicitFunction_apply_self one_ne_zero hinv, ?_, ?_⟩
  · refine ((hcd.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)).and ?_
    refine (hcd.eventually_apply_implicitFunction one_ne_zero hinv).mono fun t ht => ht.trans h0
  · refine (hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv).mono fun q hq => by
      simp only [hF] at hq; rwa [h0] at hq

private theorem exists_analytic_branch {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v disc ∧ (∀ t ∈ disc, curve m a t (v t) = 0) ∧ v 0 = 1 := by
  classical
  set surf : Set (disc × closedBall (0 : ℂ) 3) := {e | curve m a (e.1 : ℂ) (e.2 : ℂ) = 0} with hsurf
  set proj : surf → disc := fun e => e.1.1 with hproj
  have hpc : Continuous proj := continuous_fst.comp continuous_subtype_val
  have hsfst : Continuous fun e : surf => (e.1.1 : ℂ) := continuous_subtype_val.comp hpc
  have hssnd : Continuous fun e : surf => (e.1.2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hdisc {t : ℂ} (ht : t ∈ disc) : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  have hlocal : ∀ e : surf, ∃ φ : OpenPartialHomeomorph surf disc, e ∈ φ.source ∧ proj = φ := by
    intro e
    set t0 : ℂ := (e.1.1 : ℂ)
    set w0 : ℂ := (e.1.2 : ℂ)
    have he : curve m a t0 w0 = 0 := e.2
    have ht0m : t0 ∈ disc := e.1.1.2
    obtain ⟨ψ, _, hψ, hiff⟩ := local_solution hm he (noncritical hm ha0 ha1 (hdisc ht0m) he)
    obtain ⟨A0, hA0, B0, hB0, hAB⟩ := mem_nhds_prod_iff.mp hiff
    have hw0B : w0 ∈ interior B0 := mem_interior_iff_mem_nhds.mpr hB0
    have hcont : ContinuousAt ψ t0 := hψ.self_of_nhds.1.continuousAt
    have hψ0 : ψ t0 = w0 := (hAB (show (t0, w0) ∈ A0 ×ˢ B0 from ⟨mem_of_mem_nhds hA0, mem_of_mem_nhds hB0⟩)).mp he
    have hev : ∀ᶠ t in 𝓝 t0, t ∈ A0 ∧ (ContDiffAt ℂ 1 ψ t ∧ curve m a t (ψ t) = 0) ∧ ψ t ∈ interior B0 ∧ t ∈ disc := by
      have h1 : ∀ᶠ t in 𝓝 t0, ψ t ∈ interior B0 := hcont.preimage_mem_nhds (by rw [hψ0]; exact isOpen_interior.mem_nhds hw0B)
      have h2 : ∀ᶠ t in 𝓝 t0, t ∈ disc := isOpen_ball.mem_nhds ht0m
      filter_upwards [hA0, hψ, h1, h2] with t c1 c2 c3 c4 using ⟨c1, c2, c3, c4⟩
    obtain ⟨A, hAsub, hAopen, ht0A⟩ := _root_.mem_nhds_iff.mp hev
    have hmem (t : ℂ) (ht : t ∈ A) : ψ t ∈ closedBall (0 : ℂ) 3 :=
      mem_closedBall_zero_iff.mpr (root_bound hm ha0 ha1 (hdisc (hAsub ht).2.2.2) (hAsub ht).2.1.2)
    let back : disc → surf := fun t =>
      if ht : (t : ℂ) ∈ A then ⟨(t, ⟨ψ t, hmem t ht⟩), (hAsub ht).2.1.2⟩ else e
    have hback (t : disc) (ht : (t : ℂ) ∈ A) : (back t).1.1 = t ∧ ((back t).1.2 : ℂ) = ψ t := by
      have h : back t = ⟨(t, ⟨ψ t, hmem t ht⟩), (hAsub ht).2.1.2⟩ := dite_eq_left ht
      rw [h]; exact ⟨rfl, rfl⟩
    have ext2 (x y : surf) (h1 : x.1.1 = y.1.1) (h2 : (x.1.2 : ℂ) = (y.1.2 : ℂ)) : x = y :=
      Subtype.ext (Prod.ext h1 (Subtype.ext h2))
    refine ⟨{
      toFun := proj
      invFun := back
      source := {x : surf | (x.1.1 : ℂ) ∈ A ∧ (x.1.2 : ℂ) ∈ interior B0}
      target := {t : disc | (t : ℂ) ∈ A}
      map_source' := fun x hx => hx.1
      map_target' := fun t ht => by
        obtain ⟨h1, h2⟩ := hback t ht
        exact ⟨by show ((back t).1.1 : ℂ) ∈ A; rw [h1]; exact ht,
          by show ((back t).1.2 : ℂ) ∈ interior B0; rw [h2]; exact (hAsub ht).2.2.1⟩
      left_inv' := fun x hx => by
        have h1 : ψ (x.1.1 : ℂ) = (x.1.2 : ℂ) :=
          (hAB (show ((x.1.1 : ℂ), (x.1.2 : ℂ)) ∈ A0 ×ˢ B0 from ⟨(hAsub hx.1).1, interior_subset hx.2⟩)).mp x.2
        obtain ⟨b1, b2⟩ := hback (proj x) hx.1
        exact ext2 _ _ b1 (b2.trans h1)
      right_inv' := fun t ht => (hback t ht).1
      open_source := (hAopen.preimage hsfst).inter (isOpen_interior.preimage hssnd)
      open_target := hAopen.preimage continuous_subtype_val
      continuousOn_toFun := hpc.continuousOn
      continuousOn_invFun := by
        have hψc : ContinuousOn (fun t : disc => ψ (t : ℂ)) {t : disc | (t : ℂ) ∈ A} := fun t ht =>
          ((hAsub ht).2.1.1.continuousAt.comp (f := fun u : disc => (u : ℂ))
            continuous_subtype_val.continuousAt).continuousWithinAt
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        refine ContinuousOn.prodMk (continuousOn_id.congr fun t ht => (hback t ht).1) ?_
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        exact hψc.congr fun t ht => (hback t ht).2 },
      ⟨ht0A, hw0B⟩, rfl⟩
  have hcov : IsCoveringMap proj := by
    have : CompactSpace (closedBall (0 : ℂ) 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hS : IsClosed surf := isClosed_eq (by unfold curve side; fun_prop) continuous_const
    have hclosed : IsClosedMap proj := isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val
    have hfin (t : disc) : (proj ⁻¹' {t}).Finite := by
      set Q : ℂ[X] := X ^ m - C ((a : ℂ) * (t : ℂ)) * X ^ (m - 2) - C (side m a (t : ℂ)) with hQ
      have hQm : Q.coeff m = 1 := by
        rw [hQ, coeff_sub, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [ite_eq_right (by omega : m ≠ m - 2), ite_eq_right (by omega : m ≠ 0)]
      have hQ0 : Q ≠ 0 := fun h => by rw [h, coeff_zero] at hQm; exact zero_ne_one hQm
      refine Set.Finite.of_finite_image (f := fun e : surf => (e.1.2 : ℂ)) ?_ ?_
      · refine (Polynomial.finite_setOfPred_isRoot hQ0).subset ?_
        rintro w ⟨e, he, rfl⟩
        have h1 : curve m a (e.1.1 : ℂ) (e.1.2 : ℂ) = 0 := e.2
        rw [show e.1.1 = t from he] at h1
        show Q.IsRoot (e.1.2 : ℂ)
        rw [IsRoot.def, hQ]; simpa [curve] using h1
      · intro x hx y hy hxy
        exact Subtype.ext (Prod.ext ((show x.1.1 = t from hx).trans (show y.1.1 = t from hy).symm) (Subtype.ext hxy))
    exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun t _ => hfin t) (fun e _ => hlocal e))
  have h0m : (0 : ℂ) ∈ disc := mem_ball_self one_pos
  have : ContractibleSpace disc := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0m⟩
  have : LocallyPathConnectedSpace disc := (isOpen_ball (x := (0 : ℂ)) (ε := 1)).locallyPathConnectedSpace
  have hstart : curve m a 0 1 = 0 := by
    simp [curve, side, zero_pow (by omega : m - 2 ≠ 0), zero_pow (by omega : m ≠ 0)]
  set e0 : surf := ⟨(⟨0, h0m⟩, ⟨1, by simp⟩), hstart⟩
  obtain ⟨V, ⟨hV0, hVp⟩, _⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id disc) ⟨0, h0m⟩ e0 rfl
  set v : ℂ → ℂ := fun t => if ht : t ∈ disc then ((V ⟨t, ht⟩).1.2 : ℂ) else 1 with hvdef
  have hval (t : ℂ) (ht : t ∈ disc) : v t = ((V ⟨t, ht⟩).1.2 : ℂ) := dite_eq_left ht
  have hvc : ContinuousOn v disc := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e1 : disc.domRestrict v = fun t : disc => ((V t).1.2 : ℂ) := funext fun t => hval t.1 t.2
    rw [e1]; exact hssnd.comp V.continuous
  have hveq : ∀ t ∈ disc, curve m a t (v t) = 0 := fun t ht => by
    have h1 : (V ⟨t, ht⟩).1.1 = ⟨t, ht⟩ := congrFun hVp ⟨t, ht⟩
    have h2 : curve m a ((V ⟨t, ht⟩).1.1 : ℂ) ((V ⟨t, ht⟩).1.2 : ℂ) = 0 := (V ⟨t, ht⟩).2
    rw [h1] at h2; rwa [hval t ht]
  have hv0 : v 0 = 1 := by rw [hval 0 h0m, hV0]
  refine ⟨v, DifferentiableOn.analyticOnNhd (fun t ht => ?_) isOpen_ball, hveq, hv0⟩
  obtain ⟨ψ, _, hψ, hiff⟩ := local_solution hm (hveq t ht) (noncritical hm ha0 ha1 (hdisc ht) (hveq t ht))
  have hnh : disc ∈ 𝓝 t := isOpen_ball.mem_nhds ht
  have hpair : Tendsto (fun s => (s, v s)) (𝓝 t) (𝓝 (t, v t)) := continuousAt_id.prodMk (hvc.continuousAt hnh)
  have heq : v =ᶠ[𝓝 t] ψ := by
    filter_upwards [hpair.eventually hiff, hnh] with s h1 h2
    exact (h1.mp (hveq s h2)).symm
  exact ((hψ.self_of_nhds.1.differentiableAt one_ne_zero).congr_of_eventuallyEq heq).differentiableWithinAt

private theorem outer_diff (m : ℕ) (a : ℝ) : Differentiable ℂ (outer m a) := by unfold outer; fun_prop

private theorem not_real_nhds {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (c : ℂ)
    (h : ∀ᶠ w in 𝓝 c, (outer m a w).im = 0) : False := by
  have han : AnalyticOnNhd ℂ (outer m a) univ := (outer_diff m a).differentiableOn.analyticOnNhd isOpen_univ
  rcases (han c (mem_univ _)).eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have h1 : EqOn (outer m a) (fun _ => outer m a c) univ :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ c) hconst
    have h2 : outer m a (-(2 * a / (m : ℝ) : ℂ)) = outer m a 0 := (h1 (mem_univ _)).trans (h1 (mem_univ _)).symm
    have hl : outer m a (-(2 * a / (m : ℝ) : ℂ)) = 0 := by
      simp [outer, zero_pow (by omega : m - 2 ≠ 0)]
    have hr : outer m a 0 ≠ 0 := by
      unfold outer
      simp only [zero_add]
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      have h1' : (2 * (a : ℂ) / (m : ℂ)) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ha') hm0
      have h2' : (2 * (a : ℂ) / (m : ℂ) - (a : ℂ)) ≠ 0 := by
        intro e
        have e2 : (2 : ℂ) * (a : ℂ) = (m : ℂ) * (a : ℂ) := by
          have := sub_eq_zero.mp e
          rwa [div_eq_iff hm0, mul_comm (a : ℂ)] at this
        have e3 : (2 : ℂ) = (m : ℂ) := mul_right_cancel₀ ha' e2
        have e4 : (2 : ℕ) = m := by exact_mod_cast e3
        omega
      exact mul_ne_zero (pow_ne_zero _ h1') (pow_ne_zero _ h2')
    exact hr (h2.symm.trans hl)
  · have h1 : {y : ℂ | y.im = 0} ∈ 𝓝 (outer m a c) := hopen (mem_map.mpr h)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h1
    have h2 : outer m a c + (ε / 2 : ℝ) * I ∈ ball (outer m a c) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h3 : (outer m a c + (ε / 2 : ℝ) * I).im = 0 := hb h2
    have h4 : (outer m a c).im = 0 := hb (mem_ball_self hε)
    simp [h4] at h3; linarith

private theorem no_region {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) {N : Set ℂ}
    (hb : Bornology.IsBounded N) (ho : IsOpen N) {c : ℂ} (hc : c ∈ N)
    (hf : ∀ w ∈ frontier N, (outer m a w).im = 0) : False := by
  have bound (k : ℂ) (hk : ∀ w ∈ frontier N, (k * outer m a w).re = 0) (w : ℂ) (hw : w ∈ N) :
      (k * outer m a w).re ≤ 0 := by
    have hd : DiffContOnCl ℂ (fun y => exp (k * outer m a y)) N :=
      (((outer_diff m a).const_mul k).cexp).diffContOnCl
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd (C := 1)
      (fun y hy => by rw [Complex.norm_exp, hk y hy, Real.exp_zero]) (subset_closure hw)
    rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
  refine not_real_nhds hm ha0 c (Filter.mem_of_superset (ho.mem_nhds hc) fun w hw => ?_)
  have h1 := bound I (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  have h2 := bound (-I) (fun y hy => by simp [Complex.mul_re, hf y hy]) w hw
  simp [Complex.mul_re] at h1 h2
  show (outer m a w).im = 0
  linarith

private theorem level_circle {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {z : ℂ} (hz : ‖z‖ = 1) : (level m a z).im = 0 ∧ 0 ≤ (level m a z).re ∧ (level m a z).re ≤ 16 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨hb0, hb4⟩ := paramB_bounds hm ha0 ha1
  have hinv : z⁻¹ = conj z := Complex.inv_eq_conj hz
  have hrec : z ^ m * side m a z⁻¹ = side m a z := by
    unfold side
    have e1 : z ^ m * (z⁻¹) ^ 2 = z ^ (m - 2) := by
      rw [inv_pow]
      conv_lhs => arg 1; rw [show m = (m - 2) + 2 by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz0), mul_one]
    have e2 : z ^ m * (z⁻¹) ^ (m - 2) = z ^ 2 := by
      rw [inv_pow]
      conv_lhs => arg 1; rw [show m = 2 + (m - 2) by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0), mul_one]
    have e3 : z ^ m * (z⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    calc z ^ m * (1 - (paramB m a : ℂ) * (z⁻¹) ^ 2 - (paramB m a : ℂ) * (z⁻¹) ^ (m - 2) + (z⁻¹) ^ m)
        = z ^ m - (paramB m a : ℂ) * (z ^ m * (z⁻¹) ^ 2) - (paramB m a : ℂ) * (z ^ m * (z⁻¹) ^ (m - 2))
          + z ^ m * (z⁻¹) ^ m := by ring
      _ = 1 - (paramB m a : ℂ) * z ^ 2 - (paramB m a : ℂ) * z ^ (m - 2) + z ^ m := by rw [e1, e2, e3]; ring
  have hconj : side m a z⁻¹ = conj (side m a z) := by
    rw [hinv]; unfold side
    simp only [map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal]
  have e : level m a z = (normSq (side m a z) : ℂ) := by
    unfold level; rw [pow_two, ← mul_assoc, hrec, hconj, Complex.mul_conj]
  have hn : ‖side m a z‖ ≤ 4 := by
    unfold side
    have cb : ‖(paramB m a : ℂ)‖ = paramB m a := by rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]
    have h1 := norm_add_le (1 - (paramB m a : ℂ) * z ^ 2 - (paramB m a : ℂ) * z ^ (m - 2)) (z ^ m)
    have h2 := norm_sub_le (1 - (paramB m a : ℂ) * z ^ 2) ((paramB m a : ℂ) * z ^ (m - 2))
    have h3 := norm_sub_le (1 : ℂ) ((paramB m a : ℂ) * z ^ 2)
    simp only [norm_mul, norm_pow, norm_one, hz, one_pow, mul_one, cb] at h1 h2 h3
    linarith
  rw [e]
  refine ⟨ofReal_im _, normSq_nonneg _, ?_⟩
  rw [ofReal_re, normSq_eq_norm_sq]
  have := pow_le_pow_left₀ (norm_nonneg _) hn 2
  linarith

private theorem level_large {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {z : ℂ} (hz : 4 ≤ ‖z‖) : ‖z‖ ≤ 4 * ‖level m a z‖ := by
  obtain ⟨hb0, hb4⟩ := paramB_bounds hm ha0 ha1
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have ht : ‖z⁻¹‖ ≤ 1 / 4 := by rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hz
  have hs : 1 / 2 ≤ ‖side m a z⁻¹‖ := by
    have e : side m a z⁻¹ = 1 - ((paramB m a : ℂ) * z⁻¹ ^ 2 + (paramB m a : ℂ) * z⁻¹ ^ (m - 2) - z⁻¹ ^ m) := by
      unfold side; ring
    have cb : ‖(paramB m a : ℂ)‖ = paramB m a := by rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]
    have a2 : ‖z⁻¹‖ ^ 2 ≤ 1 / 16 := by
      calc ‖z⁻¹‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht 2
        _ = 1 / 16 := by norm_num
    have am2 : ‖z⁻¹‖ ^ (m - 2) ≤ 1 / 16 := by
      have h1 : ‖z⁻¹‖ ^ (m - 2) ≤ (1 / 4 : ℝ) ^ (m - 2) := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht _
      have h2 : (1 / 4 : ℝ) ^ (m - 2) ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h2; exact h1.trans h2
    have am : ‖z⁻¹‖ ^ m ≤ 1 / 16 := by
      have h1 : ‖z⁻¹‖ ^ m ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg z⁻¹) ht _
      have h2 : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h2; exact h1.trans h2
    have hrem : ‖(paramB m a : ℂ) * z⁻¹ ^ 2 + (paramB m a : ℂ) * z⁻¹ ^ (m - 2) - z⁻¹ ^ m‖ ≤ 1 / 2 := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_mul, norm_pow, cb]
      nlinarith
    have h2 := norm_sub_norm_le (1 : ℂ) ((paramB m a : ℂ) * z⁻¹ ^ 2 + (paramB m a : ℂ) * z⁻¹ ^ (m - 2) - z⁻¹ ^ m)
    rw [← e, norm_one] at h2
    linarith
  have hm1 : ‖z‖ ≤ ‖z‖ ^ m := le_self_pow₀ hz1 (by omega)
  have hs2 : 1 / 4 ≤ ‖side m a z⁻¹‖ ^ 2 := by nlinarith
  have h : ‖z‖ ^ m * (1 / 4) ≤ ‖level m a z‖ := by
    unfold level; rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  linarith

private theorem outer_large {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (w : ℂ) :
    ‖w‖ ≤ 4 + ‖outer m a w‖ := by
  rcases le_or_gt ‖w‖ 4 with h | h
  · linarith [norm_nonneg (outer m a w)]
  have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : ‖(2 * a / (m : ℝ) : ℂ)‖ ≤ 1 := by
    have : (2 * a / (m : ℝ) : ℂ) = ((2 * a / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hc2 : ‖((2 * a / (m : ℝ) : ℂ) - (a : ℂ))‖ ≤ 1 := by
    have : (2 * a / (m : ℝ) : ℂ) - (a : ℂ) = ((2 * a / (m : ℝ) - a : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hpos : 0 ≤ 2 * a / (m : ℝ) := by positivity
    have hle : 2 * a / (m : ℝ) ≤ a := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    constructor <;> linarith
  have h1 : ‖w‖ - 1 ≤ ‖w + (2 * a / (m : ℝ) : ℂ)‖ := by
    have := norm_sub_norm_le w (-(2 * a / (m : ℝ) : ℂ))
    rw [sub_neg_eq_add, norm_neg] at this; linarith
  have h2 : ‖w‖ - 1 ≤ ‖w + (2 * a / (m : ℝ) : ℂ) - (a : ℂ)‖ := by
    have := norm_sub_norm_le w (-((2 * a / (m : ℝ) : ℂ) - (a : ℂ)))
    rw [sub_neg_eq_add, norm_neg,
      show w + ((2 * a / (m : ℝ) : ℂ) - (a : ℂ)) = w + (2 * a / (m : ℝ) : ℂ) - (a : ℂ) by ring] at this
    linarith
  have a1 : 1 ≤ ‖w + (2 * a / (m : ℝ) : ℂ)‖ := by linarith
  have a2 : 1 ≤ ‖w + (2 * a / (m : ℝ) : ℂ) - (a : ℂ)‖ := by linarith
  have h3 : ‖w + (2 * a / (m : ℝ) : ℂ)‖ ≤ ‖outer m a w‖ := by
    unfold outer; rw [norm_mul, norm_pow, norm_pow]
    exact (le_self_pow₀ a1 (by omega : m - 2 ≠ 0)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a2))
  linarith

private theorem exists_map {m : ℕ} (hm : 7 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    ∃ g v : ℂ → ℂ, Sigma g ∧ AnalyticOnNhd ℂ v disc ∧ v 0 = 1 ∧
      (∀ t ∈ disc, curve m a t (v t) = 0) ∧
      profile g = fun t => v t ^ 2 - (2 * a / (m : ℝ) : ℂ) * t := by
  obtain ⟨v, hva, hv, hv0⟩ := exists_analytic_branch hm ha0 ha1
  have hdisc {t : ℂ} (ht : t ∈ disc) : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  have h0m : (0 : ℂ) ∈ disc := mem_ball_self one_pos
  set c0 : ℂ := (2 * a / (m : ℝ) : ℂ) with hc0
  set g : ℂ → ℂ := fun z => z * v z⁻¹ ^ 2 - c0 with hg
  have hinvm {z : ℂ} (hz : z ∈ exterior) : z⁻¹ ∈ disc :=
    mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have hne {z : ℂ} (hz : z ∈ exterior) : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hgan : AnalyticOnNhd ℂ g exterior := fun z hz =>
    (analyticAt_id.mul (((hva _ (hinvm hz)).comp (analyticAt_id.inv (hne hz))).pow 2)).sub analyticAt_const
  have houter {z : ℂ} (hz : z ∈ exterior) : outer m a (g z) = level m a z := by
    have h := hv _ (hinvm hz)
    have hz0 := hne hz
    set w := v z⁻¹
    have e : side m a z⁻¹ = w ^ m - (a : ℂ) * z⁻¹ * w ^ (m - 2) := by unfold curve at h; linear_combination -h
    have eg : g z + c0 = z * w ^ 2 := by simp only [hg]; ring
    unfold outer level
    rw [show g z + (2 * a / (m : ℝ) : ℂ) = z * w ^ 2 from eg, e]
    have hm2 : (z * w ^ 2) ^ (m - 2) * (z * w ^ 2 - (a : ℂ)) ^ 2
        = z ^ m * (w ^ (m - 2) * (w ^ 2 - (a : ℂ) * z⁻¹)) ^ 2 := by
      have hzpow : z ^ (m - 2) * z ^ 2 = z ^ m := by rw [← pow_add]; congr 1; omega
      have hfactor : z * w ^ 2 - (a : ℂ) = z * (w ^ 2 - (a : ℂ) * z⁻¹) := by field_simp [hz0]
      rw [hfactor, mul_pow, mul_pow, ← pow_mul, mul_comm 2 (m - 2), pow_mul]
      calc z ^ (m - 2) * (w ^ (m - 2)) ^ 2 * (z ^ 2 * (w ^ 2 - (a : ℂ) * z⁻¹) ^ 2)
          = (z ^ (m - 2) * z ^ 2) * ((w ^ (m - 2)) ^ 2 * (w ^ 2 - (a : ℂ) * z⁻¹) ^ 2) := by ring
        _ = z ^ m * (w ^ (m - 2) * (w ^ 2 - (a : ℂ) * z⁻¹)) ^ 2 := by rw [hzpow, ← mul_pow]
    rw [hm2]
    congr 2
    have hwm : w ^ (m - 2) * w ^ 2 = w ^ m := by rw [← pow_add]; congr 1; omega
    calc w ^ (m - 2) * (w ^ 2 - (a : ℂ) * z⁻¹) = w ^ (m - 2) * w ^ 2 - (a : ℂ) * z⁻¹ * w ^ (m - 2) := by ring
      _ = w ^ m - (a : ℂ) * z⁻¹ * w ^ (m - 2) := by rw [hwm]
  have hgd {z : ℂ} (hz : z ∈ exterior) : ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt g d z := by
    have hz0 := hne hz
    have htm := hinvm hz
    set t := z⁻¹ with ht
    have ht0 : t ≠ 0 := inv_ne_zero hz0
    have hs : HasStrictDerivAt g (deriv g z) z := (hgan z hz).hasStrictDerivAt
    refine ⟨deriv g z, ?_, hs⟩
    have hvd : HasDerivAt v (deriv v t) t := (hva t htm).differentiableAt.hasDerivAt
    set d := deriv v t
    have e1 : HasDerivAt g (v t ^ 2 - 2 * t * v t * d) z := by
      have h1 : HasDerivAt (fun y => v y⁻¹) (d * (-(z ^ 2)⁻¹)) z := hvd.comp z (hasDerivAt_inv hz0)
      have h2 : HasDerivAt g (1 * v t ^ 2 + z * (2 * v t * (d * (-(z ^ 2)⁻¹)))) z := by
        have := ((hasDerivAt_id z).mul (h1.pow 2)).sub_const c0
        refine this.congr_deriv ?_; simp; ring
      refine h2.congr_deriv ?_; rw [ht]; field_simp [hz0]; ring
    intro h0
    have h1 : v t ^ 2 - 2 * t * v t * d = 0 := by rw [← e1.deriv, h0]
    have e2 : HasDerivAt (fun s => curve m a s (v s))
        (((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * d
          - (a : ℂ) * v t ^ (m - 2) - sideDeriv m a t) t := by
      have hda := hvd.pow m
      have hdb := ((hasDerivAt_id t).const_mul (a : ℂ)).mul (hvd.pow (m - 2))
      have hdc : HasDerivAt (side m a) (sideDeriv m a t) t := by
        unfold side sideDeriv
        have d1 := ((hasDerivAt_pow 2 t).const_mul (paramB m a : ℂ)).const_sub (1 : ℂ)
        have d2 := (hasDerivAt_pow (m - 2) t).const_mul (paramB m a : ℂ)
        have d3 := hasDerivAt_pow m t
        refine ((d1.sub d2).add d3).congr_deriv ?_
        rw [show m - 2 - 1 = m - 3 by omega]
        simp only [Nat.cast_ofNat]; ring
      refine ((hda.sub hdb).sub hdc).congr_deriv ?_
      rw [show m - 2 - 1 = m - 3 by omega]
      simp only [id_eq, Pi.pow_apply]; ring
    have e3 : HasDerivAt (fun s => curve m a s (v s)) 0 t :=
      (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds htm) fun s hs => hv s hs)
    have e4 := e2.unique e3
    have hc := hv t htm
    unfold curve at hc
    refine (side_facts hm ha0 ha1 (hdisc htm) ht0).2.2 ?_
    have hvm1 : v t * v t ^ (m - 1) = v t ^ m := by rw [← pow_succ']; congr 1; omega
    have hvm3 : v t * v t ^ (m - 3) = v t ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
    have hvt4 : v t ^ 2 * v t ^ (m - 3) = v t * v t ^ (m - 2) := by rw [pow_two, mul_assoc, hvm3]
    have hmul : ((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * (2 * t * v t * d)
        = ((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * v t ^ 2 := by
      linear_combination -(((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * h1)
    have hcomb := congrArg (fun x => 2 * t * v t * x) e4
    simp only [mul_zero] at hcomb
    have hlhs : 2 * t * v t * (((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * d
          - (a : ℂ) * v t ^ (m - 2) - sideDeriv m a t)
        = v t * ((m : ℂ) * v t ^ m - (m : ℂ) * (a : ℂ) * t * v t ^ (m - 2) - 2 * t * sideDeriv m a t) := by
      have hm2c : ((m - 2 : ℕ) : ℂ) + 2 = (m : ℂ) := by
        have : (m - 2) + 2 = m := by omega
        exact_mod_cast this
      calc 2 * t * v t * (((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * d
              - (a : ℂ) * v t ^ (m - 2) - sideDeriv m a t)
          = ((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * (2 * t * v t * d)
            - 2 * (a : ℂ) * t * (v t * v t ^ (m - 2)) - 2 * t * v t * sideDeriv m a t := by ring
        _ = ((m : ℂ) * v t ^ (m - 1) - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * v t ^ (m - 3)) * v t ^ 2
            - 2 * (a : ℂ) * t * (v t * v t ^ (m - 2)) - 2 * t * v t * sideDeriv m a t := by rw [hmul]
        _ = (m : ℂ) * v t * (v t * v t ^ (m - 1))
            - ((m - 2 : ℕ) : ℂ) * (a : ℂ) * t * (v t ^ 2 * v t ^ (m - 3))
            - 2 * (a : ℂ) * t * (v t * v t ^ (m - 2)) - 2 * t * v t * sideDeriv m a t := by ring
        _ = v t * ((m : ℂ) * v t ^ m - (((m - 2 : ℕ) : ℂ) + 2) * (a : ℂ) * t * v t ^ (m - 2)
            - 2 * t * sideDeriv m a t) := by rw [hvm1, hvt4]; ring
        _ = _ := by rw [hm2c]
    rw [hlhs] at hcomb
    have hvt0 : v t ≠ 0 := root_ne hm ha0 ha1 (hdisc htm) (hv t htm)
    have hzero := (mul_eq_zero.mp hcomb).resolve_left hvt0
    linear_combination hzero - (m : ℂ) * hc
  -- Persistence & maximum principle (univalence)
  have persist (x y w : ℂ) (hx : x ∈ exterior) (hy : y ∈ exterior) (hxy : x ≠ y)
      (hgx : g x = w) (hgy : g y = w) :
      ∀ᶠ u in 𝓝 w, ∃ x' ∈ exterior, ∃ y' ∈ exterior, x' ≠ y' ∧ g x' = u ∧ g y' = u := by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    have key (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) (W : Set ℂ) (hW : IsOpen W) (hcW : c ∈ W) :
        g '' (W ∩ exterior) ∈ 𝓝 w := by
      obtain ⟨d, hd0, hd⟩ := hgd hc
      rw [← hgc', ← hd.map_nhds_eq hd0]
      exact image_mem_map ((hW.inter isOpen_exterior).mem_nhds ⟨hcW, hc⟩)
    filter_upwards [key x hx hgx U hU hxU, key y hy hgy V hV hyV] with u h1 h2
    obtain ⟨x', hx', e1⟩ := h1
    obtain ⟨y', hy', e2⟩ := h2
    exact ⟨x', hx'.2, y', hy'.2, fun e => hUV.le_bot ⟨hx'.1, e ▸ hy'.1⟩, e1, e2⟩
  set K : Set ℂ := {w | (outer m a w).im = 0 ∧ 0 ≤ (outer m a w).re ∧ (outer m a w).re ≤ 16} with hK
  have hoc : Continuous (outer m a) := (outer_diff m a).continuous
  have hKc : IsClosed K :=
    (isClosed_eq (Complex.continuous_im.comp hoc) continuous_const).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp hoc)).inter
        (isClosed_le (Complex.continuous_re.comp hoc) continuous_const))
  set T : Set ℂ := {w | w ∉ K ∧ ∃ x ∈ exterior, ∃ y ∈ exterior, x ≠ y ∧ g x = w ∧ g y = w} with hT
  have hTopen : IsOpen T :=
    isOpen_iff_mem_nhds.mpr fun w ⟨hwK, x, hx, y, hy, hxy, hgx, hgy⟩ =>
      Filter.Eventually.and (hKc.isOpen_compl.mem_nhds hwK) (persist x y w hx hy hxy hgx hgy)
  have hTclosed (w : ℂ) (hw : w ∈ closure T) (hwK : w ∉ K) : w ∈ T := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
    choose huK x hx y hy hxy hgx hgy using hu
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ (hoc.continuousAt.tendsto.comp hlim)).exists_norm_le
    have hbd (c : ℕ → ℂ) (hc : ∀ k, c k ∈ exterior) (hgc' : ∀ k, g (c k) = u k) (k : ℕ) :
        c k ∈ closedBall (0 : ℂ) (4 + 4 * M) := by
      have hMn : ‖outer m a (u k)‖ ≤ M := hM _ ⟨k, rfl⟩
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hMn
      rw [mem_closedBall_zero_iff]
      rcases le_or_gt ‖c k‖ 4 with h | h
      · linarith
      have h1 := level_large hm ha0 ha1 h.le
      rw [← houter (hc k), hgc' k] at h1
      linarith
    obtain ⟨q, _, φ, hφ, hq⟩ := ((isCompact_closedBall (0 : ℂ) (4 + 4 * M)).prod
      (isCompact_closedBall (0 : ℂ) (4 + 4 * M))).tendsto_subseq
      (x := fun k => (x k, y k)) (fun k => ⟨hbd x hx hgx k, hbd y hy hgy k⟩)
    have hlimφ : Tendsto (u ∘ φ) atTop (𝓝 w) := hlim.comp hφ.tendsto_atTop
    have inside (c : ℕ → ℂ) (hc : ∀ k, c k ∈ exterior) (hgc' : ∀ k, g (c k) = u k) (c0 : ℂ)
        (hc0 : Tendsto (fun k => c (φ k)) atTop (𝓝 c0)) : c0 ∈ exterior ∧ g c0 = w := by
      have h1 : 1 ≤ ‖c0‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hc0.norm fun k => (hc (φ k)).le
      have hext : c0 ∈ exterior := by
        refine lt_of_le_of_ne h1 fun heq => hwK ?_
        have hc00 : c0 ≠ 0 := by rintro rfl; simp at heq
        have hlc : ContinuousAt (level m a) c0 := by
          have hsc : Continuous (side m a) := by unfold side; fun_prop
          exact (continuousAt_id.pow m).mul ((hsc.continuousAt.comp (continuousAt_inv₀ hc00)).pow 2)
        have h4 : Tendsto (fun k => level m a (c (φ k))) atTop (𝓝 (outer m a w)) :=
          (hoc.continuousAt.tendsto.comp hlimφ).congr fun k => by
            simp only [comp_apply]; rw [← hgc' (φ k), houter (hc (φ k))]
        have h5 : outer m a w = level m a c0 := tendsto_nhds_unique h4 (hlc.tendsto.comp hc0)
        show (outer m a w).im = 0 ∧ 0 ≤ (outer m a w).re ∧ (outer m a w).re ≤ 16
        rw [h5]; exact level_circle hm ha0 ha1 heq.symm
      exact ⟨hext, tendsto_nhds_unique (((hgan c0 hext).continuousAt.tendsto.comp hc0).congr fun k => hgc' (φ k)) hlimφ⟩
    have hq1 : Tendsto (fun k => x (φ k)) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have hq2 : Tendsto (fun k => y (φ k)) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨hx0, hgx0⟩ := inside x hx hgx q.1 hq1
    obtain ⟨hy0, hgy0⟩ := inside y hy hgy q.2 hq2
    refine ⟨hwK, q.1, hx0, q.2, hy0, fun heq => ?_, hgx0, hgy0⟩
    obtain ⟨d, hd0, hd⟩ := hgd hx0
    have hf := hd.hasStrictFDerivAt_equiv hd0
    set Φ := hf.toOpenPartialHomeomorph g
    have hsrc : Φ.source ∈ 𝓝 q.1 := Φ.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source
    rw [← heq] at hq2
    obtain ⟨k, h1, h2⟩ := ((hq1.eventually hsrc).and (hq2.eventually hsrc)).exists
    have hco : (Φ : ℂ → ℂ) = g := hf.toOpenPartialHomeomorph_coe
    refine hxy (φ k) (Φ.injOn h1 h2 ?_)
    rw [hco, hgx, hgy]
  have hprof : profile g = fun t => v t ^ 2 - c0 * t := by
    funext t
    by_cases ht0 : t = 0
    · simp [ht0, hv0]
    · rw [profile_of_ne ht0]; simp only [hg, inv_inv]; field_simp [ht0]
  have hTbd : Bornology.IsBounded T := by
    have h0d : disc ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0m
    set p2 : ℂ → ℂ := fun t => v t ^ 2 - c0 * t
    have hp2a : AnalyticOnNhd ℂ p2 disc := fun t ht => ((hva t ht).pow 2).sub (analyticAt_const.mul analyticAt_id)
    have hp20 : p2 0 = 1 := by simp [p2, hv0]
    have hdsl : AnalyticOnNhd ℂ (dslope p2 0) disc :=
      ((Complex.differentiableOn_dslope h0d).mpr hp2a.differentiableOn).analyticOnNhd isOpen_ball
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
      (hdsl.deriv.continuousOn.mono fun s hs => mem_disc_of_norm_lt (by linarith [mem_closedBall_zero_iff.mp hs]))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self (by norm_num)))
    set R : ℝ := max 2 (2 * C + 2)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hinj : ∀ x y : ℂ, R < ‖x‖ → R < ‖y‖ → g x = g y → x = y := by
      intro x y hx hy heq
      by_contra hxy
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
      have hxi : x⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_inv, one_div]; exact inv_anti₀ two_pos (by linarith)
      have hyi : y⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_inv, one_div]; exact inv_anti₀ two_pos (by linarith)
      have hconv : Convex ℝ (closedBall (0 : ℂ) (1 / 2)) := convex_closedBall 0 (1 / 2)
      have hdiff : ∀ s ∈ closedBall (0 : ℂ) (1 / 2), HasDerivWithinAt (dslope p2 0) (deriv (dslope p2 0) s)
          (closedBall (0 : ℂ) (1 / 2)) s := fun s hs =>
        (hdsl s (mem_disc_of_norm_lt (by linarith [mem_closedBall_zero_iff.mp hs]))).differentiableAt.hasDerivAt.hasDerivWithinAt
      have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hC hyi hxi
      have hgx : g x = x + dslope p2 0 x⁻¹ := by
        rw [hg, dslope_of_ne _ (inv_ne_zero hx0), slope_def_field, hp20, sub_zero]
        simp only [p2]; field_simp [hx0]; ring
      have hgy : g y = y + dslope p2 0 y⁻¹ := by
        rw [hg, dslope_of_ne _ (inv_ne_zero hy0), slope_def_field, hp20, sub_zero]
        simp only [p2]; field_simp [hy0]; ring
      have hsub : x - y = -(dslope p2 0 x⁻¹ - dslope p2 0 y⁻¹) := by linear_combination hgy - hgx + heq
      have hinv_sub : ‖x⁻¹ - y⁻¹‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
        have e : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp [hx0, hy0]
        rw [e, norm_div, norm_mul, norm_sub_rev]
      have hnorm : ‖x - y‖ ≤ C * (‖x - y‖ / (‖x‖ * ‖y‖)) := by
        calc ‖x - y‖ = ‖dslope p2 0 x⁻¹ - dslope p2 0 y⁻¹‖ := by rw [hsub, norm_neg]
          _ ≤ C * ‖x⁻¹ - y⁻¹‖ := hlip
          _ = C * (‖x - y‖ / (‖x‖ * ‖y‖)) := by rw [hinv_sub]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hprod : R * R < ‖x‖ * ‖y‖ := mul_lt_mul hx hy.le (by linarith) (by linarith)
      have hR1 : C < R * R := by have : 2 * C + 2 ≤ R := le_max_right _ _; nlinarith
      have hlt' : C * (‖x - y‖ / (‖x‖ * ‖y‖)) < ‖x - y‖ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have h1 := mul_lt_mul_of_pos_right (hR1.trans hprod) hpos
        linarith
      linarith
    have hKc0 : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun z hz => mem_closedBall_zero_iff.mpr hz.2
    have hlc : ContinuousOn (level m a) {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
      have hsc : Continuous (side m a) := by unfold side; fun_prop
      exact (continuousOn_id.pow m).mul
        ((hsc.continuousOn.comp (continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (zero_lt_one.trans_le hz.1))
          (mapsTo_univ _ _)).pow 2)
    obtain ⟨M, hM⟩ := hKc0.exists_bound_of_continuousOn hlc
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨4 + max M 0, fun w ⟨_, x, hx, y, hy, hxy, hgx, hgy⟩ => ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra hbig; push Not at hbig
    have far (c : ℂ) (hc : c ∈ exterior) (hgc' : g c = w) : R < ‖c‖ := by
      by_contra hle; push Not at hle
      have h1 := hM c ⟨(show 1 < ‖c‖ from hc).le, hle⟩
      rw [← houter hc, hgc'] at h1
      linarith [outer_large hm ha0 ha1 w, le_max_left M 0]
    exact hxy (hinj x y (far x hx hgx) (far y hy hgy) (hgx.trans hgy.symm))
  have hTempty : ∀ w, w ∉ T := fun w hw =>
    no_region hm ha0 hTbd hTopen hw fun y hy => by
      rw [hTopen.frontier_eq] at hy
      by_cases hyK : y ∈ K
      · exact hyK.1
      · exact absurd (hTclosed y hy.1 hyK) hy.2
  have huniv : InjOn g exterior := fun x hx y hy hxy => by
    by_contra hne'
    have h1 := persist x y (g x) hx hy hne' rfl hxy.symm
    refine not_real_nhds hm ha0 (g x) (h1.mono fun u hu => ?_)
    by_cases huK : u ∈ K
    · exact huK.1
    · exact absurd ⟨huK, hu⟩ (hTempty u)
  -- Centered: deriv (profile g) 0 = 0
  have hcent : deriv (profile g) 0 = 0 := by
    have hvd : HasDerivAt v (deriv v 0) 0 := (hva 0 h0m).differentiableAt.hasDerivAt
    have hcd1 : HasDerivAt (fun t => curve m a t (v t)) ((m : ℂ) * deriv v 0 - (a : ℂ)) 0 := by
      have d1 := hvd.pow m
      have d2 := ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).mul (hvd.pow (m - 2))
      have d3 : HasDerivAt (side m a) 0 0 := by
        unfold side
        have e1 := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (paramB m a : ℂ)).const_sub (1 : ℂ)
        have e2 := (hasDerivAt_pow (m - 2) (0 : ℂ)).const_mul (paramB m a : ℂ)
        have e3 := hasDerivAt_pow m (0 : ℂ)
        refine ((e1.sub e2).add e3).congr_deriv ?_
        simp [zero_pow (by omega : m - 2 - 1 ≠ 0), zero_pow (by omega : m - 1 ≠ 0)]
      refine ((d1.sub d2).sub d3).congr_deriv ?_
      simp [hv0]
    have hcd0 : HasDerivAt (fun t => curve m a t (v t)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0m) fun t ht => hv t ht)
    have hdv : (m : ℂ) * deriv v 0 = (a : ℂ) := sub_eq_zero.mp (hcd1.unique hcd0)
    have hdp : HasDerivAt (profile g) (2 * v 0 * deriv v 0 - c0) 0 := by
      rw [hprof]
      have d := (hvd.pow 2).sub ((hasDerivAt_id (0 : ℂ)).const_mul c0)
      refine d.congr_deriv ?_; simp
    rw [hdp.deriv, hv0, hc0]
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hmc]
    linear_combination 2 * hdv
  have hprofa : AnalyticOnNhd ℂ (profile g) disc := by
    rw [hprof]
    exact fun t ht => ((hva t ht).pow 2).sub (analyticAt_const.mul analyticAt_id)
  exact ⟨g, v, ⟨hgan, huniv, hprofa, hcent⟩, hva, hv0, hv, hprof⟩

/-! ### Exact `a⁴` coefficient expansion by polynomial valuation mod `X⁵` -/

private def mulCoeff (p q : ℕ → ℝ[X]) (j : ℕ) : ℝ[X] :=
  ∑ i ∈ range (j + 1), p i * q (j - i)

private def powCoeff (p : ℕ → ℝ[X]) : ℕ → ℕ → ℝ[X]
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => mulCoeff (powCoeff p k) p j

private theorem powCoeff_zero_arg (p : ℕ → ℝ[X]) (hp0 : p 0 = 1) : ∀ k : ℕ, powCoeff p k 0 = 1
  | 0 => by simp [powCoeff]
  | k + 1 => by simp [powCoeff, mulCoeff, powCoeff_zero_arg p hp0 k, hp0]

private theorem powCoeff_one_arg (p : ℕ → ℝ[X]) (hp0 : p 0 = 1) : ∀ k : ℕ, powCoeff p k 1 = (k : ℝ[X]) * p 1
  | 0 => by simp [powCoeff]
  | k + 1 => by
    simp only [powCoeff, mulCoeff, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      powCoeff_zero_arg p hp0 k, powCoeff_one_arg p hp0 k, hp0, one_mul, mul_one, Nat.cast_add, Nat.cast_one]
    ring

private theorem powCoeff_two_arg (p : ℕ → ℝ[X]) (hp0 : p 0 = 1) :
    ∀ k : ℕ, powCoeff p k 2 = (k : ℝ[X]) * p 2 + C ((k : ℝ) * ((k : ℝ) - 1) / 2) * p 1 ^ 2
  | 0 => by simp [powCoeff]
  | k + 1 => by
    simp only [powCoeff, mulCoeff, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, powCoeff_zero_arg p hp0 k, powCoeff_one_arg p hp0 k, powCoeff_two_arg p hp0 k,
      hp0, one_mul, mul_one]
    have e1 : ((k + 1 : ℕ) : ℝ[X]) = C ((k : ℝ) + 1) := by rw [← map_natCast C]; push_cast; rfl
    have e2 : (k : ℝ[X]) = C (k : ℝ) := (map_natCast C k).symm
    have e3 : C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2)
        = C ((k : ℝ) * ((k : ℝ) - 1) / 2) + C (k : ℝ) := by
      rw [← map_add]; congr 1; push_cast; ring
    have e4 : C ((k : ℝ) + 1) = C (k : ℝ) + 1 := by rw [map_add, map_one]
    rw [e1, e2, e3, e4]
    ring

private theorem powCoeff_congr {p q : ℕ → ℝ[X]} {j : ℕ} (h : ∀ i ≤ j, p i = q i) :
    ∀ k : ℕ, powCoeff p k j = powCoeff q k j
  | 0 => rfl
  | k + 1 => by
    simp only [powCoeff, mulCoeff]
    refine sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [powCoeff_congr (fun r hr => h r (hr.trans hij)) k, h (j - i) (Nat.sub_le _ _)]

private theorem powCoeff_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {p : ℕ → ℝ[X]} {a : ℝ} :
    ∀ (k j : ℕ), (∀ i ≤ j, taylorCoeff f i = (((p i).eval a : ℝ) : ℂ)) →
      taylorCoeff (fun t => f t ^ k) j = (((powCoeff p k j).eval a : ℝ) : ℂ)
  | 0, j, _ => by
    simp only [pow_zero, powCoeff]
    have h1 := taylorCoeff_pow j 0
    simp only [pow_zero] at h1
    rw [h1]; split_ifs <;> simp
  | k + 1, j, h => by
    have hfk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    have e : (fun t => f t ^ (k + 1)) = fun t => f t ^ k * f t := by funext t; rw [pow_succ]
    rw [e, taylorCoeff_mul hfk hf]
    simp only [powCoeff, mulCoeff, eval_finsetSum, eval_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    refine sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [powCoeff_eval hf k i (fun r hr => h r (hr.trans hij)), h (j - i) (Nat.sub_le _ _)]

private theorem dvd_powCoeff {p : ℕ → ℝ[X]} {j : ℕ} (h : ∀ i ≤ j, (X : ℝ[X]) ^ i ∣ p i) :
    ∀ k : ℕ, (X : ℝ[X]) ^ j ∣ powCoeff p k j
  | 0 => by
    simp only [powCoeff]
    split_ifs with hj
    · subst hj; simp
    · exact dvd_zero _
  | k + 1 => by
    simp only [powCoeff, mulCoeff]
    refine Finset.dvd_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := dvd_powCoeff (fun r hr => h r (hr.trans hij)) k
    have h2 := h (j - i) (Nat.sub_le _ _)
    have hpow : (X : ℝ[X]) ^ j = X ^ i * X ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
    rw [hpow]
    exact mul_dvd_mul h1 h2

private theorem powCoeff_add_high {m : ℕ} (hm : 7 ≤ m) {p q : ℕ → ℝ[X]}
    (hq : ∀ i < m - 2, q i = 0) :
    ∀ (k j : ℕ), j ≤ m →
      powCoeff (fun i => p i + q i) k j =
        powCoeff p k j + (k : ℝ[X]) * mulCoeff (powCoeff p (k - 1)) q j
  | 0, j, _ => by simp [powCoeff]
  | k + 1, j, hjm => by
    simp only [powCoeff, mulCoeff, Nat.add_sub_cancel]
    have hmul_zero : ∀ r ≤ m, mulCoeff (mulCoeff (powCoeff p (k - 1)) q) q r = 0 := by
      intro r hr
      unfold mulCoeff
      refine sum_eq_zero fun i hi => ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : r - i < m - 2
      · rw [hq _ h1, mul_zero]
      · have hi_lt : i < m - 2 := by omega
        have hinner : ∑ l ∈ range (i + 1), powCoeff p (k - 1) l * q (i - l) = 0 :=
          sum_eq_zero fun l hl => by
            have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [hq _ (by omega), mul_zero]
        rw [hinner, zero_mul]
    have hstep : ∑ i ∈ range (j + 1), powCoeff (fun r => p r + q r) k i * (p (j - i) + q (j - i))
        = (∑ i ∈ range (j + 1), powCoeff p k i * p (j - i))
          + (∑ i ∈ range (j + 1), powCoeff p k i * q (j - i))
          + (k : ℝ[X]) * (∑ i ∈ range (j + 1), mulCoeff (powCoeff p (k - 1)) q i * p (j - i))
          + (k : ℝ[X]) * mulCoeff (mulCoeff (powCoeff p (k - 1)) q) q j := by
      have hterm : ∀ i ∈ range (j + 1),
          powCoeff (fun r => p r + q r) k i * (p (j - i) + q (j - i))
          = powCoeff p k i * p (j - i) + powCoeff p k i * q (j - i)
            + (k : ℝ[X]) * (mulCoeff (powCoeff p (k - 1)) q i * p (j - i))
            + (k : ℝ[X]) * (mulCoeff (powCoeff p (k - 1)) q i * q (j - i)) := fun i hi => by
        have hij : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hjm
        rw [powCoeff_add_high hm hq k i hij]; ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      rfl
    rw [hstep, hmul_zero j hjm, mul_zero, add_zero]
    -- Reindex ∑ i, mulCoeff (powCoeff p (k-1)) q i * p (j - i) = mulCoeff (powCoeff p k) q j (for k ≥ 1)!
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [powCoeff, mulCoeff]
    · have hassoc : ∑ i ∈ range (j + 1), mulCoeff (powCoeff p (k - 1)) q i * p (j - i)
          = ∑ i ∈ range (j + 1), powCoeff p k i * q (j - i) := by
        -- Both equal ∑_{a+b+c = j} powCoeff p (k-1) a * q b * p c!
        have hk1 : k = (k - 1) + 1 := by omega
        have hlhs : ∑ i ∈ range (j + 1), mulCoeff (powCoeff p (k - 1)) q i * p (j - i)
            = ∑ b ∈ range (j + 1), q b * (∑ a ∈ range (j - b + 1), powCoeff p (k - 1) a * p (j - b - a)) := by
          unfold mulCoeff
          simp_rw [sum_mul]
          rw [Finset.sum_sigma']
          have hrhs : ∑ b ∈ range (j + 1), q b * ∑ a ∈ range (j - b + 1), powCoeff p (k - 1) a * p (j - b - a)
              = ∑ x ∈ (range (j + 1)).sigma (fun b => range (j - b + 1)),
                  q x.1 * (powCoeff p (k - 1) x.2 * p (j - x.1 - x.2)) := by
            simp_rw [mul_sum]; rw [Finset.sum_sigma']
          rw [hrhs]
          refine Finset.sum_nbij' (fun x => ⟨x.1 - x.2, x.2⟩) (fun y => ⟨y.1 + y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
          · intro y hy; simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega
          · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx; exact Sigma.ext (by dsimp; omega) (by dsimp; exact HEq.rfl)
          · intro y _; exact Sigma.ext (by dsimp; omega) (by dsimp; exact HEq.rfl)
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            have e : j - (x.1 - x.2) - x.2 = j - x.1 := by omega
            rw [e]; ring
        rw [hlhs]
        have hrhs2 : ∑ i ∈ range (j + 1), powCoeff p k i * q (j - i)
            = ∑ b ∈ range (j + 1), q b * powCoeff p k (j - b) := by
          refine Finset.sum_nbij' (fun i => j - i) (fun b => j - b) ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
          · intro b hb; simp only [Finset.mem_range] at hb ⊢; omega
          · intro i hi; simp only [Finset.mem_range] at hi; omega
          · intro b hb; simp only [Finset.mem_range] at hb; omega
          · intro i hi; simp only [Finset.mem_range] at hi; rw [show j - (j - i) = i by omega, mul_comm]
        rw [hrhs2]
        refine sum_congr rfl fun b _ => ?_
        congr 1
        conv_rhs => rw [hk1]
        rfl
      rw [hassoc]
      push_cast; ring

private def uPoly (m : ℕ) (j : ℕ) : ℝ[X] :=
  if j = 0 then 1
  else if j = 2 then C (-1 / (2 * (m : ℝ))) * X ^ 2
  else if j = m - 2 then C (-1 / (2 * (m : ℝ))) * X ^ 2
  else if j = m then 1
  else 0

private def recPoly (m : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 =>
    let prev : ℕ → ℝ[X] := fun i => if i < j + 1 then recPoly m i else 0
    C (1 / (m : ℝ)) * (uPoly m (j + 1) + X * powCoeff prev (m - 2) j - powCoeff prev m (j + 1))

private theorem recPoly_zero (m : ℕ) : recPoly m 0 = 1 := by rw [recPoly]

private theorem recPoly_step {m : ℕ} {j : ℕ} (hj : 1 ≤ j) :
    let prev : ℕ → ℝ[X] := fun i => if i < j then recPoly m i else 0
    recPoly m j = C (1 / (m : ℝ)) * (uPoly m j + X * powCoeff prev (m - 2) (j - 1) - powCoeff prev m j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [recPoly]
  rfl

private theorem recPoly_eq_taylor {m : ℕ} (hm : 7 ≤ m) {a : ℝ} {v : ℂ → ℂ}
    (hva : AnalyticOnNhd ℂ v disc) (hv0 : v 0 = 1) (hv : ∀ t ∈ disc, curve m a t (v t) = 0) :
    ∀ j ≤ m, taylorCoeff v j = (((recPoly m j).eval a : ℝ) : ℂ) := by
  have h0m : (0 : ℂ) ∈ disc := mem_ball_self one_pos
  have hva0 : AnalyticAt ℂ v 0 := hva 0 h0m
  have hside_coeff : ∀ j ≤ m, taylorCoeff (side m a) j = (((uPoly m j).eval a : ℝ) : ℂ) := by
    intro j hjm
    have e : side m a = fun t =>
        (1 - C (paramB m a : ℂ) * X ^ 2 - C (paramB m a : ℂ) * X ^ (m - 2) + X ^ m : ℂ[X]).eval t := by
      funext t; unfold side; simp
    rw [e, taylorCoeff_polynomial]
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_X_pow, uPoly, paramB]
    by_cases h0 : j = 0
    · rw [h0]; simp [ite_eq_right (by omega : 0 ≠ m - 2), ite_eq_right (by omega : 0 ≠ m)]
    by_cases h2 : j = 2
    · rw [h2]; simp [ite_eq_right (by omega : 2 ≠ m - 2), ite_eq_right (by omega : 2 ≠ m)]; push_cast; ring
    by_cases hm2 : j = m - 2
    · rw [hm2]; simp [ite_eq_right (by omega : m - 2 ≠ 0), ite_eq_right (by omega : m - 2 ≠ 2),
        ite_eq_right (by omega : m - 2 ≠ m)]; push_cast; ring
    by_cases hmm : j = m
    · rw [hmm]; simp [ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : m ≠ 2),
        ite_eq_right (by omega : m ≠ m - 2)]
    simp [h0, h2, hm2, hmm]
  have hcurve_eq : ∀ j ≤ m,
      taylorCoeff (fun t => v t ^ m) j
        - (a : ℂ) * (if 1 ≤ j then taylorCoeff (fun t => v t ^ (m - 2)) (j - 1) else 0)
        = taylorCoeff (side m a) j := by
    intro j _
    have h0 : taylorCoeff (fun t => curve m a t (v t)) j = 0 := by
      have heq : (fun t => curve m a t (v t)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0m) fun t ht => hv t ht
      rw [taylorCoeff_congr heq]; simp [taylorCoeff]
    have a1 : AnalyticAt ℂ (fun t => v t ^ m) 0 := hva0.pow m
    have hva_m2 : AnalyticAt ℂ (fun t => v t ^ (m - 2)) 0 := hva0.pow (m - 2)
    have a2 : AnalyticAt ℂ (fun t => (a : ℂ) * (t ^ 1 * v t ^ (m - 2))) 0 :=
      analyticAt_const.mul ((analyticAt_id.pow 1).mul hva_m2)
    have a12 : AnalyticAt ℂ (fun t => v t ^ m - (a : ℂ) * (t ^ 1 * v t ^ (m - 2))) 0 := a1.sub a2
    have a3 : AnalyticAt ℂ (side m a) 0 := by unfold side; fun_prop
    have efun : (fun t => curve m a t (v t))
        = fun t => (v t ^ m - (a : ℂ) * (t ^ 1 * v t ^ (m - 2))) - side m a t := by
      funext t; unfold curve; rw [pow_one]; ring
    rw [efun, taylorCoeff_sub a12 a3, taylorCoeff_sub a1 a2, taylorCoeff_const_mul,
      taylorCoeff_shift hva_m2] at h0
    exact sub_eq_zero.mp h0
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjm
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [taylorCoeff_zero, hv0, recPoly_zero]; simp
    · set prev : ℕ → ℝ[X] := fun i => if i < j then recPoly m i else 0 with hprev
      have hprev_eq : ∀ i < j, taylorCoeff v i = (((prev i).eval a : ℝ) : ℂ) := fun i hi => by
        simp only [hprev, ite_eq_left hi]; exact ih i hi (by omega)
      have hvm2 : taylorCoeff (fun t => v t ^ (m - 2)) (j - 1)
          = (((powCoeff prev (m - 2) (j - 1)).eval a : ℝ) : ℂ) :=
        powCoeff_eval hva0 (m - 2) (j - 1) fun i hi => hprev_eq i (by omega)
      have hvm_split : taylorCoeff (fun t => v t ^ m) j
          = (m : ℂ) * taylorCoeff v j + (((powCoeff prev m j).eval a : ℝ) : ℂ) := by
        suffices ∀ k : ℕ, taylorCoeff (fun t => v t ^ k) j
            = (k : ℂ) * taylorCoeff v j + (((powCoeff prev k j).eval a : ℝ) : ℂ) from this m
        intro k
        induction k with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, powCoeff, ite_eq_right (by omega : j ≠ 0),
            eval_zero, Complex.ofReal_zero]
          have h1 := taylorCoeff_pow j 0; simp only [pow_zero] at h1
          rw [h1, ite_eq_right (by omega : j ≠ 0)]
        | succ k ihk =>
          have hvak : AnalyticAt ℂ (fun t => v t ^ k) 0 := hva0.pow k
          have e : (fun t => v t ^ (k + 1)) = fun t => v t ^ k * v t := by funext t; rw [pow_succ]
          rw [e, taylorCoeff_mul hvak hva0]
          simp only [powCoeff, mulCoeff, eval_finsetSum, eval_mul, Complex.ofReal_sum, Complex.ofReal_mul]
          have hsub1 : j - 1 + 1 = j := by omega
          rw [sum_range_succ, sum_range_succ]
          conv_lhs => arg 1; rw [← hsub1, sum_range_succ']
          conv_rhs => arg 2; arg 1; rw [← hsub1, sum_range_succ']
          simp only [Nat.sub_zero, Nat.sub_self]
          have hv0k : taylorCoeff (fun t => v t ^ k) 0 = 1 := by rw [taylorCoeff_zero, hv0, one_pow]
          have hv01 : taylorCoeff v 0 = 1 := by rw [taylorCoeff_zero, hv0]
          have hp0 : prev 0 = 1 := by simp [hprev, hj, recPoly_zero]
          have hpk0 : powCoeff prev k 0 = 1 := powCoeff_zero_arg prev hp0 k
          have hpj : prev j = 0 := by simp [hprev]
          have hmid : ∑ i ∈ range (j - 1), taylorCoeff (fun t => v t ^ k) (i + 1) * taylorCoeff v (j - (i + 1))
              = ∑ i ∈ range (j - 1), (((powCoeff prev k (i + 1)).eval a : ℝ) : ℂ) * (((prev (j - (i + 1))).eval a : ℝ) : ℂ) := by
            refine sum_congr rfl fun i hi => ?_
            have hi1 : i + 1 < j := by have := Finset.mem_range.mp hi; omega
            rw [powCoeff_eval hva0 k (i + 1) (fun r hr => hprev_eq r (hr.trans_lt hi1)),
              hprev_eq (j - (i + 1)) (by omega)]
          simp only [hsub1]
          rw [hmid, hv0k, hv01, hpk0, hp0, hpj, ihk]
          simp only [eval_one, eval_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_one,
            mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
          ring
      have heq := hcurve_eq j hjm
      rw [hvm_split, ite_eq_left (by omega : 1 ≤ j), hvm2, hside_coeff j hjm] at heq
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [recPoly_step hj]
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      rw [← hprev]
      field_simp [hmc]
      linear_combination heq

private theorem recPoly_valuation {m : ℕ} (hm : 7 ≤ m) :
    ∀ j ≤ m - 3, (X : ℝ[X]) ^ j ∣ recPoly m j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjm
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [recPoly_zero]
    · rw [recPoly_step hj]
      set prev : ℕ → ℝ[X] := fun i => if i < j then recPoly m i else 0
      have hprev : ∀ i ≤ j, (X : ℝ[X]) ^ i ∣ prev i := fun i hi => by
        by_cases hlt : i < j
        · simp only [prev, ite_eq_left hlt]; exact ih i hlt (by omega)
        · simp only [prev, ite_eq_right hlt]; exact dvd_zero _
      have hu : (X : ℝ[X]) ^ j ∣ uPoly m j := by
        unfold uPoly
        by_cases h2 : j = 2
        · subst h2; simp
        · simp [ite_eq_right (by omega : j ≠ 0), ite_eq_right h2,
            ite_eq_right (by omega : j ≠ m - 2), ite_eq_right (by omega : j ≠ m)]
      have h1 : (X : ℝ[X]) ^ j ∣ X * powCoeff prev (m - 2) (j - 1) := by
        have h' := dvd_powCoeff (j := j - 1) (fun i hi => hprev i (by omega)) (m - 2)
        have hpow : (X : ℝ[X]) ^ j = X * X ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
        rw [hpow]
        exact mul_dvd_mul_left X h'
      have h2 : (X : ℝ[X]) ^ j ∣ powCoeff prev m j := dvd_powCoeff hprev m
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_add hu h1) h2) _

private theorem recPoly_one {m : ℕ} (hm : 7 ≤ m) :
    recPoly m 1 = C (1 / (m : ℝ)) * X := by
  rw [recPoly_step le_rfl]
  set prev : ℕ → ℝ[X] := fun i => if i < 1 then recPoly m i else 0
  have hp0 : prev 0 = 1 := by simp [prev, recPoly_zero]
  have hp1 : prev 1 = 0 := by simp [prev]
  have hu : uPoly m 1 = 0 := by
    simp [uPoly, ite_eq_right (by omega : 1 ≠ m - 2), ite_eq_right (by omega : 1 ≠ m)]
  rw [hu, powCoeff_zero_arg prev hp0 (m - 2), powCoeff_one_arg prev hp0 m, hp1]
  ring

private theorem recPoly_two {m : ℕ} (hm : 7 ≤ m) :
    recPoly m 2 = C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2)) * X ^ 2 := by
  rw [recPoly_step (by norm_num)]
  set prev : ℕ → ℝ[X] := fun i => if i < 2 then recPoly m i else 0
  have hp0 : prev 0 = 1 := by simp [prev, recPoly_zero]
  have hp1 : prev 1 = C (1 / (m : ℝ)) * X := by simp [prev, recPoly_one hm]
  have hp2 : prev 2 = 0 := by simp [prev]
  have hu : uPoly m 2 = C (-1 / (2 * (m : ℝ))) * X ^ 2 := by simp [uPoly]
  rw [hu, powCoeff_one_arg prev hp0 (m - 2), powCoeff_two_arg prev hp0 m, hp1, hp2]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e1 : ((m - 2 : ℕ) : ℝ[X]) = C ((m : ℝ) - 2) := by
    rw [← map_natCast C, Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; rfl
  have e2 : (m : ℝ[X]) = C (m : ℝ) := by simp
  rw [e1, e2]
  have hscalar : (1 / (m : ℝ)) * ((-1 / (2 * (m : ℝ))) + ((m : ℝ) - 2) * (1 / (m : ℝ))
      - ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 / (m : ℝ)) ^ 2) = ((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2) := by
    field_simp [hm0]; ring
  calc C (1 / (m : ℝ)) * (C (-1 / (2 * (m : ℝ))) * X ^ 2 + X * (C ((m : ℝ) - 2) * (C (1 / (m : ℝ)) * X))
          - (C (m : ℝ) * 0 + C ((m : ℝ) * ((m : ℝ) - 1) / 2) * (C (1 / (m : ℝ)) * X) ^ 2))
      = C ((1 / (m : ℝ)) * ((-1 / (2 * (m : ℝ))) + ((m : ℝ) - 2) * (1 / (m : ℝ))
          - ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 / (m : ℝ)) ^ 2)) * X ^ 2 := by
        simp only [map_mul, map_add, map_sub, map_pow]; ring
    _ = C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2)) * X ^ 2 := by rw [hscalar]

private theorem recPoly_main_mod {m : ℕ} (hm : 7 ≤ m) :
    (X : ℝ[X]) ^ 5 ∣
      (mulCoeff (recPoly m) (recPoly m) m
        - (C (2 / (m : ℝ)) + C (((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4)) * X ^ 4)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdvd_le : ∀ {d : ℕ} {p : ℝ[X]}, 5 ≤ d → (X : ℝ[X]) ^ d ∣ p → (X : ℝ[X]) ^ 5 ∣ p :=
    fun hd hp => (pow_dvd_pow X hd).trans hp
  -- Step 1: recPoly m (m - 2) ≡ C (-1 / (2*m^2)) * X^2 (mod X^5)
  have hm2_mod : (X : ℝ[X]) ^ 5 ∣ (recPoly m (m - 2) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2) := by
    rw [recPoly_step (by omega : 1 ≤ m - 2)]
    set prev : ℕ → ℝ[X] := fun i => if i < m - 2 then recPoly m i else 0
    have hprev : ∀ i ≤ m - 2, (X : ℝ[X]) ^ i ∣ prev i := fun i hi => by
      by_cases hlt : i < m - 2
      · simp only [prev, ite_eq_left hlt]; exact recPoly_valuation hm i (by omega)
      · simp only [prev, ite_eq_right hlt]; exact dvd_zero _
    have hu : uPoly m (m - 2) = C (-1 / (2 * (m : ℝ))) * X ^ 2 := by
      simp [uPoly, ite_eq_right (by omega : m - 2 ≠ 0)]
    have h1 : (X : ℝ[X]) ^ 5 ∣ X * powCoeff prev (m - 2) (m - 2 - 1) := by
      have h' := dvd_powCoeff (j := m - 2 - 1) (fun i hi => hprev i (by omega)) (m - 2)
      have hpow : (X : ℝ[X]) ^ (m - 2) = X * X ^ (m - 2 - 1) := by rw [← pow_succ']; congr 1; omega
      exact hdvd_le (d := m - 2) (by omega) (by rw [hpow]; exact mul_dvd_mul_left X h')
    have h2 : (X : ℝ[X]) ^ 5 ∣ powCoeff prev m (m - 2) := hdvd_le (d := m - 2) (by omega) (dvd_powCoeff hprev m)
    rw [hu]
    have hsplit : C (1 / (m : ℝ)) * (C (-1 / (2 * (m : ℝ))) * X ^ 2 + X * powCoeff prev (m - 2) (m - 2 - 1)
          - powCoeff prev m (m - 2)) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2
        = C (1 / (m : ℝ)) * (X * powCoeff prev (m - 2) (m - 2 - 1) - powCoeff prev m (m - 2)) := by
      have hsc : (1 / (m : ℝ)) * (-1 / (2 * (m : ℝ))) = -1 / (2 * (m : ℝ) ^ 2) := by field_simp [hm0]
      rw [← hsc, map_mul]; ring
    rw [hsplit]
    exact dvd_mul_of_dvd_right (dvd_sub h1 h2) _
  -- Helper: low part cLow supported on i < m - 2
  set cLow : ℕ → ℝ[X] := fun i => if i < m - 2 then recPoly m i else 0 with hcLow
  have hcLow_val : ∀ i, (X : ℝ[X]) ^ i ∣ cLow i := fun i => by
    by_cases hlt : i < m - 2
    · simp only [hcLow, ite_eq_left hlt]; exact recPoly_valuation hm i (by omega)
    · simp only [hcLow, ite_eq_right hlt]; exact dvd_zero _
  have hcLow0 : cLow 0 = 1 := by simp [hcLow, (by omega : 0 < m - 2), recPoly_zero]
  have hcLow1 : cLow 1 = C (1 / (m : ℝ)) * X := by simp [hcLow, (by omega : 1 < m - 2), recPoly_one hm]
  have hcLow2 : cLow 2 = C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2)) * X ^ 2 := by
    simp [hcLow, (by omega : 2 < m - 2), recPoly_two hm]
  -- Step 2: recPoly m (m - 1) ≡ C (1 / (2*m^3)) * X^3 (mod X^5)
  have hm1_mod : (X : ℝ[X]) ^ 5 ∣ (recPoly m (m - 1) - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3) := by
    rw [recPoly_step (by omega : 1 ≤ m - 1)]
    set prev : ℕ → ℝ[X] := fun i => if i < m - 1 then recPoly m i else 0
    set hi1 : ℕ → ℝ[X] := fun i => if i = m - 2 then recPoly m (m - 2) else 0
    have hprev_eq : prev = fun i => cLow i + hi1 i := by
      funext i
      by_cases h1 : i < m - 2
      · simp [prev, hcLow, hi1, h1, (by omega : i < m - 1), ite_eq_right (by omega : i ≠ m - 2)]
      · by_cases h2 : i = m - 2
        · subst h2; simp [prev, hcLow, hi1, (by omega : m - 2 < m - 1)]
        · simp [prev, hcLow, hi1, h1, h2, ite_eq_right (by omega : ¬ i < m - 1)]
    have hhi1 : ∀ i < m - 2, hi1 i = 0 := fun i hi => by simp [hi1, ite_eq_right (by omega : i ≠ m - 2)]
    have hmul_m2 : mulCoeff (powCoeff cLow (m - 3)) hi1 (m - 2) = recPoly m (m - 2) := by
      unfold mulCoeff
      rw [sum_eq_single 0]
      · simp [hi1, powCoeff_zero_arg cLow hcLow0]
      · intro i hi hne
        simp only [hi1, ite_eq_right (by omega : m - 2 - i ≠ m - 2), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hmul_m1 : mulCoeff (powCoeff cLow (m - 1)) hi1 (m - 1) = ((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2) := by
      unfold mulCoeff
      rw [sum_eq_single 1]
      · simp [hi1, show m - 1 - 1 = m - 2 by omega, powCoeff_one_arg cLow hcLow0]
      · intro i hi hne
        have : i ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [hi1, ite_eq_right (by omega : m - 1 - i ≠ m - 2), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hu : uPoly m (m - 1) = 0 := by
      unfold uPoly
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hu, zero_add, hprev_eq, show m - 1 - 1 = m - 2 by omega,
      powCoeff_add_high hm hhi1 (m - 2) (m - 2) (by omega),
      powCoeff_add_high hm hhi1 m (m - 1) (by omega),
      show m - 2 - 1 = m - 3 by omega, hmul_m2, hmul_m1]
    have hlow1 : (X : ℝ[X]) ^ 5 ∣ X * powCoeff cLow (m - 2) (m - 2) :=
      dvd_mul_of_dvd_right (hdvd_le (d := m - 2) (by omega) (dvd_powCoeff (fun i _ => hcLow_val i) (m - 2))) X
    have hlow2 : (X : ℝ[X]) ^ 5 ∣ powCoeff cLow m (m - 1) :=
      hdvd_le (d := m - 1) (by omega) (dvd_powCoeff (fun i _ => hcLow_val i) m)
    have hcomb : C (1 / (m : ℝ)) * (X * ((m - 2 : ℕ) : ℝ[X]) * recPoly m (m - 2)
          - (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2)))
        - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3
        = C (-1 / (m : ℝ)) * X * (recPoly m (m - 2) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2) := by
      rw [hcLow1]
      have em2 : ((m - 2 : ℕ) : ℝ[X]) = C ((m : ℝ) - 2) := by
        rw [← map_natCast C, Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; rfl
      have em1 : ((m - 1 : ℕ) : ℝ[X]) = C ((m : ℝ) - 1) := by
        rw [← map_natCast C, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; rfl
      have em : (m : ℝ[X]) = C (m : ℝ) := (map_natCast C m).symm
      rw [em2, em1, em]
      have hsc1 : (1 / (m : ℝ)) * (((m : ℝ) - 2) - (m : ℝ) * (((m : ℝ) - 1) * (1 / (m : ℝ)))) = -1 / (m : ℝ) := by
        field_simp [hm0]; ring
      have hsc2 : (-1 / (m : ℝ)) * (-1 / (2 * (m : ℝ) ^ 2)) = 1 / (2 * (m : ℝ) ^ 3) := by
        field_simp [hm0]
      calc C (1 / (m : ℝ)) * (X * C ((m : ℝ) - 2) * recPoly m (m - 2)
              - C (m : ℝ) * (C ((m : ℝ) - 1) * (C (1 / (m : ℝ)) * X) * recPoly m (m - 2)))
            - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3
          = C ((1 / (m : ℝ)) * (((m : ℝ) - 2) - (m : ℝ) * (((m : ℝ) - 1) * (1 / (m : ℝ))))) * X * recPoly m (m - 2)
            - C ((-1 / (m : ℝ)) * (-1 / (2 * (m : ℝ) ^ 2))) * X ^ 3 := by
              rw [hsc2]; simp only [map_mul, map_sub]; ring
        _ = C (-1 / (m : ℝ)) * X * (recPoly m (m - 2) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2) := by
              rw [hsc1, map_mul]; ring
    have hre : C (1 / (m : ℝ)) * (X * (powCoeff cLow (m - 2) (m - 2) + ((m - 2 : ℕ) : ℝ[X]) * recPoly m (m - 2))
          - (powCoeff cLow m (m - 1) + (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2))))
        - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3
        = C (1 / (m : ℝ)) * (X * powCoeff cLow (m - 2) (m - 2) - powCoeff cLow m (m - 1))
          + (C (1 / (m : ℝ)) * (X * ((m - 2 : ℕ) : ℝ[X]) * recPoly m (m - 2)
            - (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2)))
            - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3) := by ring
    rw [hre, hcomb]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub hlow1 hlow2) _) (dvd_mul_of_dvd_right hm2_mod _)
  -- Step 3: recPoly m m ≡ C(1/m) + C((m-4)/(2*m^4)) * X^4 (mod X^5)
  have hm_mod : (X : ℝ[X]) ^ 5 ∣ (recPoly m m - (C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4)) := by
    rw [recPoly_step (by omega : 1 ≤ m)]
    set prev : ℕ → ℝ[X] := fun i => if i < m then recPoly m i else 0
    set hi2 : ℕ → ℝ[X] := fun i => if i = m - 2 then recPoly m (m - 2) else if i = m - 1 then recPoly m (m - 1) else 0
    have hprev_eq : prev = fun i => cLow i + hi2 i := by
      funext i
      by_cases h1 : i < m - 2
      · simp [prev, hcLow, hi2, h1, (by omega : i < m), ite_eq_right (by omega : i ≠ m - 2),
          ite_eq_right (by omega : i ≠ m - 1)]
      · by_cases h2 : i = m - 2
        · subst h2; simp [prev, hcLow, hi2, (by omega : m - 2 < m)]
        · by_cases h3 : i = m - 1
          · subst h3; simp [prev, hcLow, hi2, (by omega : m - 1 < m), (by omega : ¬ m - 1 < m - 2),
              ite_eq_right (by omega : m - 1 ≠ m - 2)]
          · simp [prev, hcLow, hi2, h1, h2, h3, ite_eq_right (by omega : ¬ i < m)]
    have hhi2 : ∀ i < m - 2, hi2 i = 0 := fun i hi => by
      simp [hi2, ite_eq_right (by omega : i ≠ m - 2), ite_eq_right (by omega : i ≠ m - 1)]
    have hmul_a : mulCoeff (powCoeff cLow (m - 3)) hi2 (m - 1)
        = recPoly m (m - 1) + ((m - 3 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2) := by
      unfold mulCoeff
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (m - 1 + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by norm_num)]
        simp [hi2, show m - 1 - 1 = m - 2 by omega, ite_eq_right (by omega : m - 1 ≠ m - 2),
          powCoeff_zero_arg cLow hcLow0, powCoeff_one_arg cLow hcLow0]
      · intro i hi hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        simp [hi2, ite_eq_right (by omega : m - 1 - i ≠ m - 2),
          ite_eq_right (by omega : m - 1 - i ≠ m - 1)]
    have hmul_b : mulCoeff (powCoeff cLow (m - 1)) hi2 m
        = ((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 1)
          + (((m - 1 : ℕ) : ℝ[X]) * cLow 2
            + C (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * cLow 1 ^ 2) * recPoly m (m - 2) := by
      unfold mulCoeff
      have hsub : ({1, 2} : Finset ℕ) ⊆ range (m + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by norm_num)]
        simp [hi2, ite_eq_right (by omega : m - 1 ≠ m - 2),
          powCoeff_one_arg cLow hcLow0, powCoeff_two_arg cLow hcLow0]
      · intro i hi hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        simp [hi2, ite_eq_right (by omega : m - i ≠ m - 2),
          ite_eq_right (by omega : m - i ≠ m - 1)]
    have hu : uPoly m m = 1 := by
      simp [uPoly, ite_eq_right (by omega : m ≠ 2), ite_eq_right (by omega : m ≠ m - 2)]
    rw [hu, hprev_eq, powCoeff_add_high hm hhi2 (m - 2) (m - 1) (by omega),
      powCoeff_add_high hm hhi2 m m le_rfl, show m - 2 - 1 = m - 3 by omega, hmul_a, hmul_b]
    have hlow1 : (X : ℝ[X]) ^ 5 ∣ X * powCoeff cLow (m - 2) (m - 1) :=
      dvd_mul_of_dvd_right (hdvd_le (d := m - 1) (by omega) (dvd_powCoeff (fun i _ => hcLow_val i) (m - 2))) X
    have hlow2 : (X : ℝ[X]) ^ 5 ∣ powCoeff cLow m m :=
      hdvd_le (d := m) (by omega) (dvd_powCoeff (fun i _ => hcLow_val i) m)
    -- Replace recPoly m (m-1) and recPoly m (m-2) by their mod X^5 values
    set d1 : ℝ[X] := recPoly m (m - 1) - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3
    set d2 : ℝ[X] := recPoly m (m - 2) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2
    have hm1e : recPoly m (m - 1) = C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3 + d1 := by simp [d1]
    have hm2e : recPoly m (m - 2) = C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2 + d2 := by simp [d2]
    have em1 : ((m - 1 : ℕ) : ℝ[X]) = C ((m : ℝ) - 1) := by
      rw [← map_natCast C, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; rfl
    have em2 : ((m - 2 : ℕ) : ℝ[X]) = C ((m : ℝ) - 2) := by
      rw [← map_natCast C, Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; rfl
    have em3 : ((m - 3 : ℕ) : ℝ[X]) = C ((m : ℝ) - 3) := by
      rw [← map_natCast C, Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; rfl
    have em : (m : ℝ[X]) = C (m : ℝ) := by simp
    have hcast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    -- Main identity after substituting hm1e, hm2e, hcLow1, hcLow2
    have hmain : C (1 / (m : ℝ)) * (1 + X * (((m - 2 : ℕ) : ℝ[X]) * (recPoly m (m - 1)
            + ((m - 3 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2)))
          - (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 1)
            + (((m - 1 : ℕ) : ℝ[X]) * cLow 2
              + C (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * cLow 1 ^ 2) * recPoly m (m - 2)))
        - (C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4)
        = (C (1 / (m : ℝ)) * (X * ((m - 2 : ℕ) : ℝ[X]) - (m : ℝ[X]) * ((m - 1 : ℕ) : ℝ[X]) * cLow 1)) * d1
          + (C (1 / (m : ℝ)) * (X * ((m - 2 : ℕ) : ℝ[X]) * ((m - 3 : ℕ) : ℝ[X]) * cLow 1
            - (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 2
              + C (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * cLow 1 ^ 2))) * d2 := by
      rw [hm1e, hm2e, hcLow1, hcLow2, em1, em2, em3, em, hcast1]
      have hsc : (1 / (m : ℝ)) * ((((m : ℝ) - 2) * (1 / (2 * (m : ℝ) ^ 3))
            + ((m : ℝ) - 2) * ((m : ℝ) - 3) * (1 / (m : ℝ)) * (-1 / (2 * (m : ℝ) ^ 2)))
          - (m : ℝ) * (((m : ℝ) - 1) * (1 / (m : ℝ)) * (1 / (2 * (m : ℝ) ^ 3))
            + (((m : ℝ) - 1) * (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2))
              + ((m : ℝ) - 1) * (((m : ℝ) - 1) - 1) / 2 * (1 / (m : ℝ)) ^ 2) * (-1 / (2 * (m : ℝ) ^ 2))))
          = ((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4) := by
        field_simp [hm0]; ring
      rw [← hsc]
      simp only [map_mul, map_add, map_sub, map_pow]
      ring
    have hre : C (1 / (m : ℝ)) * (1 + X * (powCoeff cLow (m - 2) (m - 1)
            + ((m - 2 : ℕ) : ℝ[X]) * (recPoly m (m - 1) + ((m - 3 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2)))
          - (powCoeff cLow m m + (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 1)
            + (((m - 1 : ℕ) : ℝ[X]) * cLow 2
              + C (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * cLow 1 ^ 2) * recPoly m (m - 2))))
        - (C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4)
        = C (1 / (m : ℝ)) * (X * powCoeff cLow (m - 2) (m - 1) - powCoeff cLow m m)
          + (C (1 / (m : ℝ)) * (1 + X * (((m - 2 : ℕ) : ℝ[X]) * (recPoly m (m - 1)
            + ((m - 3 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 2)))
          - (m : ℝ[X]) * (((m - 1 : ℕ) : ℝ[X]) * cLow 1 * recPoly m (m - 1)
            + (((m - 1 : ℕ) : ℝ[X]) * cLow 2
              + C (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * cLow 1 ^ 2) * recPoly m (m - 2)))
          - (C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4)) := by ring
    rw [hre, hmain]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub hlow1 hlow2) _)
      (dvd_add (dvd_mul_of_dvd_right hm1_mod _) (dvd_mul_of_dvd_right hm2_mod _))
  -- Step 4: mulCoeff (recPoly m) (recPoly m) m = ∑_{i=0}^m c_i c_{m-i} ≡ 2/m + ((m-2)/(2*m^4)) X^4 (mod X^5)
  unfold mulCoeff
  set S6 : Finset ℕ := {0, 1, 2, m - 2, m - 1, m} with hS6
  have hS6sub : S6 ⊆ range (m + 1) := by
    intro x hx; simp only [hS6, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsplit_sum : ∑ i ∈ range (m + 1), recPoly m i * recPoly m (m - i)
      = (∑ i ∈ S6, recPoly m i * recPoly m (m - i))
        + ∑ i ∈ range (m + 1) \ S6, recPoly m i * recPoly m (m - i) := by
    rw [← Finset.sum_sdiff hS6sub, add_comm]
  have hrest_dvd : (X : ℝ[X]) ^ 5 ∣ ∑ i ∈ range (m + 1) \ S6, recPoly m i * recPoly m (m - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at hi
    simp only [hS6, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi_le : i ≤ m - 3 := by omega
    have hmi_le : m - i ≤ m - 3 := by omega
    have h1 := recPoly_valuation hm i hi_le
    have h2 := recPoly_valuation hm (m - i) hmi_le
    have hpow : (X : ℝ[X]) ^ m = X ^ i * X ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    exact hdvd_le (d := m) (by omega) (by rw [hpow]; exact mul_dvd_mul h1 h2)
  have hS6_val : ∑ i ∈ S6, recPoly m i * recPoly m (m - i)
      = 2 * recPoly m m + 2 * recPoly m 1 * recPoly m (m - 1) + 2 * recPoly m 2 * recPoly m (m - 2) := by
    rw [hS6, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    simp only [Nat.sub_zero, Nat.sub_self, show m - (m - 2) = 2 by omega, show m - (m - 1) = 1 by omega,
      recPoly_zero, one_mul, mul_one]
    ring
  rw [hsplit_sum, hS6_val]
  set d0 : ℝ[X] := recPoly m m - (C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4)
  set d1 : ℝ[X] := recPoly m (m - 1) - C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3
  set d2 : ℝ[X] := recPoly m (m - 2) - C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2
  have h0e : recPoly m m = C (1 / (m : ℝ)) + C (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4)) * X ^ 4 + d0 := by simp [d0]
  have h1e : recPoly m (m - 1) = C (1 / (2 * (m : ℝ) ^ 3)) * X ^ 3 + d1 := by simp [d1]
  have h2e : recPoly m (m - 2) = C (-1 / (2 * (m : ℝ) ^ 2)) * X ^ 2 + d2 := by simp [d2]
  have hmain_eq : (2 * recPoly m m + 2 * recPoly m 1 * recPoly m (m - 1) + 2 * recPoly m 2 * recPoly m (m - 2))
        - (C (2 / (m : ℝ)) + C (((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4)) * X ^ 4)
      = 2 * d0 + (2 * recPoly m 1) * d1 + (2 * recPoly m 2) * d2 := by
    rw [h0e, h1e, h2e, recPoly_one hm, recPoly_two hm]
    have hsc0 : 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
    have hsc4 : 2 * (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 4))
        + 2 * (1 / (m : ℝ)) * (1 / (2 * (m : ℝ) ^ 3))
        + 2 * (((m : ℝ) - 4) / (2 * (m : ℝ) ^ 2)) * (-1 / (2 * (m : ℝ) ^ 2))
        = ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) := by
      field_simp [hm0]; ring
    rw [← hsc0, ← hsc4]
    simp only [map_mul, map_add, map_ofNat]
    ring
  rw [add_sub_right_comm, hmain_eq]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hm_mod _) (dvd_mul_of_dvd_right hm1_mod _))
    (dvd_mul_of_dvd_right hm2_mod _)) hrest_dvd

private theorem forward_fails_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ∃ g : ℂ → ℂ, Sigma g ∧ 2 / ((n : ℝ) + 1) < ‖forwardCoeff g n‖ := by
  set m := n + 1 with hm_def
  have hm : 7 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨Q, hQ⟩ := recPoly_main_mod hm
  have hpoly : ∀ a : ℝ, (mulCoeff (recPoly m) (recPoly m) m).eval a
      = 2 / (m : ℝ) + a ^ 4 * (((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a) := by
    intro a
    have h1 := congrArg (Polynomial.eval a) (eq_add_of_sub_eq' hQ)
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h1
    rw [h1]; ring
  have hpos0 : 0 < ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) := by
    have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    positivity
  have hcont : ContinuousAt (fun a : ℝ => ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a) 0 := by
    have : Continuous (fun a : ℝ => ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a) :=
      continuous_const.add (continuous_id.mul Q.continuous)
    exact this.continuousAt
  have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), 0 < ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a :=
    hcont.eventually (lt_mem_nhds (by simpa using hpos0))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  set a : ℝ := min (1 / 2) (δ / 2) with ha_def
  have ha0 : 0 < a := lt_min (by norm_num) (by linarith)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have haδ : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hpos_a : 0 < ((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a := hδ haδ
  obtain ⟨g, v, hgS, hva, hv0, hv, hprof⟩ := exists_map hm ha0 ha1
  refine ⟨g, hgS, ?_⟩
  have h0m : (0 : ℂ) ∈ disc := mem_ball_self one_pos
  have hva0 : AnalyticAt ℂ v 0 := hva 0 h0m
  have hbn : forwardCoeff g n = (((mulCoeff (recPoly m) (recPoly m) m).eval a : ℝ) : ℂ) := by
    rw [forwardCoeff, show n + 1 = m from rfl, hprof]
    have hva2 : AnalyticAt ℂ (fun t => v t ^ 2) 0 := hva0.pow 2
    have ha_lin : AnalyticAt ℂ (fun t : ℂ => (2 * a / (m : ℝ) : ℂ) * t) 0 := analyticAt_const.mul analyticAt_id
    have e1 : (fun t : ℂ => (2 * a / (m : ℝ) : ℂ) * t) = fun t => (2 * a / (m : ℝ) : ℂ) * t ^ 1 := by
      funext t; rw [pow_one]
    rw [taylorCoeff_sub hva2 ha_lin, e1, taylorCoeff_const_mul, taylorCoeff_pow,
      ite_eq_right (by omega : m ≠ 1), mul_zero, sub_zero]
    have h2 := powCoeff_eval hva0 2 m (recPoly_eq_taylor hm hva hv0 hv)
    have hpc2 : powCoeff (recPoly m) 2 m = mulCoeff (recPoly m) (recPoly m) m := by
      simp only [powCoeff, mulCoeff]
      refine sum_congr rfl fun i hi => ?_
      congr 1
      have : powCoeff (recPoly m) 1 i = recPoly m i := by
        simp [powCoeff, mulCoeff]
      exact this
    rw [h2, hpc2]
  rw [hbn, Complex.norm_real, Real.norm_eq_abs]
  have hgt : 2 / ((n : ℝ) + 1) < (mulCoeff (recPoly m) (recPoly m) m).eval a := by
    rw [hpoly a, show ((n : ℝ) + 1) = (m : ℝ) by exact_mod_cast hm_def.symm]
    have : 0 < a ^ 4 * (((m : ℝ) - 2) / (2 * (m : ℝ) ^ 4) + a * Q.eval a) := by positivity
    linarith
  exact hgt.trans_le (le_abs_self _)

end ForwardEven

/-- The analogue `|b_n| ≤ 2/(n+1)` fails at every even `n ≥ 6`. -/
theorem forward_conjecture_fails_even {n : ℕ} (hn : 6 ≤ n) (_heven : Even n) :
    ∃ g : ℂ → ℂ, Sigma g ∧ 2 / ((n : ℝ) + 1) < ‖forwardCoeff g n‖ :=
  ForwardEven.forward_fails_ge_six hn

end Springer

