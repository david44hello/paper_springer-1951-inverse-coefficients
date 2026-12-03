/-
Fourier pairing on circles and Green's formula in polar form, used for the area inequality.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.AreaLower
public import Springer.AreaLaurent
public import Springer.PolynomialCoeff

set_option backward.proofsInPublic true
@[expose] public section

/-!
The area inequality for a polynomial of a map of the exterior class: if `P(g(z)) = Q(z) + H(1/z)` with `Q` a
polynomial and `H` analytic in the disk with `H(0) = 0`, then `Σ k |h_k|² ≤ Σ n |q_n|²`.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset Polynomial
open scoped Topology ENNReal Real ComplexConjugate Polynomial
namespace Springer

/-- The integrals of the characters over one period. -/
theorem integral_character (n : ℤ) :
    ∫ θ in (-π)..π, Complex.exp ((n:ℂ) * θ * I) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · simp [h, two_mul]
  · have hne : (n:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    have e1 : ∀ θ : ℝ, (n:ℂ) * θ * I = ((n:ℂ) * I) * θ := fun θ => by ring
    simp only [e1]
    rw [integral_exp_mul_complex hne]
    have e : Complex.exp ((n:ℂ) * I * (π:ℝ)) = Complex.exp ((n:ℂ) * I * ((-π : ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [e, sub_self, zero_div]

theorem norm_character (n : ℤ) (θ : ℝ) : ‖Complex.exp ((n:ℂ) * θ * I)‖ = 1 := by
  have e : (n:ℂ) * θ * I = (((n:ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem continuous_fourierSum {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖) :
    Continuous fun θ : ℝ => ∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I) := by
  refine continuous_tsum (fun n => by fun_prop) hc (fun n θ => ?_)
  rw [norm_mul, norm_character, mul_one]

theorem summable_fourierTerm {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖) (θ : ℝ) :
    Summable fun n : ℤ => c n * Complex.exp ((n:ℂ) * θ * I) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_character, mul_one] using hc

/-- Parseval for two absolutely convergent Fourier series. -/
theorem fourier_pairing (c d : ℤ → ℂ) (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    ∫ θ in (-π)..π, (∑' n : ℤ, d n * Complex.exp ((n:ℂ) * θ * I))
        * conj (∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I))
      = 2 * π * ∑' n : ℤ, d n * conj (c n) := by
  set C : ℝ → ℂ := fun θ => ∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I) with hC
  have hCc : Continuous C := continuous_fourierSum hc
  set B : ℝ := ∑' n : ℤ, ‖c n‖ with hB
  have hCb : ∀ θ, ‖C θ‖ ≤ B := by
    intro θ
    have hs : Summable fun n : ℤ => ‖c n * Complex.exp ((n:ℂ) * θ * I)‖ := by
      simpa only [norm_mul, norm_character, mul_one] using hc
    refine (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun n => ?_)
    rw [norm_mul, norm_character, mul_one]
  -- the pairing of one character with the second series
  have one : ∀ n : ℤ, ∫ θ in (-π)..π, Complex.exp ((n:ℂ) * θ * I) * conj (C θ)
      = 2 * π * conj (c n) := by
    intro n
    have H : HasSum (fun m : ℤ => ∫ θ in (-π)..π,
          conj (c m) * Complex.exp (((n - m : ℤ):ℂ) * θ * I))
        (∫ θ in (-π)..π, Complex.exp ((n:ℂ) * θ * I) * conj (C θ)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖c m‖)
        (fun m => (by fun_prop : Continuous fun θ : ℝ =>
          conj (c m) * Complex.exp (((n - m : ℤ):ℂ) * θ * I)).aestronglyMeasurable)
        (fun m => Eventually.of_forall fun θ _ => ?_)
        (Eventually.of_forall fun _ _ => hc) intervalIntegrable_const
        (Eventually.of_forall fun θ _ => ?_)
      · rw [norm_mul, norm_character, mul_one, RCLike.norm_conj]
      · have h1 := (Complex.hasSum_conj'.mpr (summable_fourierTerm hc θ).hasSum).mul_left
          (Complex.exp ((n:ℂ) * θ * I))
        refine h1.congr_fun fun m => ?_
        rw [map_mul, ← Complex.exp_conj, mul_left_comm, ← Complex.exp_add]
        congr 2
        simp only [map_mul, map_intCast, conj_ofReal, conj_I]
        push_cast
        ring
    have H' : HasSum (fun m : ℤ => ∫ θ in (-π)..π,
        conj (c m) * Complex.exp (((n - m : ℤ):ℂ) * θ * I)) (conj (c n) * (2 * π)) := by
      have e : ∀ m : ℤ, ∫ θ in (-π)..π, conj (c m) * Complex.exp (((n - m : ℤ):ℂ) * θ * I)
          = if m = n then conj (c n) * (2 * π) else 0 := by
        intro m
        rw [intervalIntegral.integral_const_mul, integral_character]
        by_cases h : m = n
        · rw [ite_eq_left h, ite_eq_left (by omega), h]
        · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
      simp only [e]
      exact hasSum_ite_eq n _
    rw [H.unique H', mul_comm]
  have H : HasSum (fun n : ℤ => ∫ θ in (-π)..π, d n * (Complex.exp ((n:ℂ) * θ * I) * conj (C θ)))
      (∫ θ in (-π)..π, (∑' n : ℤ, d n * Complex.exp ((n:ℂ) * θ * I)) * conj (C θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => ‖d n‖ * B)
      (fun n => (continuous_const.mul ((by fun_prop : Continuous fun θ : ℝ =>
        Complex.exp ((n:ℂ) * θ * I)).mul (Complex.continuous_conj.comp hCc))).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun θ _ => ?_)
      (Eventually.of_forall fun _ _ => hd.mul_right B) intervalIntegrable_const
      (Eventually.of_forall fun θ _ => ?_)
    · rw [norm_mul, norm_mul, norm_character, one_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hCb θ) (norm_nonneg _)
    · refine ((summable_fourierTerm hd θ).hasSum.mul_right (conj (C θ))).congr_fun fun n => ?_
      ring
  rw [← H.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [intervalIntegral.integral_const_mul, one]
  ring

/-- Termwise derivative of an absolutely convergent Fourier series. -/
theorem fourier_hasDerivAt (c : ℤ → ℂ) (hc : Summable fun n => ‖c n‖)
    (hd : Summable fun n : ℤ => ‖(n:ℂ) * c n‖) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => ∑' n : ℤ, c n * Complex.exp ((n:ℂ) * x * I))
      (∑' n : ℤ, ((n:ℂ) * c n * I) * Complex.exp ((n:ℂ) * θ * I)) θ := by
  refine hasDerivAt_tsum (u := fun n : ℤ => ‖(n:ℂ) * c n‖)
    (g := fun (n : ℤ) (x : ℝ) => c n * Complex.exp ((n:ℂ) * x * I))
    (g' := fun (n : ℤ) (x : ℝ) => ((n:ℂ) * c n * I) * Complex.exp ((n:ℂ) * x * I)) hd
    (fun n x => ?_) (fun n x => ?_) (summable_fourierTerm hc 0) θ
  · have h1 : HasDerivAt (fun y : ℝ => (n:ℂ) * y * I) ((n:ℂ) * I) x := by
      have := ((hasDerivAt_id x).ofReal_comp.const_mul (n:ℂ)).mul_const I
      simpa using this
    have h2 := h1.cexp.const_mul (c n)
    convert h2 using 1
    ring
  · rw [norm_mul, norm_character, mul_one, norm_mul, Complex.norm_I, mul_one]

/-- The boundary integral of a Fourier series against its derivative. -/
theorem fourier_green (c : ℤ → ℂ) (hc : Summable fun n => ‖c n‖)
    (hd : Summable fun n : ℤ => ‖(n:ℂ) * c n‖) :
    ∫ θ in (-π)..π, (∑' n : ℤ, ((n:ℂ) * c n * I) * Complex.exp ((n:ℂ) * θ * I))
        * conj (∑' n : ℤ, c n * Complex.exp ((n:ℂ) * θ * I))
      = 2 * π * I * ((∑' n : ℤ, (n:ℝ) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
  have hd' : Summable fun n : ℤ => ‖(n:ℂ) * c n * I‖ := by
    simpa only [norm_mul _ I, Complex.norm_I, mul_one] using hd
  rw [fourier_pairing c _ hc hd', Complex.ofReal_tsum, mul_assoc (2 * (π:ℂ)) I, ← tsum_mul_left (a := I)]
  congr 1
  refine tsum_congr fun n => ?_
  have e : c n * conj (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (n:ℂ) * c n * I * conj (c n) = I * ((n:ℂ) * (c n * conj (c n))) := by ring
    _ = I * (((n:ℝ) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by rw [e]; push_cast; ring

/-- Green's formula for `|P'|²` over the region swept by the segments to a closed curve, in polar form. -/
theorem polar_green (P : ℂ[X]) (γ γ' : ℝ → ℂ) (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ) (hc : Continuous γ')
    (hper : γ π = γ (-π)) :
    ((∫ θ in (-π)..π, (∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2)
        * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
      = (∫ θ in (-π)..π, (P.derivative.eval (γ θ) * γ' θ) * conj (P.eval (γ θ))) / (2 * I) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hγ θ).continuousAt
  set N := P.natDegree + 1 with hN
  set a : ℕ → ℂ := fun j => P.coeff j with ha
  have hP : ∀ w : ℂ, P.eval w = ∑ j ∈ range N, a j * w ^ j := fun w =>
    eval_eq_sum_range' (by omega) w
  have hP' : ∀ w : ℂ, P.derivative.eval w = ∑ j ∈ range N, a j * j * w ^ (j - 1) := by
    intro w
    conv_lhs => rw [P.as_sum_range' N (by omega)]
    rw [derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [derivative_monomial, eval_monomial]
  set u : ℕ → ℝ → ℂ := fun j θ => γ θ ^ j with hu
  set u' : ℕ → ℝ → ℂ := fun j θ => (j:ℂ) * γ θ ^ (j - 1) * γ' θ with hu'
  set v : ℕ → ℝ → ℂ := fun k θ => conj (u k θ) with hv
  set v' : ℕ → ℝ → ℂ := fun k θ => conj (u' k θ) with hv'
  have du : ∀ j θ, HasDerivAt (u j) (u' j θ) θ := fun j θ => (hγ θ).pow j
  have dv : ∀ k θ, HasDerivAt (v k) (v' k θ) θ := fun k θ =>
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (du k θ)
  have cu : ∀ j, Continuous (u j) := fun j => hγc.pow j
  have cu' : ∀ j, Continuous (u' j) := fun j => (continuous_const.mul (hγc.pow _)).mul hc
  have cv : ∀ k, Continuous (v k) := fun k => Complex.continuous_conj.comp (cu k)
  have cv' : ∀ k, Continuous (v' k) := fun k => Complex.continuous_conj.comp (cu' k)
  set J : ℕ → ℕ → ℂ := fun j k => ∫ θ in (-π)..π, u' j θ * v k θ with hJ
  have parts : ∀ j k, ∫ θ in (-π)..π, u j θ * v' k θ = -J j k := by
    intro j k
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
      (u := u j) (v := v k) (u' := u' j) (v' := v' k) (fun θ _ => du j θ) (fun θ _ => dv k θ)
      ((cu' j).intervalIntegrable _ _) ((cv' k).intervalIntegrable _ _)
    have e : u j π * v k π = u j (-π) * v k (-π) := by simp only [hu, hv, hper]
    rw [h, e, sub_self, zero_sub]
  set t : ℕ → ℕ → ℂ := fun j k => a j * conj (a k) * ((j:ℂ) * k / ((j:ℂ) + k)) with ht
  -- the radial integral
  have radial : ∀ θ, ((∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ j ∈ range N, ∑ k ∈ range N, t j k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) := by
    intro θ
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ x : ℝ, ((x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ j ∈ range N, ∑ k ∈ range N,
            (a j * j * γ θ ^ (j - 1) * (conj (a k) * k * conj (γ θ) ^ (k - 1)))
              * ((x:ℂ) * (x:ℂ) ^ (j - 1) * (x:ℂ) ^ (k - 1)) := by
      intro x
      rw [← Complex.normSq_eq_norm_sq, ofReal_mul, ← Complex.mul_conj, hP', map_sum, sum_mul_sum,
        mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow, map_natCast, conj_ofReal, mul_pow]
      ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases h : j = 0 ∨ k = 0
    · rcases h with h | h <;> simp [ht, h]
    · rw [not_or] at h
      have hx : ∀ x : ℝ, (x:ℂ) * (x:ℂ) ^ (j - 1) * (x:ℂ) ^ (k - 1) = ((x ^ (j + k - 1) : ℝ) : ℂ) := by
        intro x
        push_cast
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      simp only [hx]
      rw [intervalIntegral.integral_ofReal, integral_pow]
      have h1 : j + k - 1 + 1 = j + k := by omega
      have h2 : ((j + k - 1 : ℕ) : ℝ) + 1 = (j:ℝ) + k := by exact_mod_cast h1
      rw [h1, h2, one_pow, zero_pow (by omega), sub_zero, ht]
      push_cast
      ring
  -- one pair of exponents
  have pair : ∀ j k : ℕ, ∀ θ,
      t j k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1)) * (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
        = a j * conj (a k) / ((j:ℂ) + k) / (2 * I)
            * ((k:ℂ) * (u' j θ * v k θ) - (j:ℂ) * (u j θ * v' k θ)) := by
    intro j k θ
    have him : (((conj (γ θ) * γ' θ).im : ℝ) : ℂ)
        = (conj (γ θ) * γ' θ - γ θ * conj (γ' θ)) / (2 * I) := by
      rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_conj]
    have key : (j:ℂ) * k * (γ θ ^ (j - 1) * conj (γ θ) ^ (k - 1))
          * (conj (γ θ) * γ' θ - γ θ * conj (γ' θ))
        = (k:ℂ) * (u' j θ * v k θ) - (j:ℂ) * (u j θ * v' k θ) := by
      simp only [hu, hu', hv, hv', map_mul, map_pow, map_natCast]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · simp [hj]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [him, ← key, ht]
    ring
  have sumint : ∀ j k : ℕ, ∫ θ in (-π)..π, a j * conj (a k) / ((j:ℂ) + k) / (2 * I)
        * ((k:ℂ) * (u' j θ * v k θ) - (j:ℂ) * (u j θ * v' k θ))
      = a j * conj (a k) * J j k / (2 * I) := by
    intro j k
    have c1 : Continuous fun θ => (k:ℂ) * (u' j θ * v k θ) := continuous_const.mul ((cu' j).mul (cv k))
    have c2 : Continuous fun θ => (j:ℂ) * (u j θ * v' k θ) := continuous_const.mul ((cu j).mul (cv' k))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, parts]
    change a j * conj (a k) / ((j:ℂ) + k) / (2 * I) * ((k:ℂ) * J j k - (j:ℂ) * -J j k) = _
    by_cases h : j + k = 0
    · have hj : j = 0 := by omega
      have hJ0 : J j k = 0 := by simp [hJ, hu', hj]
      rw [hJ0]
      ring
    · have hne : (j:ℂ) + k ≠ 0 := by exact_mod_cast h
      field_simp
      ring
  have lhs : ((∫ θ in (-π)..π, (∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2)
        * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
      = ∑ j ∈ range N, ∑ k ∈ range N, a j * conj (a k) * J j k / (2 * I) := by
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ θ, (((∫ x in (0:ℝ)..1, x * ‖P.derivative.eval ((x:ℂ) * γ θ)‖ ^ 2)
          * (conj (γ θ) * γ' θ).im : ℝ) : ℂ)
        = ∑ j ∈ range N, ∑ k ∈ range N, a j * conj (a k) / ((j:ℂ) + k) / (2 * I)
            * ((k:ℂ) * (u' j θ * v k θ) - (j:ℂ) * (u j θ * v' k θ)) := by
      intro θ
      rw [ofReal_mul, radial, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun k _ => pair j k θ
    simp only [e]
    have cont : ∀ j k : ℕ, Continuous fun θ => a j * conj (a k) / ((j:ℂ) + k) / (2 * I)
        * ((k:ℂ) * (u' j θ * v k θ) - (j:ℂ) * (u j θ * v' k θ)) := fun j k =>
      continuous_const.mul ((continuous_const.mul ((cu' j).mul (cv k))).sub
        (continuous_const.mul ((cu j).mul (cv' k))))
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ fun k _ => cont j k).intervalIntegrable _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ => (cont j k).intervalIntegrable _ _)]
    exact sum_congr rfl fun k _ => sumint j k
  have rhs : ∫ θ in (-π)..π, (P.derivative.eval (γ θ) * γ' θ) * conj (P.eval (γ θ))
      = ∑ j ∈ range N, ∑ k ∈ range N, a j * conj (a k) * J j k := by
    have e : ∀ θ, (P.derivative.eval (γ θ) * γ' θ) * conj (P.eval (γ θ))
        = ∑ j ∈ range N, ∑ k ∈ range N, a j * conj (a k) * (u' j θ * v k θ) := by
      intro θ
      rw [hP', hP, map_sum, sum_mul, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [hu, hu', hv, map_mul, map_pow]
      ring
    simp only [e]
    have cont : ∀ j k : ℕ, Continuous fun θ => a j * conj (a k) * (u' j θ * v k θ) := fun j k =>
      continuous_const.mul ((cu' j).mul (cv k))
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ fun k _ => cont j k).intervalIntegrable _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ => (cont j k).intervalIntegrable _ _)]
    exact sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul]
  rw [lhs, rhs, sum_div]
  exact sum_congr rfl fun j _ => by rw [sum_div]

end Springer
