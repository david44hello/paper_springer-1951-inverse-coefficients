/-
The maps of the part of the even-order theorem for `m ≥ 3` are starlike.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.Basic

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Complex
namespace Springer

private theorem inner_pos (X Y : ℂ) (h : ‖X - Y‖ < ‖X + Y‖) : 0 < X.re * Y.re + X.im * Y.im := by
  have h2 := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply] at h2
  simp only [sub_re, sub_im, add_re, add_im] at h2
  linarith

/-- For `m ≥ 1` the map `z + (1 - 1/m) / z + (1 / (2m)) / z^2` satisfies `Re (z g'(z) / g(z)) > 0` outside the
unit disk, the analytic condition for starlikeness. -/
theorem trinomialMap_starlike {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ exterior) :
    0 < (z * deriv (trinomialMap m) z / trinomialMap m z).re := by
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz1)
  set a : ℝ := 1 - 1/(m:ℝ) with ha
  set b : ℝ := 1/(2*(m:ℝ)) with hb
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, div_le_one (by positivity)]; exact hmr
  have hb0 : 0 ≤ b := by positivity
  have hab : a + 2*b = 1 := by rw [ha, hb]; field_simp; ring
  have hmap : trinomialMap m = fun y => y + (a:ℂ)/y + (b:ℂ)/y^2 := by
    funext y
    rw [trinomialMap, ha, hb]
    push_cast
    ring
  have hd : HasDerivAt (fun y : ℂ => y + (a:ℂ)/y + (b:ℂ)/y^2) (1 - (a:ℂ)/z^2 - 2*(b:ℂ)/z^3) z := by
    have h1 : HasDerivAt (fun y : ℂ => (a:ℂ)/y) (-(a:ℂ)/z^2) z := by
      have h := (hasDerivAt_const z (a:ℂ)).div (hasDerivAt_id z) hz0
      refine h.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun y : ℂ => (b:ℂ)/y^2) (-(2*(b:ℂ))/z^3) z := by
      have h := (hasDerivAt_const z (b:ℂ)).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz0)
      refine h.congr_deriv ?_
      field_simp
      push_cast
      ring
    have h := ((hasDerivAt_id z).add h1).add h2
    refine h.congr_deriv ?_
    ring
  set w : ℂ := z⁻¹ with hw
  set r : ℝ := ‖w‖ with hr
  have hr1 : r < 1 := by rw [hr, hw, norm_inv]; exact inv_lt_one_of_one_lt₀ hz1
  have hr0 : 0 ≤ r := norm_nonneg _
  set N : ℂ := 1 - (a:ℂ)*w^2 - 2*(b:ℂ)*w^3 with hN
  set D : ℂ := 1 + (a:ℂ)*w^2 + (b:ℂ)*w^3 with hD
  have na : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
  have nb : ‖(b:ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb0]
  have key : ‖N - D‖ < ‖N + D‖ := by
    have h1 : ‖N - D‖ ≤ 2*a*r^2 + 3*b*r^3 := by
      have e : N - D = -(2*(a:ℂ)*w^2 + 3*(b:ℂ)*w^3) := by rw [hN, hD]; ring
      rw [e, norm_neg]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, norm_pow, na, nb, RCLike.norm_ofNat, ← hr]
    have h2 : 2 - b*r^3 ≤ ‖N + D‖ := by
      have e : N + D = 2 - (b:ℂ)*w^3 := by rw [hN, hD]; ring
      have h := norm_sub_norm_le (2:ℂ) ((b:ℂ)*w^3)
      rw [norm_mul, norm_pow, nb, ← hr, RCLike.norm_ofNat] at h
      rwa [e]
    have h3 : a*r^2 + 2*b*r^3 < 1 := by
      have p2 : r^2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
      have p3 : r^3 < 1 := pow_lt_one₀ hr0 hr1 three_ne_zero
      rcases ha0.lt_or_eq with h | h
      · have := mul_lt_mul_of_pos_left p2 h
        have := mul_le_mul_of_nonneg_left p3.le (by linarith : 0 ≤ 2*b)
        linarith
      · have hb' : 0 < 2*b := by linarith
        have := mul_lt_mul_of_pos_left p3 hb'
        rw [← h]
        linarith
    linarith
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, sub_zero, add_zero] at key
    exact lt_irrefl _ key
  have hval : z * deriv (trinomialMap m) z / trinomialMap m z = N / D := by
    have hv : trinomialMap m z = z * D := by
      rw [hmap, hD, hw]
      field_simp
    have hdv : z * deriv (trinomialMap m) z = z * N := by
      rw [hmap, hd.deriv, hN, hw]
      simp only [inv_pow, div_eq_mul_inv]
    rw [hdv, hv, mul_div_mul_left _ _ hz0]
  rw [hval, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.mpr hD0)
  exact inner_pos N D key

end Springer
