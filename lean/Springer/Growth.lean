/-
The largest modulus of the odd inverse coefficients and its growth.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.LoewnerTwins
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Complex Asymptotics Real
open scoped Topology Nat
namespace Springer

/-- The maximum of `|B_(2m+1)|` over the class is the `m`th Catalan number. -/
theorem isGreatest_odd_inverseCoeff (m : ℕ) :
    IsGreatest {x : ℝ | ∃ g : ℂ → ℂ, Sigma g ∧ x = ‖inverseCoeff g (2*m+1)‖} (catalan m : ℝ) := by
  constructor
  · have hb : ‖(1:ℂ)‖ ≤ 1 := by simp
    exact ⟨slitMap 1, slit_sigma hb, (slit_odd_attains (by simp : ‖(1:ℂ)‖=1) m).symm⟩
  · rintro x ⟨g, hg, rfl⟩
    exact (odd_theorem hg).1 m

private theorem centralBinom_isEquivalent :
    (fun m : ℕ => (m.centralBinom : ℝ)) ~[atTop] fun m : ℕ => 4^m / √(π*m) := by
  have htwo : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id_eq]; omega) tendsto_id
  have h2 := Stirling.factorial_isEquivalent_stirling.comp_tendsto htwo
  have h3 := h2.div (Stirling.factorial_isEquivalent_stirling.pow 2)
  refine (h3.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun m => ?_
    simp only [Pi.div_apply, Function.comp_apply, Pi.pow_apply]
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℝ (by omega : m ≤ 2*m),
      show 2*m-m = m by omega, sq]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    simp only [Pi.div_apply, Function.comp_apply, Pi.pow_apply]
    have e1 : √(2*((2*m : ℕ):ℝ)*π) = 2*√(π*m) := by
      rw [show 2*((2*m : ℕ):ℝ)*π = 2^2*(π*m) by push_cast; ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have e2 : √(2*(m:ℝ)*π)^2 = 2*(π*m) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have e3 : (((2*m : ℕ):ℝ)/Real.exp 1)^(2*m) = 4^m * (((m:ℝ)/Real.exp 1)^m)^2 := by
      rw [show (((2*m : ℕ):ℝ)/Real.exp 1) = 2*((m:ℝ)/Real.exp 1) by push_cast; ring, mul_pow,
        pow_mul (2:ℝ), ← pow_mul ((m:ℝ)/Real.exp 1) m 2, mul_comm m 2]
      norm_num
    rw [e1, e3, mul_pow, e2]
    have hs : √(π*m)^2 = π*m := Real.sq_sqrt (by positivity)
    have hs0 : √(π*m) ≠ 0 := by positivity
    have hp : ((m:ℝ)/Real.exp 1)^m ≠ 0 := by positivity
    field_simp
    rw [hs]

/-- `(2N-2)! / (N! (N-1)!)` is asymptotic to `2^(2N-2) / √(π N^3)`; here `N = m + 1`. -/
theorem catalan_isEquivalent :
    (fun m : ℕ => (catalan m : ℝ)) ~[atTop] fun m : ℕ => 4^m / √(π*((m:ℝ)+1)^3) := by
  have h1 : (fun m : ℕ => (catalan m : ℝ)) ~[atTop] fun m : ℕ => 4^m / √(π*m) / ((m:ℝ)+1) := by
    have h := centralBinom_isEquivalent.div (IsEquivalent.refl (u := fun m : ℕ => (m:ℝ)+1) (l := atTop))
    refine h.congr_left (Eventually.of_forall fun m => ?_)
    have e : ((m:ℝ)+1) * (catalan m : ℝ) = (m.centralBinom : ℝ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom m
    have hne : (m:ℝ)+1 ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [← e]
    field_simp
  refine h1.trans (isEquivalent_of_tendsto_one ?_)
  have hlim : Tendsto (fun m : ℕ => √(1 + 1/(m:ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h
    simpa using h.sqrt
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have e1 : √(π*((m:ℝ)+1)^3) = ((m:ℝ)+1) * √(π*((m:ℝ)+1)) := by
    rw [show π*((m:ℝ)+1)^3 = ((m:ℝ)+1)^2*(π*((m:ℝ)+1)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have e2 : √(1 + 1/(m:ℝ)) = √(π*((m:ℝ)+1)) / √(π*m) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  simp only [Pi.div_apply]
  rw [e1, e2]
  have h3 : √(π*(m:ℝ)) ≠ 0 := by positivity
  have h4 : √(π*((m:ℝ)+1)) ≠ 0 := by positivity
  have h5 : (4:ℝ)^m ≠ 0 := by positivity
  field_simp

private theorem catalan_ratio_tendsto :
    Tendsto (fun m : ℕ => (catalan m : ℝ) / (4^m / √(π*((m:ℝ)+1)^3))) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one ?_).mp catalan_isEquivalent
  · exact h
  · exact Eventually.of_forall fun m => by positivity

/-- Every constant below one is exceeded at all large odd orders, and every constant above one is not: the constant
in the lower bound for the odd inverse coefficients cannot be improved. -/
theorem odd_inverseCoeff_growth {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ m : ℕ in atTop,
      (∃ g : ℂ → ℂ, Sigma g ∧ (1-ε) * (4^m / √(π*((m:ℝ)+1)^3)) < ‖inverseCoeff g (2*m+1)‖) ∧
      (∀ g : ℂ → ℂ, Sigma g → ‖inverseCoeff g (2*m+1)‖ < (1+ε) * (4^m / √(π*((m:ℝ)+1)^3))) := by
  have h := catalan_ratio_tendsto.eventually (Ioo_mem_nhds (show 1-ε < 1 by linarith) (show 1 < 1+ε by linarith))
  filter_upwards [h] with m hm
  have hpos : (0:ℝ) < 4^m / √(π*((m:ℝ)+1)^3) := by positivity
  have hlo : (1-ε) * (4^m / √(π*((m:ℝ)+1)^3)) < (catalan m : ℝ) := (lt_div_iff₀ hpos).mp hm.1
  have hhi : (catalan m : ℝ) < (1+ε) * (4^m / √(π*((m:ℝ)+1)^3)) := (div_lt_iff₀ hpos).mp hm.2
  constructor
  · obtain ⟨g, hg, e⟩ := (isGreatest_odd_inverseCoeff m).1
    exact ⟨g, hg, e ▸ hlo⟩
  · intro g hg
    exact lt_of_le_of_lt ((isGreatest_odd_inverseCoeff m).2 ⟨g, hg, rfl⟩) hhi

/-- The case `N = 10`: the maximum is `4862`, the asymptotic expression is about `4677`, and `e` times it is about
`12713`. -/
theorem growth_at_ten :
    catalan 9 = 4862 ∧ |(4:ℝ)^9 / √(π*((9:ℕ)+1)^3) - 4677| < 1 ∧
      |Real.exp 1 * ((4:ℝ)^9 / √(π*((9:ℕ)+1)^3)) - 12713| < 1 := by
  have hcat : catalan 9 = 4862 := by
    have h := succ_mul_catalan_eq_centralBinom 9
    have hc : Nat.centralBinom 9 = 48620 := by decide
    omega
  set x := (4:ℝ)^9 / √(π*((9:ℕ)+1)^3) with hx
  have hrad : π*(((9:ℕ):ℝ)+1)^3 = π*1000 := by norm_num
  have hlo : 560498/10000 < √(π*1000) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d6]
  have hhi : √(π*1000) < 560500/10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d6]
  have hs0 : (0:ℝ) < √(π*1000) := lt_trans (by norm_num) hlo
  have hx1 : 46769/10 < x := by
    rw [hx, hrad, lt_div_iff₀ hs0, show (4:ℝ)^9 = 262144 by norm_num]; linarith
  have hx2 : x < 46771/10 := by
    rw [hx, hrad, div_lt_iff₀ hs0, show (4:ℝ)^9 = 262144 by norm_num]; linarith
  refine ⟨hcat, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · have e1 := Real.exp_one_gt_d9
    have e2 := Real.exp_one_lt_d9
    have h1 : 2.7182818 * (46769/10) < Real.exp 1 * x :=
      mul_lt_mul'' (lt_trans (by norm_num) e1) hx1 (by norm_num) (by norm_num)
    have h2 : Real.exp 1 * x < 2.7182819 * (46771/10) :=
      mul_lt_mul'' (lt_trans e2 (by norm_num)) hx2 (Real.exp_pos 1).le (lt_trans (by norm_num) hx1).le
    rw [abs_lt]
    constructor
    · have : (12712:ℝ) < 2.7182818 * (46769/10) := by norm_num
      linarith
    · have : (2.7182819:ℝ) * (46771/10) < 12714 := by norm_num
      linarith

end Springer
