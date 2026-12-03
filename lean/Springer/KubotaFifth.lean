/-
Kubota's sharp bound `b_5 ≤ 1/3 + 4/507` for the fifth coefficient of a map of the class with real
coefficients. The proof uses the cubic-plus-linear Grunsky inequality when `b_1 ≥ 0` and an
odd-Laurent area inequality at a conjugate pair of omitted boundary values of dilations when `b_1 < 0`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.KubotaFifthArea
public import Springer.SchoberFifth
public import Springer.Dilation
public import Springer.CoefficientBounds

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex MeasureTheory Metric Finset Polynomial
open scoped Real Topology Polynomial ComplexConjugate
namespace Springer

variable {g : ℂ → ℂ}

/-! ### Case `b_1 ≥ 0` from the cubic-plus-linear Grunsky inequality -/

private theorem kubota_fifth_nonneg (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0)
    (hb1 : 0 ≤ (forwardCoeff g 1).re) :
    (forwardCoeff g 5).re ≤ 1 / 3 + 4 / 507 := by
  set b1 := (forwardCoeff g 1).re
  set b2 := (forwardCoeff g 2).re
  set b3 := (forwardCoeff g 3).re
  set b5 := (forwardCoeff g 5).re
  have hre (n : ℕ) : forwardCoeff g n = ((forwardCoeff g n).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hreal n]
  have G := grunsky_one_three hg (((-(b1 / 2) : ℝ) : ℂ))
  have hnorm : ‖((-(b1 / 2) : ℝ) : ℂ)‖ ^ 2 = b1 ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hval : forwardCoeff g 5 + forwardCoeff g 1 * forwardCoeff g 3 + forwardCoeff g 2 ^ 2
        + forwardCoeff g 1 ^ 3 / 3 + 2 * ((-(b1 / 2) : ℝ) : ℂ) * forwardCoeff g 3
        + ((-(b1 / 2) : ℝ) : ℂ) ^ 2 * forwardCoeff g 1
      = ((b5 + b2 ^ 2 + 7 * b1 ^ 3 / 12 : ℝ) : ℂ) := by
    rw [hre 1, hre 2, hre 3, hre 5]
    push_cast
    ring
  rw [hval, hnorm] at G
  have hle : b5 + b2 ^ 2 + 7 * b1 ^ 3 / 12 ≤ 1 / 3 + b1 ^ 2 / 4 := by
    have h1 : b5 + b2 ^ 2 + 7 * b1 ^ 3 / 12 ≤ ‖((b5 + b2 ^ 2 + 7 * b1 ^ 3 / 12 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    exact h1.trans G
  have hgap : (1 / 3 + 4 / 507) - (1 / 3 + b1 ^ 2 / 4 - 7 * b1 ^ 3 / 12 - b2 ^ 2)
      = b2 ^ 2 + (b1 - 2 / 7) ^ 2 * (7 * b1 + 1) / 12 + (4 / 507 - 1 / 147) := by ring
  have hpos : 0 ≤ b2 ^ 2 + (b1 - 2 / 7) ^ 2 * (7 * b1 + 1) / 12 + (4 / 507 - 1 / 147) := by
    have h7 : 0 ≤ 7 * b1 + 1 := by linarith
    have hsq : 0 ≤ (b1 - 2 / 7) ^ 2 * (7 * b1 + 1) / 12 := by positivity
    linarith [sq_nonneg b2]
  linarith

/-! ### Conjugate-pair omitted-value inequality -/

private theorem kubota_fifth_omitted (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0)
    {u v : ℝ} (hv : 0 < v)
    (hpos : ∀ z ∈ exterior, g z ≠ (u : ℂ) + (v : ℂ) * I)
    (hneg : ∀ z ∈ exterior, g z ≠ (u : ℂ) - (v : ℂ) * I) :
    let t := -(forwardCoeff g 1).re
    (forwardCoeff g 5).re ≤ 1 / 3 + t ^ 2 / 4 - 13 * t ^ 3 / 24 + (3 * t - v ^ 2) ^ 3 / 24
      - (forwardCoeff g 2).re ^ 2 - u ^ 2 * v ^ 2 * (3 * t - v ^ 2 + u ^ 2) / 2 := by
  intro t
  have h0m : (0 : ℂ) ∈ disc := by simp [disc]
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hre (n : ℕ) : forwardCoeff g n = ((forwardCoeff g n).re : ℂ) :=
    Complex.ext (by simp) (by simp [hreal n])
  set b1r := (forwardCoeff g 1).re
  set b2r := (forwardCoeff g 2).re
  set b3r := (forwardCoeff g 3).re
  set b4r := (forwardCoeff g 4).re
  set b5r := (forwardCoeff g 5).re
  set b1 : ℂ := forwardCoeff g 1
  set b2 : ℂ := forwardCoeff g 2
  set b3 : ℂ := forwardCoeff g 3
  set b4 : ℂ := forwardCoeff g 4
  set b5 : ℂ := forwardCoeff g 5
  set A := profile g with hA
  have hAa : AnalyticOnNhd ℂ A disc := hg.regular
  have hA0 : AnalyticAt ℂ A 0 := hAa 0 h0m
  -- q(t) = (A(t) - u*t)^2 + v^2*t^2 never vanishes on disc
  set q : ℂ → ℂ := fun s => (A s - (u : ℂ) * s) ^ 2 + (v : ℂ) ^ 2 * s ^ 2 with hq
  have hqa : AnalyticOnNhd ℂ q disc := fun s hs =>
    (((hAa s hs).sub (analyticAt_const.mul analyticAt_id)).pow 2).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hq0 : q 0 = 1 := by simp [hq, hA]
  have hqne : ∀ s ∈ disc, q s ≠ 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0, hq0]; exact one_ne_zero
    have hz : s⁻¹ ∈ exterior := by
      change 1 < ‖s⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hs0)]
      simpa [disc] using hs
    have hfac : q s = s ^ 2 * ((g s⁻¹ - ((u : ℂ) + (v : ℂ) * I)) * (g s⁻¹ - ((u : ℂ) - (v : ℂ) * I))) := by
      simp only [hq, hA, profile_of_ne hs0]
      have hI : I ^ 2 = -1 := I_sq
      ring_nf
      rw [hI]
      ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hs0)
      (mul_ne_zero (sub_ne_zero.mpr (hpos _ hz)) (sub_ne_zero.mpr (hneg _ hz)))
  obtain ⟨σ, hσa, hσ0, hσsq⟩ := analytic_sqrt_disc hqa hqne hq0
  have hσ0a : AnalyticAt ℂ σ 0 := hσa 0 h0m
  -- Build shifted univalent map U(z) = ((g(z) - u) + z * σ(1/z)) / 2
  set U : ℂ → ℂ := fun z => ((g z - (u : ℂ)) + z * σ z⁻¹) / 2 with hUdef
  set E : ℂ → ℂ := fun s => (outerRemainder g s - (u : ℂ) + dslope σ 0 s) / 2 with hEdef
  have hinv_disc : ∀ z ∈ exterior, z⁻¹ ∈ disc := fun z hz =>
    mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have hzne : ∀ z ∈ exterior, z ≠ 0 := fun z hz => norm_pos_iff.mp (zero_lt_one.trans hz)
  have hsq_ext : ∀ z ∈ exterior, (z * σ z⁻¹) ^ 2 = (g z - (u : ℂ)) ^ 2 + (v : ℂ) ^ 2 := by
    intro z hz
    have h1 := hσsq z⁻¹ (hinv_disc z hz)
    have hz0 := hzne z hz
    have hi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    simp only [hq, hA, profile_of_ne hi0, inv_inv] at h1
    calc (z * σ z⁻¹) ^ 2 = z ^ 2 * σ z⁻¹ ^ 2 := by ring
      _ = z ^ 2 * ((z⁻¹ * g z - (u : ℂ) * z⁻¹) ^ 2 + (v : ℂ) ^ 2 * (z⁻¹) ^ 2) := by rw [h1]
      _ = (g z - (u : ℂ)) ^ 2 + (v : ℂ) ^ 2 := by field_simp [hz0]
  have hUprod : ∀ z ∈ exterior, U z * ((z * σ z⁻¹ - (g z - (u : ℂ))) / 2) = (v : ℂ) ^ 2 / 4 := by
    intro z hz
    simp only [hUdef]
    linear_combination (1 / 4 : ℂ) * hsq_ext z hz
  have hUne : ∀ z ∈ exterior, U z ≠ 0 := by
    intro z hz h0
    have h1 := hUprod z hz
    rw [h0, zero_mul] at h1
    exact div_ne_zero (pow_ne_zero 2 hvc) (by norm_num) h1.symm
  have hUsub : ∀ z ∈ exterior, U z - ((v : ℂ) ^ 2 / 4) / U z = g z - (u : ℂ) := by
    intro z hz
    have h1 := hUprod z hz
    have hne := hUne z hz
    have hdiv : ((v : ℂ) ^ 2 / 4) / U z = (z * σ z⁻¹ - (g z - (u : ℂ))) / 2 := by
      rw [div_eq_iff hne]; linear_combination h1.symm
    rw [hdiv, hUdef]; ring
  have hUadd : ∀ z ∈ exterior, U z + ((v : ℂ) ^ 2 / 4) / U z = z * σ z⁻¹ := by
    intro z hz
    have h1 := hUprod z hz
    have hne := hUne z hz
    have hdiv : ((v : ℂ) ^ 2 / 4) / U z = (z * σ z⁻¹ - (g z - (u : ℂ))) / 2 := by
      rw [div_eq_iff hne]; linear_combination h1.symm
    rw [hdiv, hUdef]; ring
  have hUsh : KubotaFifthArea.ShiftedUnivalent U E v := by
    refine ⟨hv, ?_, ?_, ?_, ?_, hUne, ?_⟩
    · intro z hz
      exact (((hg.analytic z hz).sub analyticAt_const).add
        (analyticAt_id.mul ((hσa _ (hinv_disc z hz)).comp (analyticAt_id.inv (hzne z hz))))).div_const
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hUsub z₁ hz₁
      have h2 := hUsub z₂ hz₂
      rw [heq] at h1
      have hg_eq : g z₁ = g z₂ := by linear_combination h2 - h1
      exact hg.univalent hz₁ hz₂ hg_eq
    · have h0d : disc ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0m
      have hdsl : AnalyticOnNhd ℂ (dslope σ 0) disc :=
        ((Complex.differentiableOn_dslope h0d).mpr hσa.differentiableOn).analyticOnNhd isOpen_ball
      intro s hs
      exact (((outerRemainder_analytic hg s hs).sub analyticAt_const).add (hdsl s hs)).div_const
    · intro z hz
      have hz0 := hzne z hz
      have hi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
      have hds : z * σ z⁻¹ = z + dslope σ 0 z⁻¹ := by
        rw [dslope_of_ne _ hi0, slope_def_field, hσ0, sub_zero]
        field_simp [hz0]; ring
      simp only [hUdef, hEdef]
      rw [outer_eq (g := g) hz, hds]; ring
    · intro z₁ hz₁ z₂ hz₂ hprod
      have hne1 := hUne z₁ hz₁
      have hne2 := hUne z₂ hz₂
      have hinv1 : -((v : ℂ) ^ 2 / 4) / U z₁ = U z₂ := by
        rw [div_eq_iff hne1]; linear_combination hprod.symm
      have hinv2 : -((v : ℂ) ^ 2 / 4) / U z₂ = U z₁ := by
        rw [div_eq_iff hne2]; linear_combination hprod.symm
      have hg1 := hUsub z₁ hz₁
      have hg2 := hUsub z₂ hz₂
      have hgeq : g z₁ = g z₂ := by
        have e1 : g z₁ - (u : ℂ) = U z₁ + U z₂ := by
          rw [← hinv1, neg_div] at *; linear_combination -hg1
        have e2 : g z₂ - (u : ℂ) = U z₂ + U z₁ := by
          rw [← hinv2, neg_div] at *; linear_combination -hg2
        linear_combination e1 - e2
      have hzeq : z₁ = z₂ := hg.univalent hz₁ hz₂ hgeq
      subst hzeq
      have hzero : z₁ * σ z₁⁻¹ = 0 := by
        have h1 := hUadd z₁ hz₁
        have e : ((v : ℂ) ^ 2 / 4) / U z₁ = -U z₁ := by
          rw [div_eq_iff hne1]; linear_combination -hprod.symm
        rw [e, add_neg_cancel] at h1
        exact h1.symm
      have hsq0 := hsq_ext z₁ hz₁
      rw [hzero, zero_pow two_ne_zero] at hsq0
      have hfac : (g z₁ - ((u : ℂ) + (v : ℂ) * I)) * (g z₁ - ((u : ℂ) - (v : ℂ) * I)) = 0 := by
        have hI : I ^ 2 = -1 := I_sq
        calc (g z₁ - ((u : ℂ) + (v : ℂ) * I)) * (g z₁ - ((u : ℂ) - (v : ℂ) * I))
            = (g z₁ - (u : ℂ)) ^ 2 - (v : ℂ) ^ 2 * I ^ 2 := by ring
          _ = (g z₁ - (u : ℂ)) ^ 2 + (v : ℂ) ^ 2 := by rw [hI]; ring
          _ = 0 := hsq0.symm
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact hpos z₁ hz₁ (sub_eq_zero.mp h1)
      · exact hneg z₁ hz₁ (sub_eq_zero.mp h1)
  -- Parameters of Φ
  set lamr : ℝ := -3 * b1r / 2 with hlamr
  set lam : ℂ := (lamr : ℂ) with hlam
  set μ : ℂ := -3 * b1 + lam + 3 * (u : ℂ) ^ 2 - 3 * (v : ℂ) ^ 2 / 2 with hμ
  set c₁ : ℂ := μ + 3 * (v : ℂ) ^ 2 / 4 with hc₁
  set c₂ : ℂ := 3 * (u : ℂ) with hc₂
  set c₃ : ℂ := 1 with hc₃
  -- Express oddEval v c₁ c₂ c₃ (U z) in terms of σ
  have hPhi_eq : ∀ z ∈ exterior,
      KubotaFifthArea.oddEval v c₁ c₂ c₃ (U z)
        = (z * σ z⁻¹) ^ 3 + 3 * (u : ℂ) * (g z - (u : ℂ)) * (z * σ z⁻¹) + μ * (z * σ z⁻¹) := by
    intro z hz
    rw [KubotaFifthArea.oddEval_explicit v c₁ c₂ c₃ (U z)]
    set X := U z
    set Y := ((v : ℂ) ^ 2 / 4) * (U z)⁻¹
    have hX0 : X ≠ 0 := hUne z hz
    have hXY : X * Y = (v : ℂ) ^ 2 / 4 := by
      simp only [X, Y]; rw [mul_left_comm, mul_inv_cancel₀ hX0, mul_one]
    have hadd : X + Y = z * σ z⁻¹ := by
      simpa only [X, Y, div_eq_mul_inv] using hUadd z hz
    have hsub : X - Y = g z - (u : ℂ) := by
      simpa only [X, Y, div_eq_mul_inv] using hUsub z hz
    rw [← hadd, ← hsub, hc₁, hc₂, hc₃]
    have h1 : X - (-(v : ℂ) ^ 2 / 4) * X⁻¹ = X + Y := by simp only [Y]; ring
    have h2 : X ^ 2 - (-(v : ℂ) ^ 2 / 4) ^ 2 * (X ^ 2)⁻¹ = X ^ 2 - Y ^ 2 := by
      simp only [Y]; rw [mul_pow, inv_pow]; ring
    have h3 : X ^ 3 - (-(v : ℂ) ^ 2 / 4) ^ 3 * (X ^ 3)⁻¹ = X ^ 3 + Y ^ 3 := by
      simp only [Y]; rw [mul_pow, inv_pow]; ring
    rw [h1, h2, h3]
    linear_combination (-3 * (X + Y)) * hXY
  -- Analytic function V(s) = s^3 * Φ(U(1/s)) on disc
  set V : ℂ → ℂ := fun s =>
    σ s ^ 3 + 3 * (u : ℂ) * s * (A s - (u : ℂ) * s) * σ s + μ * s ^ 2 * σ s with hV
  have hVa : AnalyticOnNhd ℂ V disc := fun s hs =>
    (((hσa s hs).pow 3).add
      (((analyticAt_const.mul analyticAt_id).mul ((hAa s hs).sub (analyticAt_const.mul analyticAt_id))).mul
        (hσa s hs))).add ((analyticAt_const.mul (analyticAt_id.pow 2)).mul (hσa s hs))
  have hVrep : ∀ s ∈ disc, s ≠ 0 → s ^ 3 * KubotaFifthArea.oddEval v c₁ c₂ c₃ (U s⁻¹) = V s := by
    intro s hs hs0
    have hz : s⁻¹ ∈ exterior := by
      change 1 < ‖s⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hs0)]
      simpa [disc] using hs
    rw [hPhi_eq s⁻¹ hz, inv_inv]
    simp only [hV, hA, profile_of_ne hs0]
    field_simp [hs0]
  -- Taylor coefficients of A, q, σ, and V up to degree 6
  have A0 : taylorCoeff A 0 = 1 := profile_taylor_zero g
  have A1 : taylorCoeff A 1 = 0 := profile_taylor_one hg
  have A2 : taylorCoeff A 2 = b1 := rfl
  have A3 : taylorCoeff A 3 = b2 := rfl
  have A4 : taylorCoeff A 4 = b3 := rfl
  have A5 : taylorCoeff A 5 = b4 := rfl
  have A6 : taylorCoeff A 6 = b5 := rfl
  set B : ℂ → ℂ := fun s => A s - (u : ℂ) * s with hB
  have hB0a : AnalyticAt ℂ B 0 := hA0.sub (analyticAt_const.mul analyticAt_id)
  have Bc (k : ℕ) : taylorCoeff B k = taylorCoeff A k - (u : ℂ) * (if k = 1 then 1 else 0) := by
    have hlin : AnalyticAt ℂ (fun s : ℂ => (u : ℂ) * s) 0 := analyticAt_const.mul analyticAt_id
    have e : (fun s : ℂ => (u : ℂ) * s) = fun s => (u : ℂ) * s ^ 1 := by funext s; rw [pow_one]
    rw [hB, taylorCoeff_sub hA0 hlin, e, taylorCoeff_const_mul, taylorCoeff_pow]
  have B0 : taylorCoeff B 0 = 1 := by rw [Bc, A0]; simp
  have B1 : taylorCoeff B 1 = -(u : ℂ) := by rw [Bc, A1]; simp
  have B2 : taylorCoeff B 2 = b1 := by rw [Bc, A2]; simp
  have B3 : taylorCoeff B 3 = b2 := by rw [Bc, A3]; simp
  have B4 : taylorCoeff B 4 = b3 := by rw [Bc, A4]; simp
  have B5 : taylorCoeff B 5 = b4 := by rw [Bc, A5]; simp
  have B6 : taylorCoeff B 6 = b5 := by rw [Bc, A6]; simp
  have qc (k : ℕ) : taylorCoeff q k =
      (∑ i ∈ range (k + 1), taylorCoeff B i * taylorCoeff B (k - i))
      + (v : ℂ) ^ 2 * (if k = 2 then 1 else 0) := by
    have hBB : AnalyticAt ℂ (fun s => B s * B s) 0 := hB0a.mul hB0a
    have hvv : AnalyticAt ℂ (fun s : ℂ => (v : ℂ) ^ 2 * s ^ 2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
    have e : q = fun s => B s * B s + (v : ℂ) ^ 2 * s ^ 2 := by funext s; simp [hq, hB, pow_two]
    rw [e, taylorCoeff_add hBB hvv, taylorCoeff_mul hB0a hB0a, taylorCoeff_const_mul, taylorCoeff_pow]
  have q0c : taylorCoeff q 0 = 1 := by rw [qc]; simp [B0]
  have q1c : taylorCoeff q 1 = -2 * (u : ℂ) := by rw [qc]; simp [sum_range_succ, B0, B1]; ring
  have q2c : taylorCoeff q 2 = 2 * b1 + (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by
    rw [qc]; simp [sum_range_succ, B0, B1, B2]; ring
  have q3c : taylorCoeff q 3 = -2 * b1 * (u : ℂ) + 2 * b2 := by
    rw [qc]; simp [sum_range_succ, B0, B1, B2, B3]; ring
  have q4c : taylorCoeff q 4 = b1 ^ 2 - 2 * b2 * (u : ℂ) + 2 * b3 := by
    rw [qc]; simp [sum_range_succ, B0, B1, B2, B3, B4]; ring
  have q5c : taylorCoeff q 5 = 2 * b1 * b2 - 2 * b3 * (u : ℂ) + 2 * b4 := by
    rw [qc]; simp [sum_range_succ, B0, B1, B2, B3, B4, B5]; ring
  have q6c : taylorCoeff q 6 = 2 * b1 * b3 + b2 ^ 2 - 2 * b4 * (u : ℂ) + 2 * b5 := by
    rw [qc]; simp [sum_range_succ, B0, B1, B2, B3, B4, B5, B6]; ring
  have sqc (k : ℕ) : ∑ i ∈ range (k + 1), taylorCoeff σ i * taylorCoeff σ (k - i) = taylorCoeff q k := by
    rw [← taylorCoeff_mul hσ0a hσ0a]
    refine taylorCoeff_congr ?_ k
    filter_upwards [isOpen_ball.mem_nhds h0m] with s hs
    rw [← hσsq s hs, sq]
  have s0c : taylorCoeff σ 0 = 1 := by rw [taylorCoeff_zero, hσ0]
  have s1c : taylorCoeff σ 1 = -(u : ℂ) := by
    have e := sqc 1; simp [sum_range_succ, s0c, q1c] at e; linear_combination (1 / 2 : ℂ) * e
  have s2c : taylorCoeff σ 2 = b1 + (v : ℂ) ^ 2 / 2 := by
    have e := sqc 2; simp [sum_range_succ, s0c, s1c, q2c] at e; linear_combination (1 / 2 : ℂ) * e
  have s3c : taylorCoeff σ 3 = b2 + (u : ℂ) * (v : ℂ) ^ 2 / 2 := by
    have e := sqc 3; simp [sum_range_succ, s0c, s1c, s2c, q3c] at e; linear_combination (1 / 2 : ℂ) * e
  have s4c : taylorCoeff σ 4 = -b1 * (v : ℂ) ^ 2 / 2 + b3 + (u : ℂ) ^ 2 * (v : ℂ) ^ 2 / 2 - (v : ℂ) ^ 4 / 8 := by
    have e := sqc 4; simp [sum_range_succ, s0c, s1c, s2c, s3c, q4c] at e; linear_combination (1 / 2 : ℂ) * e
  have s5c : taylorCoeff σ 5 = -b1 * (u : ℂ) * (v : ℂ) ^ 2 - b2 * (v : ℂ) ^ 2 / 2 + b4
      + (u : ℂ) ^ 3 * (v : ℂ) ^ 2 / 2 - 3 * (u : ℂ) * (v : ℂ) ^ 4 / 8 := by
    have e := sqc 5; simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, q5c] at e; linear_combination (1 / 2 : ℂ) * e
  have s6c : taylorCoeff σ 6 = b1 ^ 2 * (v : ℂ) ^ 2 / 2 - 3 * b1 * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 / 2
      + 3 * b1 * (v : ℂ) ^ 4 / 8 - b2 * (u : ℂ) * (v : ℂ) ^ 2 - b3 * (v : ℂ) ^ 2 / 2 + b5
      + (u : ℂ) ^ 4 * (v : ℂ) ^ 2 / 2 - 3 * (u : ℂ) ^ 2 * (v : ℂ) ^ 4 / 4 + (v : ℂ) ^ 6 / 16 := by
    have e := sqc 6; simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, s5c, q6c] at e
    linear_combination (1 / 2 : ℂ) * e
  -- Compute Taylor coefficients of V(s) = σ(s)*q(s) + 3u*s*(B(s)*σ(s)) + μ*s^2*σ(s)
  have hV_alt : V =ᶠ[𝓝 0] fun s => σ s * q s + 3 * (u : ℂ) * (s ^ 1 * (B s * σ s)) + μ * (s ^ 2 * σ s) := by
    filter_upwards [isOpen_ball.mem_nhds h0m] with s hs
    simp only [hV, hB, pow_one]
    rw [← hσsq s hs]
    ring
  have hqa0 : AnalyticAt ℂ q 0 := hqa 0 h0m
  have hBσ : AnalyticAt ℂ (fun s => B s * σ s) 0 := hB0a.mul hσ0a
  have Vc (k : ℕ) : taylorCoeff V k =
      (∑ i ∈ range (k + 1), taylorCoeff σ i * taylorCoeff q (k - i))
      + 3 * (u : ℂ) * (if 1 ≤ k then ∑ i ∈ range (k - 1 + 1), taylorCoeff B i * taylorCoeff σ (k - 1 - i) else 0)
      + μ * (if 2 ≤ k then taylorCoeff σ (k - 2) else 0) := by
    rw [taylorCoeff_congr hV_alt]
    have a1 : AnalyticAt ℂ (fun s => σ s * q s) 0 := hσ0a.mul hqa0
    have a2 : AnalyticAt ℂ (fun s => 3 * (u : ℂ) * (s ^ 1 * (B s * σ s))) 0 :=
      analyticAt_const.mul ((analyticAt_id.pow 1).mul hBσ)
    have a12 : AnalyticAt ℂ (fun s => σ s * q s + 3 * (u : ℂ) * (s ^ 1 * (B s * σ s))) 0 := a1.add a2
    have a3 : AnalyticAt ℂ (fun s => μ * (s ^ 2 * σ s)) 0 :=
      analyticAt_const.mul ((analyticAt_id.pow 2).mul hσ0a)
    rw [taylorCoeff_add a12 a3, taylorCoeff_add a1 a2,
      taylorCoeff_mul hσ0a hqa0, taylorCoeff_const_mul, taylorCoeff_shift hBσ,
      taylorCoeff_const_mul, taylorCoeff_shift hσ0a, taylorCoeff_mul hB0a hσ0a]
  have V0c : taylorCoeff V 0 = 1 := by rw [Vc]; simp [s0c, q0c]
  have V1c : taylorCoeff V 1 = 0 := by rw [Vc]; simp [sum_range_succ, s0c, s1c, q0c, q1c, B0]; ring
  have V2c : taylorCoeff V 2 = lam := by
    rw [Vc, hμ]; simp [sum_range_succ, s0c, s1c, s2c, q0c, q1c, q2c, B0, B1]; ring
  set h0 := taylorCoeff V 3 with hh0
  have V4c : taylorCoeff V 4 =
      b1 * lam - 3 * b1 * (v : ℂ) ^ 2 / 2 + 3 * b3 + lam * (v : ℂ) ^ 2 / 2
      + 3 * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 / 2 - 3 * (v : ℂ) ^ 4 / 8 := by
    rw [Vc, hμ]
    simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, q0c, q1c, q2c, q3c, q4c, B0, B1, B2, B3]
    ring
  have V6c : taylorCoeff V 6 =
      b1 ^ 3 + 3 * b1 ^ 2 * (v : ℂ) ^ 2 / 2 + 3 * b1 * b3 - b1 * lam * (v : ℂ) ^ 2 / 2
      - 3 * b1 * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 + 3 * b1 * (v : ℂ) ^ 4 / 4 + 3 * b2 ^ 2 + b3 * lam
      + 3 * b5 + lam * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 / 2 - lam * (v : ℂ) ^ 4 / 8
      + 3 * (u : ℂ) ^ 4 * (v : ℂ) ^ 2 / 2 - 3 * (u : ℂ) ^ 2 * (v : ℂ) ^ 4 / 2 + (v : ℂ) ^ 6 / 8 := by
    rw [Vc, hμ]
    simp [sum_range_succ, s0c, s1c, s2c, s3c, s4c, s5c, s6c,
      q0c, q1c, q2c, q3c, q4c, q5c, q6c, B0, B1, B2, B3, B4, B5]
    ring
  -- Divide V(s) - (1 + lam * s^2 + h0 * s^3) by s^3 to obtain OddLaurentSplit
  set Qp : ℂ[X] := X ^ 3 + C lam * X + C h0 with hQp
  set W : ℂ → ℂ := fun s => V s - (1 + lam * s ^ 2 + h0 * s ^ 3) with hW
  have hWa : AnalyticOnNhd ℂ W disc := fun s hs =>
    (hVa s hs).sub ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))).add
      (analyticAt_const.mul (analyticAt_id.pow 3)))
  have hWc (k : ℕ) : taylorCoeff W k = taylorCoeff V k
      - ((if k = 0 then (1 : ℂ) else 0) + lam * (if k = 2 then 1 else 0) + h0 * (if k = 3 then 1 else 0)) := by
    have hV0a : AnalyticAt ℂ V 0 := hVa 0 h0m
    have a0 : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0 := analyticAt_const
    have a2 : AnalyticAt ℂ (fun s : ℂ => lam * s ^ 2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
    have a02 : AnalyticAt ℂ (fun s : ℂ => 1 + lam * s ^ 2) 0 := a0.add a2
    have a3 : AnalyticAt ℂ (fun s : ℂ => h0 * s ^ 3) 0 := analyticAt_const.mul (analyticAt_id.pow 3)
    have a023 : AnalyticAt ℂ (fun s : ℂ => 1 + lam * s ^ 2 + h0 * s ^ 3) 0 := a02.add a3
    have hone : taylorCoeff (fun _ : ℂ => (1 : ℂ)) k = if k = 0 then 1 else 0 := by
      have := taylorCoeff_pow k 0; simpa only [pow_zero] using this
    rw [hW, taylorCoeff_sub hV0a a023, taylorCoeff_add a02 a3,
      taylorCoeff_add a0 a2, hone, taylorCoeff_const_mul, taylorCoeff_pow,
      taylorCoeff_const_mul, taylorCoeff_pow]
  obtain ⟨H, hHa, hHfac, hHcoef⟩ := divide_pow hWa 3 (fun k hk => by
    rw [hWc]; interval_cases k <;> simp [V0c, V1c, V2c])
  have hH0 : H 0 = 0 := by
    rw [← taylorCoeff_zero H, hHcoef, zero_add, hWc]; simp [hh0]
  have hHsplit : KubotaFifthArea.OddLaurentSplit U v c₁ c₂ c₃ Qp H := by
    refine ⟨hHa, hH0, fun z hz => ?_⟩
    have hz0 := hzne z hz
    have hzi := hinv_disc z hz
    have e1 := hVrep z⁻¹ hzi (inv_ne_zero hz0)
    rw [inv_inv] at e1
    have e2 := hHfac z⁻¹
    simp only [hW] at e2
    simp only [hQp, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have hp : z ^ 3 * (z⁻¹) ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    have hVeq : V z⁻¹ = 1 + lam * (z⁻¹) ^ 2 + h0 * (z⁻¹) ^ 3 + (z⁻¹) ^ 3 * H z⁻¹ := by
      linear_combination e2
    rw [hVeq] at e1
    calc KubotaFifthArea.oddEval v c₁ c₂ c₃ (U z)
        = z ^ 3 * ((z⁻¹) ^ 3 * KubotaFifthArea.oddEval v c₁ c₂ c₃ (U z)) := by
            rw [← mul_assoc, hp, one_mul]
      _ = z ^ 3 * (1 + lam * (z⁻¹) ^ 2 + h0 * (z⁻¹) ^ 3 + (z⁻¹) ^ 3 * H z⁻¹) := by rw [e1]
      _ = z ^ 3 + lam * z + h0 + H z⁻¹ := by field_simp [hz0]
  have hQdeg : Qp.natDegree ≤ 3 := by rw [hQp]; compute_degree!
  have harea := KubotaFifthArea.odd_laurent_area hUsh hHsplit hQdeg (by norm_num) 3
  have q1 : Qp.coeff 1 = lam := by simp [hQp]
  have q2 : Qp.coeff 2 = 0 := by simp [hQp]
  have q3 : Qp.coeff 3 = 1 := by simp [hQp]
  have hH1 : taylorCoeff H 1 = taylorCoeff V 4 := by rw [hHcoef, hWc]; norm_num
  have hH3 : taylorCoeff H 3 = taylorCoeff V 6 := by rw [hHcoef, hWc]; norm_num
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, zero_add, one_mul, q1, q2, q3, norm_zero, norm_one, one_pow, zero_pow two_ne_zero,
    mul_zero, add_zero, hH1, hH3] at harea
  set H1 := taylorCoeff V 4
  set H3 := taylorCoeff V 6
  have hnorm_lam : ‖lam‖ ^ 2 = lamr ^ 2 := by
    rw [hlam, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq1 : 0 ≤ ‖H1 - lam‖ ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ ‖H3 - 1‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ 2 * ‖taylorCoeff H 2‖ ^ 2 := by positivity
  have hexp (z : ℂ) (a : ℝ) : ‖z - (a : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * a * z.re + a ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]; ring
  have he1 := hexp H1 lamr
  have he3 := hexp H3 1
  rw [Complex.ofReal_one] at he3
  have hcomb_le : 3 * H3.re + lamr * H1.re ≤ 3 + lamr ^ 2 := by
    rw [hnorm_lam] at harea
    rw [← hlam] at he1
    linarith
  -- Compute 3 * H3.re + lamr * H1.re explicitly in ℝ
  have hcomb_eq : 3 * H3 + lam * H1 =
      (((9 * b5r + 9 * b2r ^ 2 + 3 * b1r ^ 3 + 9 * b1r ^ 2 * v ^ 2 / 2
          + 9 * b1r * v ^ 4 / 4 - 3 * b1r * lamr * v ^ 2 + b1r * lamr ^ 2
          + 3 * v ^ 6 / 8 - 3 * lamr * v ^ 4 / 4 + lamr ^ 2 * v ^ 2 / 2
          - 9 * b1r * u ^ 2 * v ^ 2 + 3 * lamr * u ^ 2 * v ^ 2
          + 9 * u ^ 4 * v ^ 2 / 2 - 9 * u ^ 2 * v ^ 4 / 2 : ℝ) : ℂ)) := by
    rw [V4c, V6c]
    simp only [b1, b2, b3, b5, hlam, hlamr]
    rw [hre 1, hre 2, hre 3, hre 5]
    push_cast
    ring
  have hcomb_re : 3 * H3.re + lamr * H1.re =
      9 * b5r + 9 * b2r ^ 2 + 3 * b1r ^ 3 + 9 * b1r ^ 2 * v ^ 2 / 2
      + 9 * b1r * v ^ 4 / 4 - 3 * b1r * lamr * v ^ 2 + b1r * lamr ^ 2
      + 3 * v ^ 6 / 8 - 3 * lamr * v ^ 4 / 4 + lamr ^ 2 * v ^ 2 / 2
      - 9 * b1r * u ^ 2 * v ^ 2 + 3 * lamr * u ^ 2 * v ^ 2
      + 9 * u ^ 4 * v ^ 2 / 2 - 9 * u ^ 2 * v ^ 4 / 2 := by
    have h := congrArg Complex.re hcomb_eq
    have h3c : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [Complex.add_re, h3c, re_ofReal_mul, hlam, re_ofReal_mul, ofReal_re] at h
    exact h
  rw [hcomb_re, hlamr] at hcomb_le
  have hid : 1 / 3 + t ^ 2 / 4 - 13 * t ^ 3 / 24 + (3 * t - v ^ 2) ^ 3 / 24
      - b2r ^ 2 - u ^ 2 * v ^ 2 * (3 * t - v ^ 2 + u ^ 2) / 2
      - b5r
      = (3 + (-3 * b1r / 2) ^ 2 - (9 * b5r + 9 * b2r ^ 2 + 3 * b1r ^ 3 + 9 * b1r ^ 2 * v ^ 2 / 2
          + 9 * b1r * v ^ 4 / 4 - 3 * b1r * (-3 * b1r / 2) * v ^ 2 + b1r * (-3 * b1r / 2) ^ 2
          + 3 * v ^ 6 / 8 - 3 * (-3 * b1r / 2) * v ^ 4 / 4 + (-3 * b1r / 2) ^ 2 * v ^ 2 / 2
          - 9 * b1r * u ^ 2 * v ^ 2 + 3 * (-3 * b1r / 2) * u ^ 2 * v ^ 2
          + 9 * u ^ 4 * v ^ 2 / 2 - 9 * u ^ 2 * v ^ 4 / 2)) / 9 := by
    simp only [t, b1r, b2r, b5r]
    ring
  linarith

/-! ### Real symmetry, vertical reach of dilations, and Kubota's 1974 bound -/

private theorem profile_conj_of_real (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0)
    {s : ℂ} (hs : s ∈ disc) : profile g (conj s) = conj (profile g s) := by
  have hsn : ‖s‖ < 1 := by simpa [disc] using hs
  have hcsn : ‖conj s‖ < 1 := by rwa [Complex.norm_conj]
  have hs1 := taylor_hasSum_disc hg.regular hsn
  have hs2 := taylor_hasSum_disc hg.regular hcsn
  have hcoeff_conj : ∀ k : ℕ, conj (taylorCoeff (profile g) k) = taylorCoeff (profile g) k := by
    intro k
    match k with
    | 0 => simp
    | 1 => simp [profile_taylor_one hg]
    | n + 2 =>
      rw [profile_taylor_succ]
      exact Complex.conj_eq_iff_im.mpr (hreal (n + 1))
  have hs3 : HasSum (fun k => taylorCoeff (profile g) k * (conj s) ^ k) (conj (profile g s)) := by
    have hmap := hs1.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    refine hmap.congr_fun fun k => ?_
    simp [map_mul, map_pow, hcoeff_conj k]
  exact hs2.unique hs3

private theorem map_conj_of_real (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0)
    {z : ℂ} (hz : z ∈ exterior) : g (conj z) = conj (g z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hzi : z⁻¹ ∈ disc := mem_disc_of_norm_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  have h1 := profile_conj_of_real hg hreal hzi
  have hci : conj z⁻¹ ≠ 0 := by simp [hz0]
  rw [profile_of_ne hci, profile_of_ne (inv_ne_zero hz0), map_mul, inv_inv, map_inv₀, inv_inv] at h1
  have hcz0 : conj z ≠ 0 := by simp [hz0]
  have h2 : (conj z)⁻¹ * g (conj z) = (conj z)⁻¹ * conj (g z) := by simpa only [map_inv₀] using h1
  exact mul_left_cancel₀ (inv_ne_zero hcz0) h2

private theorem fourier_contour {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F disc) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (m : ℕ) : ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 ρ θ) * exp (-((m : ℂ) * θ * I))
      = 2 * π * (ρ : ℂ) ^ m * taylorCoeff F m := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ disc := closedBall_subset_ball h1
  have hd : DiffContOnCl ℂ F (ball 0 ρ) :=
    ((hF.mono hsub).differentiableOn).diffContOnCl_ball Subset.rfl
  have h := taylorCoeff_contour h0 hd m
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e (θ : ℝ) : contourWeight ρ m θ * F (circleMap 0 ρ θ)
      = (2 * π * (ρ : ℂ) ^ m)⁻¹ * (F (circleMap 0 ρ θ) * exp (-((m : ℂ) * θ * I))) := by
    have hc : circleMap 0 ρ θ = (ρ : ℂ) * exp (θ * I) := by simp [circleMap]
    have hdc : deriv (circleMap 0 ρ) θ = (ρ : ℂ) * exp (θ * I) * I := by rw [deriv_circleMap, hc]
    have hpow : (circleMap 0 ρ θ) ^ (m + 1) = (ρ : ℂ) ^ (m + 1) * exp ((m : ℂ) * θ * I) * exp (θ * I) := by
      rw [hc, mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2; push_cast; ring
    rw [contourWeight, hdc, hpow, exp_neg]
    have h1 := exp_ne_zero (θ * I)
    have h2 := exp_ne_zero ((m : ℂ) * θ * I)
    rw [pow_succ]
    field_simp
  rw [show (∫ θ, contourWeight ρ m θ * F (circleMap 0 ρ θ) ∂angleMeasure)
      = (2 * π * (ρ : ℂ) ^ m)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 ρ θ) * exp (-((m : ℂ) * θ * I)) by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)] at h
  have hne : (2 * π * (ρ : ℂ) ^ m) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) (pow_ne_zero _ hρc)
  rw [h, mul_inv_cancel_left₀ hne]

private theorem subcase_2b_poly {t : ℝ} (ht1 : 1 / 3 ≤ t) (ht2 : t ≤ 1) :
    t ^ 2 / 4 - 13 * t ^ 3 / 24 + (3 * t - (9 / 16) * (1 + t) ^ 2) ^ 3 / 24 ≤ 4 / 507 := by
  set x := t - 1 / 3 with hx
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 2 / 3 := by linarith
  have h8 : 0 ≤ 8 - 3 * x := by linarith
  have hid : 4 / 507 - (t ^ 2 / 4 - 13 * t ^ 3 / 24 + (3 * t - (9 / 16) * (1 + t) ^ 2) ^ 3 / 24)
      = 243 / 32768 * x ^ 6 + 81 / 4096 * x ^ 4 * (8 - 3 * x)
        + 77 / 192 * x ^ 3 + 7 / 24 * x ^ 2 + 1 / 72 * x + 19 / 109512 := by
    rw [hx]; ring
  have hpos : 0 ≤ 243 / 32768 * x ^ 6 + 81 / 4096 * x ^ 4 * (8 - 3 * x)
      + 77 / 192 * x ^ 3 + 7 / 24 * x ^ 2 + 1 / 72 * x + 19 / 109512 := by positivity
  linarith

private theorem kubota_fifth_dilation (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0)
    (hb1 : (forwardCoeff g 1).re < 0) {r : ℝ} (hr : 1 < r) :
    (forwardCoeff (dilateMap g r) 5).re ≤ 1 / 3 + 4 / 507 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set G := dilateMap g r with hGdef
  have hG : Sigma G := hg.dilateMap hr
  have hGreal : ∀ n, (forwardCoeff G n).im = 0 := fun n => by
    rw [hGdef, forwardCoeff_dilateMap g hr n]
    have hrp : ((r : ℂ) ^ (n + 1)) = ((r ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hrp, div_eq_mul_inv, ← ofReal_inv, mul_comm, im_ofReal_mul, hreal n, mul_zero]
  set t := -(forwardCoeff G 1).re with htdef
  have hG1eq : (forwardCoeff G 1).re = (forwardCoeff g 1).re / r ^ 2 := by
    rw [hGdef, forwardCoeff_dilateMap g hr 1]
    have hrp : ((r : ℂ) ^ (1 + 1)) = ((r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hrp, div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul]; ring
  have htpos : 0 < t := by rw [htdef, hG1eq]; exact neg_pos.mpr (div_neg_of_neg_of_pos hb1 (sq_pos_of_pos hr0))
  have htle1 : t ≤ 1 := by
    have ha := area_two_terms hG
    have hn : ‖forwardCoeff G 1‖ ^ 2 = t ^ 2 := by
      have hre : forwardCoeff G 1 = ((-t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [htdef, hGreal 1]
      rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖forwardCoeff G 2‖]
    nlinarith
  -- Boundary curve γ(θ) = G(e^{iθ}) = g(r e^{iθ}) / r
  set γ : ℝ → ℂ := fun θ => G (exp (θ * I)) with hγdef
  have hγ_ext : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ exterior := fun θ => by
    change 1 < ‖(r : ℂ) * exp (θ * I)‖; rwa [norm_circle hr0]
  have hγ_cont : Continuous γ := by
    have h1 : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
    exact (hg.analytic.continuousOn.comp_continuous h1 hγ_ext).div_const (r : ℂ)
  have hγ_conj : ∀ θ : ℝ, γ (-θ) = conj (γ θ) := fun θ => by
    simp only [hγdef, hGdef, dilateMap]
    have h1 : (r : ℂ) * exp (((-θ : ℝ) : ℂ) * I) = conj ((r : ℂ) * exp (θ * I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    rw [h1, map_conj_of_real hg hreal (hγ_ext θ), map_div₀, Complex.conj_ofReal]
  have hγ_omit : ∀ θ : ℝ, ∀ z ∈ exterior, G z ≠ γ θ := by
    intro θ z hz heq
    simp only [hγdef, hGdef, dilateMap] at heq
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hgeq : g ((r : ℂ) * z) = g ((r : ℂ) * exp (θ * I)) := by
      exact div_left_inj' hrc |>.mp heq
    have hrz : (r : ℂ) * z ∈ exterior := by
      change 1 < ‖(r : ℂ) * z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hz1 : 1 < ‖z‖ := hz
      nlinarith
    have hzeq := mul_left_cancel₀ hrc (hg.univalent hrz (hγ_ext θ) hgeq)
    have hn : ‖z‖ = 1 := by rw [hzeq, Complex.norm_exp_ofReal_mul_I]
    have hz1 : 1 < ‖z‖ := hz
    linarith
  have hγ_omit_conj : ∀ θ : ℝ, ∀ z ∈ exterior, G z ≠ conj (γ θ) := fun θ z hz => by
    rw [← hγ_conj θ]; exact hγ_omit (-θ) z hz
  -- Fourier integral: ∫_0^π (γ θ).im * sin θ dθ = (π / 2) * (1 + t)
  have hγ_prof : ∀ θ : ℝ, γ (-θ) = exp (-(θ * I)) * profile g (circleMap 0 r⁻¹ θ) := fun θ => by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hne : circleMap 0 r⁻¹ θ ≠ 0 := by
      simp only [circleMap, zero_add]
      exact mul_ne_zero (by exact_mod_cast (inv_pos.mpr hr0).ne') (exp_ne_zero _)
    have hinv : (circleMap 0 r⁻¹ θ)⁻¹ = (r : ℂ) * exp (-(θ * I)) := by
      simp only [circleMap, zero_add, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.exp_neg]
    rw [profile_of_ne hne, hinv]
    simp only [hγdef, hGdef, dilateMap, circleMap, zero_add, Complex.ofReal_inv]
    push_cast
    rw [neg_mul]
    have he : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc g ((r : ℂ) * exp (-(θ * I))) / (r : ℂ)
        = (exp (-(θ * I)) * exp (θ * I)) * (r : ℂ)⁻¹ * g ((r : ℂ) * exp (-(θ * I))) := by
            rw [he, one_mul, div_eq_inv_mul]
      _ = exp (-(θ * I)) * ((r : ℂ)⁻¹ * exp (θ * I) * g ((r : ℂ) * exp (-(θ * I)))) := by ring
  have hint_full : ∫ θ in (0 : ℝ)..2 * π, 2 * (γ θ).im * Real.sin θ = 2 * π * (1 + t) := by
    have h0 := fourier_contour hg.regular (inv_pos.mpr hr0) (inv_lt_one_of_one_lt₀ hr) 0
    have h2 := fourier_contour hg.regular (inv_pos.mpr hr0) (inv_lt_one_of_one_lt₀ hr) 2
    have hsub : ∫ θ in (0 : ℝ)..2 * π,
        profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))
        = 2 * π * (1 - forwardCoeff G 1) := by
      have hc0 : Continuous fun θ : ℝ => profile g (circleMap 0 r⁻¹ θ) := by
        have hm : ∀ θ : ℝ, circleMap 0 r⁻¹ θ ∈ disc := fun θ =>
          mem_disc_of_norm_lt (by rw [norm_circleMap_zero, abs_of_pos (inv_pos.mpr hr0)]; exact inv_lt_one_of_one_lt₀ hr)
        exact hg.regular.continuousOn.comp_continuous (continuous_circleMap 0 r⁻¹) hm
      have hc2 : Continuous fun θ : ℝ => profile g (circleMap 0 r⁻¹ θ) * exp (-((2 : ℂ) * θ * I)) :=
        hc0.mul (by fun_prop)
      have efun : (fun θ : ℝ => profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I))))
          = fun θ : ℝ => profile g (circleMap 0 r⁻¹ θ) - profile g (circleMap 0 r⁻¹ θ) * exp (-((2 : ℂ) * θ * I)) := by
        funext θ; ring
      rw [efun, intervalIntegral.integral_sub (hc0.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one, pow_zero, profile_taylor_zero] at h0
      simp only [Nat.cast_ofNat, profile_taylor_succ] at h2
      rw [h0, h2, hGdef, forwardCoeff_dilateMap g hr 1]
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      push_cast
      field_simp [hrc]
    have hpt : ∀ θ : ℝ,
        (profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))).re
          = 2 * (γ θ).im * Real.sin θ := by
      intro θ
      have hfac : profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))
          = γ (-θ) * (exp (θ * I) - exp (-(θ * I))) := by
        rw [hγ_prof θ]
        have e1 : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have e2 : exp (-(θ * I)) * exp (-(θ * I)) = exp (-((2 : ℂ) * θ * I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))
            = profile g (circleMap 0 r⁻¹ θ) * (exp (-(θ * I)) * exp (θ * I) - exp (-(θ * I)) * exp (-(θ * I))) := by
                rw [e1, e2]
          _ = exp (-(θ * I)) * profile g (circleMap 0 r⁻¹ θ) * (exp (θ * I) - exp (-(θ * I))) := by ring
      have hsin : exp (θ * I) - exp (-(θ * I)) = ((2 * Real.sin θ : ℝ) : ℂ) * I := by
        rw [Complex.exp_mul_I, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      rw [hfac, hγ_conj θ, hsin, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hre := congrArg Complex.re hsub
    have hint_re : (∫ θ in (0 : ℝ)..2 * π,
        profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))).re
        = ∫ θ in (0 : ℝ)..2 * π, (profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I)))).re := by
      have hc : Continuous fun θ : ℝ => profile g (circleMap 0 r⁻¹ θ) * (1 - exp (-((2 : ℂ) * θ * I))) := by
        have hm : ∀ θ : ℝ, circleMap 0 r⁻¹ θ ∈ disc := fun θ =>
          mem_disc_of_norm_lt (by rw [norm_circleMap_zero, abs_of_pos (inv_pos.mpr hr0)]; exact inv_lt_one_of_one_lt₀ hr)
        exact (hg.regular.continuousOn.comp_continuous (continuous_circleMap 0 r⁻¹) hm).mul (by fun_prop)
      exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
    rw [hint_re] at hre
    simp only [hpt] at hre
    rw [hre]
    have h2π : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [h2π, re_ofReal_mul, sub_re, one_re, htdef]
    ring
  -- Symmetry on [0, π] vs [π, 2π]
  have hint_half : ∫ θ in (0 : ℝ)..π, (γ θ).im * Real.sin θ = (π / 2) * (1 + t) := by
    have hcont : Continuous fun θ : ℝ => (γ θ).im * Real.sin θ :=
      (Complex.continuous_im.comp hγ_cont).mul Real.continuous_sin
    have h1 : ∫ θ in (0 : ℝ)..2 * π, (γ θ).im * Real.sin θ = π * (1 + t) := by
      have e : (fun θ : ℝ => 2 * (γ θ).im * Real.sin θ) = fun θ => 2 * ((γ θ).im * Real.sin θ) := by
        funext θ; ring
      rw [e, intervalIntegral.integral_const_mul] at hint_full
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)] at h1
    have h2 : ∫ θ in π..2 * π, (γ θ).im * Real.sin θ = ∫ θ in (0 : ℝ)..π, (γ θ).im * Real.sin θ := by
      have hsym : ∀ θ : ℝ, (γ (2 * π - θ)).im * Real.sin (2 * π - θ) = (γ θ).im * Real.sin θ := by
        intro θ
        have hper : γ (2 * π - θ) = γ (-θ) := by
          simp only [hγdef]
          congr 1
          push_cast
          rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg, neg_mul]
        rw [hper, hγ_conj θ, Complex.conj_im, Real.sin_two_pi_sub]
        ring
      have hsub := intervalIntegral.integral_comp_sub_left (f := fun θ => (γ θ).im * Real.sin θ) (2 * π) (a := 0) (b := π)
      simp only [sub_zero, show 2 * π - π = π by ring] at hsub
      rw [← hsub]
      exact intervalIntegral.integral_congr fun θ _ => hsym θ
    linarith
  -- Maximum V_r of (γ θ).im on [0, π]
  obtain ⟨θm, hθm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ (Complex.continuous_im.comp hγ_cont).continuousOn
  set V := (γ θm).im with hVdef
  have hV_lb : (3 / 4 : ℝ) * (1 + t) ≤ V := by
    have hcont : Continuous fun θ : ℝ => (γ θ).im * Real.sin θ :=
      (Complex.continuous_im.comp hγ_cont).mul Real.continuous_sin
    have hle : ∫ θ in (0 : ℝ)..π, (γ θ).im * Real.sin θ ≤ ∫ θ in (0 : ℝ)..π, V * Real.sin θ := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (hcont.intervalIntegrable _ _) ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
        fun θ hθ => mul_le_mul_of_nonneg_right (hmax hθ) (Real.sin_nonneg_of_mem_Icc hθ)
    have hsin : ∫ θ in (0 : ℝ)..π, V * Real.sin θ = 2 * V := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]; ring
    rw [hint_half, hsin] at hle
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith
  -- Choose v = min V (√(3 * t)) ∈ (0, V] and find θ with (γ θ).im = v by IVT
  have hγ0_im : (γ 0).im = 0 := by
    have h := hγ_conj 0
    simp only [neg_zero] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  set v := min V (Real.sqrt (3 * t)) with hvdef
  have hvpos : 0 < v := lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hvleV : v ≤ V := min_le_left _ _
  have hv2le : v ^ 2 ≤ 3 * t := by
    have h1 : v ≤ Real.sqrt (3 * t) := min_le_right _ _
    have h2 : v ^ 2 ≤ Real.sqrt (3 * t) ^ 2 := pow_le_pow_left₀ hvpos.le h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  obtain ⟨θv, _, hθv_im⟩ := intermediate_value_Icc hθm.1
    ((Complex.continuous_im.comp hγ_cont).continuousOn.mono (Icc_subset_Icc_right hθm.2))
    ⟨by change (γ 0).im ≤ v; rw [hγ0_im]; exact hvpos.le, hvleV⟩
  set u := (γ θv).re with hudef
  have hγv_eq : γ θv = (u : ℂ) + (v : ℂ) * I := by
    rw [hudef, ← hθv_im]; exact (Complex.re_add_im (γ θv)).symm
  have hγv_conj : conj (γ θv) = (u : ℂ) - (v : ℂ) * I := by
    rw [hγv_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  have hbound := kubota_fifth_omitted hG hGreal hvpos
    (fun z hz => by rw [← hγv_eq]; exact hγ_omit θv z hz)
    (fun z hz => by rw [← hγv_conj]; exact hγ_omit_conj θv z hz)
  simp only [← htdef] at hbound
  have hu_nonneg : 0 ≤ u ^ 2 * v ^ 2 * (3 * t - v ^ 2 + u ^ 2) / 2 := by
    have h1 : 0 ≤ 3 * t - v ^ 2 + u ^ 2 := by linarith [sq_nonneg u]
    positivity
  have hdrop : (forwardCoeff G 5).re ≤ 1 / 3 + t ^ 2 / 4 - 13 * t ^ 3 / 24 + (3 * t - v ^ 2) ^ 3 / 24 := by
    linarith [sq_nonneg (forwardCoeff G 2).re]
  rcases le_or_gt (Real.sqrt (3 * t)) V with hge | hlt
  · -- Subcase 2a: v = √(3*t), so 3*t - v^2 = 0
    have hvsq : v ^ 2 = 3 * t := by
      rw [hvdef, min_eq_right hge, Real.sq_sqrt (by linarith)]
    rw [hvsq, sub_self, zero_pow (by norm_num), zero_div, add_zero] at hdrop
    have hfac : 4 / 507 - (t ^ 2 / 4 - 13 * t ^ 3 / 24)
        = (13 / 24) * (t - 4 / 13) ^ 2 * (t + 2 / 13) := by ring
    have hpos' : 0 ≤ (13 / 24) * (t - 4 / 13) ^ 2 * (t + 2 / 13) := by positivity
    linarith
  · -- Subcase 2b: v = V < √(3*t), so 1/3 ≤ t ≤ 1 and v^2 ≥ (9/16)*(1+t)^2
    have hveq : v = V := by rw [hvdef, min_eq_left hlt.le]
    have hvsq_lb : (9 / 16 : ℝ) * (1 + t) ^ 2 ≤ v ^ 2 := by
      rw [hveq]
      have h1 : 0 ≤ (3 / 4 : ℝ) * (1 + t) := by linarith
      have h2 := pow_le_pow_left₀ h1 hV_lb 2
      linarith
    have ht13 : 1 / 3 ≤ t := by
      have h1 : (9 / 16 : ℝ) * (1 + t) ^ 2 ≤ 3 * t := hvsq_lb.trans hv2le
      have h2 : (3 * t - 1) * (t - 3) ≤ 0 := by linarith
      nlinarith
    have hcube : (3 * t - v ^ 2) ^ 3 ≤ (3 * t - (9 / 16) * (1 + t) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hpoly := subcase_2b_poly ht13 htle1
    linarith

/-- **Kubota's 1974 sharp bound:** for any map in `Sigma` with real coefficients, `b_5 ≤ 1/3 + 4/507`. -/
theorem kubota_fifth_real (hg : Sigma g) (hreal : ∀ n, (forwardCoeff g n).im = 0) :
    (forwardCoeff g 5).re ≤ 1 / 3 + 4 / 507 := by
  rcases le_or_gt 0 (forwardCoeff g 1).re with hge | hlt
  · exact kubota_fifth_nonneg hg hreal hge
  · have hlim : Tendsto (fun r : ℝ => (forwardCoeff (dilateMap g r) 5).re)
        (𝓝[>] 1) (𝓝 (forwardCoeff g 5).re) := by
      have heq : ∀ᶠ r : ℝ in 𝓝[>] 1,
          (forwardCoeff (dilateMap g r) 5).re = (forwardCoeff g 5).re / r ^ 6 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [forwardCoeff_dilateMap g hr 5]
        have hrp : ((r : ℂ) ^ (5 + 1)) = ((r ^ 6 : ℝ) : ℂ) := by push_cast; ring
        rw [hrp, div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul]; ring
      have hc : Tendsto (fun r : ℝ => (forwardCoeff g 5).re / r ^ 6) (𝓝[>] 1)
          (𝓝 ((forwardCoeff g 5).re / (1 : ℝ) ^ 6)) :=
        ((continuousAt_const.div (continuousAt_id.pow 6) (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds
      rw [one_pow, div_one] at hc
      exact hc.congr' (heq.mono fun _ h => h.symm)
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact kubota_fifth_dilation hg hreal hlt hr

end Springer
