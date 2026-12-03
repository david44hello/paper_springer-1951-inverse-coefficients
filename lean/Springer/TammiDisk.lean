/-
Tammi's sharp bounds for the first and the third inverse coefficient of the maps in the class that omit the closed
disk of radius `ρ` about the origin: `|B_1| ≤ 1 - ρ^2` and `|B_3| ≤ 1 - ρ^2`, with equality for the map with
`g + ρ^2/g = z + 1/z`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.DiskSlitMap
public import Springer.PrintedRemarks

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex
open scoped Topology
namespace Springer
namespace TammiDisk

/-- The map `g` followed by `w ↦ w - c / w`. -/
def joukowski (g : ℂ → ℂ) (c : ℂ) (z : ℂ) : ℂ := g z - c / g z

private theorem g_ne_zero {g : ℂ → ℂ} {ρ : ℝ} (h0 : 0 < ρ) (hom : ∀ z ∈ exterior, ρ < ‖g z‖)
    {z : ℂ} (hz : z ∈ exterior) : g z ≠ 0 := by
  intro h
  have := hom z hz
  rw [h, norm_zero] at this
  linarith

private theorem profile_ne_zero {g : ℂ → ℂ} {ρ : ℝ} (h0 : 0 < ρ) (hom : ∀ z ∈ exterior, ρ < ‖g z‖)
    {t : ℂ} (ht : t ∈ disc) : profile g t ≠ 0 := by
  by_cases t0 : t = 0
  · simp [t0]
  · have h1 : ‖t‖ < 1 := by simpa [disc] using ht
    have hext : t⁻¹ ∈ exterior := by
      show 1 < ‖t⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr t0)).mpr h1
    simp only [profile, if_neg t0]
    exact mul_ne_zero t0 (g_ne_zero h0 hom hext)

/-- In reciprocal coordinates the new map is `P - c t^2 / P`, where `P` is the profile of `g`. -/
theorem profile_joukowski (g : ℂ → ℂ) (c : ℂ) :
    profile (joukowski g c) = fun t => profile g t - c * (t^2 * (1 / profile g t)) := by
  funext t
  by_cases t0 : t = 0
  · simp [profile, t0]
  · simp only [profile, joukowski, if_neg t0]
    have ht : t^2 * (1 / (t * g t⁻¹)) = t * (g t⁻¹)⁻¹ := by
      rw [one_div, mul_inv, ← mul_assoc, pow_two, mul_assoc t t t⁻¹, mul_inv_cancel₀ t0, mul_one]
    rw [ht, div_eq_mul_inv]
    ring

private theorem taylorCoeff_one_eq (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff, iteratedDeriv_one]

/-- The coefficients of the new profile: only the term `c t^2 / P` is added, from the second coefficient on. -/
theorem coeff_joukowski {g : ℂ → ℂ} (hg : Sigma g) (c : ℂ) (n : ℕ) :
    taylorCoeff (profile (joukowski g c)) n =
      taylorCoeff (profile g) n - c * (if 2 ≤ n then taylorCoeff (fun t => 1 / profile g t) (n-2) else 0) := by
  have hP : AnalyticAt ℂ (profile g) 0 := hg.regular 0 (by simp [disc])
  have hQ : AnalyticAt ℂ (fun t => 1 / profile g t) 0 := analyticAt_const.div hP (by simp)
  have hT : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := by fun_prop
  have hR : AnalyticAt ℂ (fun t => c * (t^2 * (1 / profile g t))) 0 := analyticAt_const.mul (hT.mul hQ)
  rw [profile_joukowski, taylorCoeff_sub hP hR, taylorCoeff_const_mul, taylorCoeff_shift hQ 2 n]

/-- The new map is again in the class when `‖c‖ ≤ ρ^2` and `g` omits the closed disk of radius `ρ`. -/
theorem sigma_joukowski {g : ℂ → ℂ} (hg : Sigma g) {ρ : ℝ} (h0 : 0 < ρ)
    (hom : ∀ z ∈ exterior, ρ < ‖g z‖) {c : ℂ} (hc : ‖c‖ ≤ ρ^2) : Sigma (joukowski g c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    show AnalyticAt ℂ (fun z => g z - c / g z) z
    exact (hg.analytic z hz).sub (analyticAt_const.div (hg.analytic z hz) (g_ne_zero h0 hom hz))
  · intro z1 hz1 z2 hz2 heq
    apply hg.univalent hz1 hz2
    have heq' : g z1 - c / g z1 = g z2 - c / g z2 := heq
    have a0 := g_ne_zero h0 hom hz1
    have b0 := g_ne_zero h0 hom hz2
    have ea : g z1 * (c / g z1) = c := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ c a0
    have eb : g z2 * (c / g z2) = c := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ c b0
    have hfac : (g z1 - g z2) * (g z1 * g z2 + c) = 0 := by
      linear_combination (g z1 * g z2) * heq' + g z2 * ea - g z1 * eb
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hlt := mul_lt_mul'' (hom z1 hz1) (hom z2 hz2) h0.le h0.le
      have hn : ‖g z1 * g z2‖ = ‖c‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg]
      rw [norm_mul] at hn
      nlinarith
  · rw [profile_joukowski]
    intro t ht
    have hP : AnalyticAt ℂ (profile g) t := hg.regular t ht
    have hT : AnalyticAt ℂ (fun t : ℂ => t^2) t := by fun_prop
    exact hP.sub (analyticAt_const.mul (hT.mul (analyticAt_const.div hP (profile_ne_zero h0 hom ht))))
  · rw [← taylorCoeff_one_eq, coeff_joukowski hg c 1, taylorCoeff_one_eq, hg.centered]
    simp

/-- The first coefficient of the new map is `b_1 - c`. -/
theorem forwardCoeff_joukowski {g : ℂ → ℂ} (hg : Sigma g) (c : ℂ) :
    forwardCoeff (joukowski g c) 1 = forwardCoeff g 1 - c := by
  unfold forwardCoeff
  rw [coeff_joukowski hg c]
  simp

/-- Tammi: `|b_1| ≤ 1 - ρ^2` when `g` omits the closed disk of radius `ρ` about the origin. -/
theorem tammi_first {g : ℂ → ℂ} (hg : Sigma g) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (hom : ∀ z ∈ exterior, ρ < ‖g z‖) : ‖forwardCoeff g 1‖ ≤ 1 - ρ^2 := by
  by_cases b0 : forwardCoeff g 1 = 0
  · rw [b0, norm_zero]
    nlinarith
  · have hbpos : 0 < ‖forwardCoeff g 1‖ := norm_pos_iff.mpr b0
    have hr : 0 ≤ ρ^2 / ‖forwardCoeff g 1‖ := by positivity
    have hcn : ‖-((ρ^2 / ‖forwardCoeff g 1‖ : ℝ) : ℂ) * forwardCoeff g 1‖ = ρ^2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        div_mul_cancel₀ _ hbpos.ne']
    have key := firstCoeff_norm_le (sigma_joukowski hg h0 hom hcn.le)
    rw [forwardCoeff_joukowski hg] at key
    have hsum : forwardCoeff g 1 - -((ρ^2 / ‖forwardCoeff g 1‖ : ℝ) : ℂ) * forwardCoeff g 1 =
        ((1 + ρ^2 / ‖forwardCoeff g 1‖ : ℝ) : ℂ) * forwardCoeff g 1 := by
      push_cast
      ring
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hbpos.ne'] at key
    linarith

/-- Tammi: `|B_3| ≤ 1 - ρ^2` when `g` omits the closed disk of radius `ρ` about the origin. -/
theorem tammi_third {g : ℂ → ℂ} (hg : Sigma g) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (hom : ∀ z ∈ exterior, ρ < ‖g z‖) : ‖inverseCoeff g 3‖ ≤ 1 - ρ^2 := by
  have hom' : ∀ z ∈ exterior, ρ < ‖g z - 0‖ := by simpa using hom
  have H := omitted_disk_improvement hg 0 h0 h1 hom' 1
  have H' : ‖inverseCoeff g 3 + (1/2 : ℂ) * forwardCoeff g 1 ^ 2‖ ≤ (1 - ρ^4) / 2 := by
    convert H using 1
    · simp [diskWeight]
    · simp [diskWeight, Finset.sum_range_succ]
      try ring
  have hb := tammi_first hg h0 h1 hom
  have h2 : ‖forwardCoeff g 1‖^2 ≤ (1 - ρ^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have tri := norm_sub_le (inverseCoeff g 3 + (1/2 : ℂ) * forwardCoeff g 1 ^ 2) ((1/2 : ℂ) * forwardCoeff g 1 ^ 2)
  rw [add_sub_cancel_right, norm_mul, norm_pow] at tri
  have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  rw [hhalf] at tri
  nlinarith

/-- Tammi's theorem for the first and the third inverse coefficient: among the maps in the class that omit the
closed disk of radius `ρ` about the origin, `|B_1|` and `|B_3|` are at most `1 - ρ^2`, and the map with
`g + ρ^2/g = z + 1/z` omits that disk and attains both bounds. -/
theorem tammi_first_third {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ g : ℂ → ℂ, Sigma g → (∀ z ∈ exterior, ρ < ‖g z‖) →
      ‖inverseCoeff g 1‖ ≤ 1 - ρ^2 ∧ ‖inverseCoeff g 3‖ ≤ 1 - ρ^2) ∧
    Sigma (diskSlitMap ρ) ∧
    (∀ z ∈ exterior, ρ < ‖diskSlitMap ρ z‖) ∧
    ‖inverseCoeff (diskSlitMap ρ) 1‖ = 1 - ρ^2 ∧ ‖inverseCoeff (diskSlitMap ρ) 3‖ = 1 - ρ^2 := by
  obtain ⟨i1, i3, -, -, -⟩ := diskSlitMap_inverse h0 h1
  obtain ⟨homS, -, -⟩ := diskSlitMap_sharpness h0 h1
  refine ⟨fun g hg hom => ⟨?_, tammi_third hg h0 h1 hom⟩, diskSlitMap_sigma h0 h1, fun z hz => by simpa using homS z hz, i1, i3⟩
  rw [inverseCoeff_first hg, norm_neg]
  exact tammi_first hg h0 h1 hom

end TammiDisk
end Springer
