/-
The image of the unit circle under the circular-arc maps: it is a closed arc of the circle with center
`(1-κ²)/κ` and radius `1/κ`, whose two endpoints are covered once and whose other points are covered twice.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.ArcFamily

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Complex Metric
open scoped Topology ComplexConjugate
namespace Springer

private theorem arc_ne_pole {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {τ : ℂ} (hτ : ‖τ‖=1) : τ - (κ:ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, norm_real, Real.norm_eq_abs, abs_of_pos h0] at hτ
  linarith

/-- The variable `κ (w - (1-κ²)/κ)`, which runs on the unit circle. -/
private def arcCoordinate (κ : ℝ) (w : ℂ) : ℂ := (κ:ℂ) * (w - (((1-κ^2)/κ : ℝ) : ℂ))

private theorem arc_equation {κ : ℝ} (h0 : 0<κ) {τ : ℂ} (hne : τ - (κ:ℂ) ≠ 0) (w : ℂ) :
    arcFamily κ τ = w ↔ (κ:ℂ)*τ^2 - (1 + arcCoordinate κ w)*τ + arcCoordinate κ w * κ = 0 := by
  have hk : (κ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have key : (κ:ℂ)*τ^2 - (1 + arcCoordinate κ w)*τ + arcCoordinate κ w * κ
      = (arcFamily κ τ - w) * ((κ:ℂ)*(τ - κ)) := by
    unfold arcCoordinate arcFamily
    push_cast
    field_simp
    ring
  rw [key, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right (mul_ne_zero hk hne)⟩

/-- On the unit circle the real part of the coordinate is at most `2κ² - 1`. -/
private theorem arc_coordinate_re {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {τ : ℂ} (hτ : ‖τ‖=1) :
    (arcCoordinate κ (arcFamily κ τ)).re ≤ 2*κ^2-1 := by
  have hne := arc_ne_pole h0 h1 hτ
  set u := arcCoordinate κ (arcFamily κ τ) with hu
  have heq : (κ:ℂ)*τ^2 - (1 + u)*τ + u * κ = 0 := (arc_equation h0 hne _).mp rfl
  have hunit : τ * conj τ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hτ]
    simp
  have hD : u * (normSq (τ - κ) : ℂ) = -((κ:ℂ)*τ-1)^2 := by
    rw [← mul_conj, map_sub, conj_ofReal]
    have h2 : u*(τ - κ) = τ*((κ:ℂ)*τ - 1) := by linear_combination -heq
    linear_combination (conj τ - (κ:ℂ)) * h2 + ((κ:ℂ)*τ - 1) * hunit
  have hxy : τ.re^2 + τ.im^2 = 1 := by
    have h := normSq_eq_norm_sq τ
    rw [normSq_apply, hτ] at h
    nlinarith
  have hDval : normSq (τ - κ) = 1 - 2*κ*τ.re + κ^2 := by
    rw [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    linear_combination hxy
  have hpos : 0 < normSq (τ - κ) := normSq_pos.mpr hne
  have hre : u.re * normSq (τ - κ) = -((κ*τ.re - 1)^2 - (κ*τ.im)^2) := by
    have h := congrArg re hD
    rw [re_mul_ofReal, neg_re, pow_two, mul_re, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, one_re,
      one_im, sub_zero] at h
    rw [h]
    ring
  have hgap : (2*κ^2-1 - u.re) * normSq (τ - κ) = 2*κ^2*(τ.re - κ)^2 := by
    rw [sub_mul, hre, hDval]
    linear_combination (-κ^2) * hxy
  have h2 : 0 ≤ (2*κ^2-1 - u.re) * normSq (τ - κ) := by
    rw [hgap]
    positivity
  have := nonneg_of_mul_nonneg_left h2 hpos
  linarith

/-- Every root of the quadratic with a coordinate on the closed arc lies on the unit circle. -/
private theorem arc_root_norm {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {u τ : ℂ} (hu : ‖u‖=1) (hre : u.re ≤ 2*κ^2-1)
    (heq : (κ:ℂ)*τ^2 - (1 + u)*τ + u * κ = 0) : ‖τ‖=1 := by
  have hk : (κ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hs : 0 < 1-κ^2 := by nlinarith
  set σ : ℂ := (1+u)/κ - τ with hσ
  have hsumτ : (κ:ℂ)*(τ+σ) = 1+u := by
    rw [hσ]
    field_simp
    ring
  have hprod : τ*σ = u := by
    apply mul_left_cancel₀ hk
    linear_combination τ * hsumτ - heq
  have heqσ : (κ:ℂ)*σ^2 - (1 + u)*σ + u * κ = 0 := by
    linear_combination σ * hsumτ - (κ:ℂ)*hprod
  have offcircle : ∀ v : ℂ, (κ:ℂ)*v^2 - (1 + u)*v + u * κ = 0 → ‖v‖ ≠ 1 →
      normSq ((κ:ℂ)*v - 1) = 1-κ^2 := by
    intro v hv hv1
    have h2 : u*(v - κ) = v*((κ:ℂ)*v - 1) := by linear_combination -hv
    have h3 := congrArg normSq h2
    rw [normSq_mul, normSq_mul, normSq_eq_norm_sq u, hu, one_pow, one_mul] at h3
    have hid : normSq (v - κ) - normSq ((κ:ℂ)*v - 1) = (1-κ^2)*(normSq v - 1) := by
      simp only [normSq_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, one_re,
        one_im]
      ring
    have hfac : (normSq v - 1) * (normSq ((κ:ℂ)*v - 1) - (1-κ^2)) = 0 := by
      linear_combination hid - h3
    have hv2 : normSq v - 1 ≠ 0 := by
      rw [sub_ne_zero, normSq_eq_norm_sq]
      intro h
      exact hv1 ((sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by rw [h, one_pow]))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hv2)
  by_contra hτ
  have hσ1 : ‖σ‖ ≠ 1 := fun h => by
    have h2 := congrArg norm hprod
    rw [norm_mul, h, mul_one, hu] at h2
    exact hτ h2
  have ha := offcircle τ heq hτ
  have hb := offcircle σ heqσ hσ1
  set a : ℂ := (κ:ℂ)*τ - 1 with hadef
  set b : ℂ := (κ:ℂ)*σ - 1 with hbdef
  have hab : a + b = u - 1 := by
    rw [hadef, hbdef]
    linear_combination hsumτ
  have hpar : normSq (a+b) + normSq (a-b) = 2*normSq a + 2*normSq b := by
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  have hun : normSq (u-1) = 2 - 2*u.re := by
    have h := normSq_eq_norm_sq u
    rw [hu, normSq_apply] at h
    rw [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
    nlinarith
  rw [hab, hun, ha, hb] at hpar
  have hzero : normSq (a-b) = 0 := le_antisymm (by nlinarith) (normSq_nonneg _)
  have heqab : a = b := sub_eq_zero.mp (normSq_eq_zero.mp hzero)
  have hτσ : τ = σ := by
    have h : (κ:ℂ)*τ = (κ:ℂ)*σ := by
      rw [hadef, hbdef] at heqab
      linear_combination heqab
    exact mul_left_cancel₀ hk h
  rw [← hτσ] at hprod
  have h2 := congrArg norm hprod
  rw [norm_mul, hu] at h2
  exact hτ (by nlinarith [norm_nonneg τ])

private theorem arc_coordinate_norm {κ : ℝ} (h0 : 0<κ) {w : ℂ} :
    ‖arcCoordinate κ w‖ = 1 ↔ ‖w - (((1-κ^2)/κ : ℝ) : ℂ)‖ = 1/κ := by
  rw [arcCoordinate, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h0, eq_div_iff h0.ne', mul_comm]

private theorem arc_roots_exist {κ : ℝ} (h0 : 0<κ) (u : ℂ) :
    ∃ τ : ℂ, (κ:ℂ)*τ^2 - (1 + u)*τ + u * κ = 0 := by
  have hk : (κ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((1+u)^2 - 4*(κ:ℂ)^2*u) (by norm_num : 0 < 2)
  refine ⟨(1+u+d)/(2*κ), ?_⟩
  field_simp
  linear_combination hd

/-- The image of the unit circle is the closed arc of the circle with center `(1-κ²)/κ` and radius `1/κ` cut out by
`Re (κ (w - center)) ≤ 2κ² - 1`. -/
theorem arcFamily_circle_image {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) :
    arcFamily κ '' sphere (0:ℂ) 1
      = {w : ℂ | ‖w - (((1-κ^2)/κ : ℝ) : ℂ)‖ = 1/κ ∧
          ((κ:ℂ) * (w - (((1-κ^2)/κ : ℝ) : ℂ))).re ≤ 2*κ^2-1} := by
  ext w
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hτ1 : ‖τ‖=1 := by simpa using hτ
    exact ⟨arcFamily_circle h0 h1 hτ1, arc_coordinate_re h0 h1 hτ1⟩
  · rintro ⟨hw, hre⟩
    have hu : ‖arcCoordinate κ w‖ = 1 := (arc_coordinate_norm h0).mpr hw
    obtain ⟨τ, hτ⟩ := arc_roots_exist h0 (arcCoordinate κ w)
    have hτ1 := arc_root_norm h0 h1 hu hre hτ
    exact ⟨τ, by simpa using hτ1, (arc_equation h0 (arc_ne_pole h0 h1 hτ1) w).mpr hτ⟩

/-- Each endpoint of the arc is the image of one point of the unit circle, and every other point of the arc is the
image of two. -/
theorem arcFamily_circle_covering {κ : ℝ} (h0 : 0<κ) (h1 : κ<1) {w : ℂ}
    (hw : w ∈ arcFamily κ '' sphere (0:ℂ) 1) :
    {τ : ℂ | τ ∈ sphere (0:ℂ) 1 ∧ arcFamily κ τ = w}.ncard
      = if ((κ:ℂ) * (w - (((1-κ^2)/κ : ℝ) : ℂ))).re = 2*κ^2-1 then 1 else 2 := by
  have hk : (κ:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [arcFamily_circle_image h0 h1] at hw
  obtain ⟨hwn, hre⟩ := hw
  change _ = if (arcCoordinate κ w).re = 2*κ^2-1 then 1 else 2
  change (arcCoordinate κ w).re ≤ 2*κ^2-1 at hre
  have hu : ‖arcCoordinate κ w‖ = 1 := (arc_coordinate_norm h0).mpr hwn
  set u := arcCoordinate κ w with hudef
  obtain ⟨τ, hτ⟩ := arc_roots_exist h0 u
  set σ : ℂ := (1+u)/κ - τ with hσ
  have hsumτ : (κ:ℂ)*(τ+σ) = 1+u := by
    rw [hσ]
    field_simp
    ring
  have hprod : τ*σ = u := by
    apply mul_left_cancel₀ hk
    linear_combination τ * hsumτ - hτ
  have hfactor : ∀ v : ℂ, (κ:ℂ)*v^2 - (1 + u)*v + u * κ = (κ:ℂ)*((v-τ)*(v-σ)) := fun v => by
    linear_combination v * hsumτ - (κ:ℂ)*hprod
  have hset : {v : ℂ | v ∈ sphere (0:ℂ) 1 ∧ arcFamily κ v = w} = {τ, σ} := by
    ext v
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hv, hvw⟩
      have h := (arc_equation h0 (arc_ne_pole h0 h1 hv) w).mp hvw
      rw [← hudef, hfactor, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
      exact h.resolve_left hk
    · intro hv
      have h : (κ:ℂ)*v^2 - (1 + u)*v + u * κ = 0 := by
        rw [hfactor]
        rcases hv with rfl | rfl <;> simp
      have hv1 := arc_root_norm h0 h1 hu hre h
      exact ⟨hv1, (arc_equation h0 (arc_ne_pole h0 h1 hv1) w).mpr h⟩
  have hdisc : τ = σ ↔ u.re = 2*κ^2-1 := by
    have hun : u * conj u = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hu]
      simp
    have hsq : (1+u)^2 = u * ((2 + 2*u.re : ℝ) : ℂ) := by
      have h := add_conj u
      push_cast
      push_cast at h
      linear_combination u * h - hun
    have hd : ((κ:ℂ)*(τ-σ))^2 = u * ((2 + 2*u.re - 4*κ^2 : ℝ) : ℂ) := by
      have h : ((κ:ℂ)*(τ-σ))^2 = (1+u)^2 - 4*(κ:ℂ)^2*u := by
        linear_combination ((κ:ℂ)*(τ+σ) + (1+u)) * hsumτ - 4*(κ:ℂ)^2*hprod
      rw [h, hsq]
      push_cast
      ring
    have hune : u ≠ 0 := fun h => by simp [h] at hu
    constructor
    · intro h
      rw [h, sub_self, mul_zero, zero_pow two_ne_zero] at hd
      have h2 := (mul_eq_zero.mp hd.symm).resolve_left hune
      have h3 : 2 + 2*u.re - 4*κ^2 = 0 := by exact_mod_cast h2
      linarith
    · intro h
      have h3 : 2 + 2*u.re - 4*κ^2 = 0 := by rw [h]; ring
      rw [h3, ofReal_zero, mul_zero, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero] at hd
      exact hd.resolve_left hk
  rw [hset]
  split_ifs with h
  · rw [hdisc.mpr h, pair_eq_singleton, ncard_singleton]
  · exact ncard_pair (fun e => h (hdisc.mp e))

end Springer
