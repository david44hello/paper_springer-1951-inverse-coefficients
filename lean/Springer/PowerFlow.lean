/-
Coefficients of negative powers of the normalized quotient of a Loewner chain: their integral identity, and the
domination by the chain whose representing measures are all concentrated at the point 1.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.LoewnerPath
public import Springer.CauchyFlow
public import Springer.ContourVelocity
public import Springer.FlowRegularity
public import Springer.LaurentFlow
public import Springer.FlowContourBounds

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex Metric Finset
open scoped Real NNReal Topology
namespace Springer

theorem circleMoment_norm_le_one (μ : Measure Circle) [IsProbabilityMeasure μ] (k : ℕ) :
    ‖circleMoment μ k‖ ≤ 1 := by
  have h : ∀ᵐ ξ : Circle ∂μ, ‖(ξ:ℂ)^k‖ ≤ 1 := ae_of_all _ fun ξ => by simp
  simpa only [circleMoment, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

theorem circleResolvent_analytic (μ : Measure Circle) [IsProbabilityMeasure μ] :
    AnalyticOnNhd ℂ (circleResolvent μ) disc := by
  have h : HasFPowerSeriesOnBall (circleResolvent μ)
      (FormalMultilinearSeries.ofScalars ℂ (circleMoment μ)) 0 1 := by
    refine ⟨?_, one_pos, ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
      apply FormalMultilinearSeries.le_radius_of_bound _ 1
      intro n
      have hs1 : (s:ℝ) ≤ 1 := by exact_mod_cast hs.le
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact mul_le_one₀ (circleMoment_norm_le_one μ n) (pow_nonneg s.coe_nonneg _)
        (pow_le_one₀ s.coe_nonneg hs1)
    · intro y hy
      have hy' : y ∈ disc := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hy
        simpa [disc] using ENNReal.ofReal_lt_one.mp hy
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using resolvent_hasSum μ hy'
  intro z hz
  apply h.analyticOnNhd
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_lt_one.mpr (by simpa [disc] using hz)

theorem circleResolvent_taylor (μ : Measure Circle) [IsProbabilityMeasure μ] (n : ℕ) :
    taylorCoeff (circleResolvent μ) n = circleMoment μ n := by
  have hs := resolvent_series μ
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
    (hs.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hs)
  simpa [taylorCoeff, FormalMultilinearSeries.coeff_ofScalars] using hc

theorem mul_velocityTransform (μ : Measure Circle) [IsProbabilityMeasure μ] {v : ℂ} (hv : v ∈ disc) :
    v * velocityTransform μ v = circleResolvent μ v - 1 := by
  by_cases h : v = 0
  · simp [h, circleResolvent]
  rw [velocityTransform_eq μ hv, ite_eq_right h, mul_div_cancel₀ _ h]

/-- Coefficients of `H(x) F(x E(x))`. -/
theorem taylorCoeff_mul_comp {E : ℂ → ℂ} (hE : AnalyticAt ℂ E 0) (n : ℕ) :
    ∀ {F H : ℂ → ℂ}, AnalyticAt ℂ F 0 → AnalyticAt ℂ H 0 →
      taylorCoeff (fun x => H x * F (x * E x)) n =
        ∑ k ∈ range (n+1), taylorCoeff F k * taylorCoeff (fun x => H x * E x^k) (n-k) := by
  induction n with
  | zero =>
    intro F H _ _
    simp [mul_comm]
  | succ N ih =>
    intro F H hF hH
    have hd : AnalyticAt ℂ (dslope F 0) 0 := by
      obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
      have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 R) := fun z hz => hball hz
      exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ hR)).mpr
        hFa.differentiableOn).analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hR)
    have hxE : AnalyticAt ℂ (fun x => x * E x) 0 := analyticAt_id.mul hE
    have h0 : (fun x : ℂ => x * E x) 0 = 0 := by simp
    have hcF : AnalyticAt ℂ (fun x => F (x * E x)) 0 := hF.comp_of_eq hxE h0
    have hcd : AnalyticAt ℂ (fun x => dslope F 0 (x * E x)) 0 := hd.comp_of_eq hxE h0
    have hG : AnalyticAt ℂ (fun x => (H x * E x) * dslope F 0 (x * E x)) 0 := (hH.mul hE).mul hcd
    have split : (fun x => H x * F (x * E x)) =
        fun x => F 0 * H x + x^1 * ((H x * E x) * dslope F 0 (x * E x)) := by
      funext x
      have e := sub_smul_dslope F 0 (x * E x)
      rw [sub_zero, smul_eq_mul] at e
      linear_combination (-(H x)) * e
    have h1 : AnalyticAt ℂ (fun x => F 0 * H x) 0 := analyticAt_const.mul hH
    have h2 : AnalyticAt ℂ (fun x => x^1 * ((H x * E x) * dslope F 0 (x * E x))) 0 :=
      (analyticAt_id.pow 1).mul hG
    rw [split, taylorCoeff_add h1 h2, taylorCoeff_const_mul, taylorCoeff_shift hG,
      ite_eq_left (by omega : 1 ≤ N+1), Nat.add_sub_cancel,
      ih (F := dslope F 0) (H := fun x => H x * E x) hd (hH.mul hE), sum_range_succ' _ (N+1), add_comm]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [taylorCoeff_dslope hF, show N+1-(k+1) = N-k by omega]
      congr 2
      funext x
      rw [pow_succ']
      ring
    · simp

/-- A radial family of normalized quotients `f l x = exp l * φ l x / x` on a small disk, driven by the circle
measures `ν`. -/
structure PowerFlow (L r : ℝ) (f : ℝ → ℂ → ℂ) (ν : ℝ → Measure Circle) : Prop where
  radius_pos : 0 < r
  radius_le : r ≤ 1/8
  length : 0 ≤ L
  prob : ∀ l, IsProbabilityMeasure (ν l)
  weak : ∀ g : C(Circle,ℂ), Measurable (fun l => ∫ ξ, g ξ ∂ν l)
  analytic : ∀ l ∈ Icc 0 L, AnalyticOnNhd ℂ (f l) (closedBall 0 r)
  near : ∀ l ∈ Icc 0 L, ∀ x ∈ closedBall (0:ℂ) r, ‖f l x - 1‖ ≤ 1/4
  center : ∀ l ∈ Icc 0 L, f l 0 = 1
  initial : ∀ x ∈ closedBall (0:ℂ) r, f 0 x = 1
  cont : ContinuousOn (fun y : ℝ × ℂ => f y.1 y.2) (Icc 0 L ×ˢ sphere 0 r)
  path_ac : ∀ x ∈ sphere (0:ℂ) r, AbsolutelyContinuousOnInterval (fun l => f l x) 0 L
  path_deriv : ∀ x ∈ sphere (0:ℂ) r, ∀ᵐ l ∂volume.restrict (Icc 0 L),
    HasDerivAt (fun s => f s x) (f l x * (-2 * (((Real.exp (-l):ℂ) * x * f l x) *
      velocityTransform (ν l) ((Real.exp (-l):ℂ) * x * f l x)))) l

/-- The `n`th coefficient of the power `a - n` of the quotient at time `l`. -/
def powerCoeff (f : ℝ → ℂ → ℂ) (a : ℝ) (n : ℕ) (l : ℝ) : ℂ :=
  taylorCoeff (fun x => f l x ^ ((a:ℂ) - n)) n

private theorem near_slit {w : ℂ} (hw : ‖w-1‖ ≤ 1/4) : w ∈ slitPlane := by
  have h : 1 + (w-1) ∈ slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  simpa using h

private theorem near_lower {w : ℂ} (hw : ‖w-1‖ ≤ 1/4) : 3/4 ≤ ‖w‖ := by
  have h := norm_sub_norm_le (1:ℂ) w
  rw [norm_one, norm_sub_rev] at h
  linarith

private theorem near_upper {w : ℂ} (hw : ‖w-1‖ ≤ 1/4) : ‖w‖ ≤ 5/4 := by
  have h := norm_sub_norm_le w (1:ℂ)
  rw [norm_one] at h
  linarith

private theorem near_pow_bound {w : ℂ} (hw : ‖w-1‖ ≤ 1/4) {b : ℝ} (hb : b ≤ 0) :
    ‖w ^ (b:ℂ)‖ ≤ (3/4:ℝ)^b := by
  rw [Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (near_lower hw) hb

private theorem sphere_sub (r : ℝ) : sphere (0:ℂ) r ⊆ closedBall 0 r := sphere_subset_closedBall

namespace PowerFlow

variable {L r : ℝ} {f : ℝ → ℂ → ℂ} {ν : ℝ → Measure Circle}

private theorem arg_bound (h : PowerFlow L r f ν) {l : ℝ} (hl : l ∈ Icc 0 L) {x : ℂ}
    (hx : x ∈ closedBall (0:ℂ) r) : ‖(Real.exp (-l):ℂ) * x * f l x‖ ≤ 5/32 := by
  have he : ‖(Real.exp (-l):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hl.1])
  have hx' : ‖x‖ ≤ 1/8 := (mem_closedBall_zero_iff.mp hx).trans h.radius_le
  have hf := near_upper (h.near l hl x hx)
  rw [norm_mul, norm_mul]
  calc ‖(Real.exp (-l):ℂ)‖ * ‖x‖ * ‖f l x‖ ≤ 1 * (1/8) * (5/4) := by
        exact mul_le_mul (mul_le_mul he hx' (norm_nonneg _) zero_le_one) hf (norm_nonneg _) (by norm_num)
    _ = 5/32 := by norm_num

private theorem arg_disc (h : PowerFlow L r f ν) {l : ℝ} (hl : l ∈ Icc 0 L) {x : ℂ}
    (hx : x ∈ closedBall (0:ℂ) r) : (Real.exp (-l):ℂ) * x * f l x ∈ disc := by
  rw [disc, mem_ball_zero_iff]
  exact (h.arg_bound hl hx).trans_lt (by norm_num)

/-- The product of the argument and the velocity transform is small. -/
private theorem drive_bound (h : PowerFlow L r f ν) {l : ℝ} (hl : l ∈ Icc 0 L) {x : ℂ}
    (hx : x ∈ closedBall (0:ℂ) r) (l' : ℝ) :
    ‖((Real.exp (-l):ℂ) * x * f l x) * velocityTransform (ν l') ((Real.exp (-l):ℂ) * x * f l x)‖ ≤ 1/4 := by
  letI := h.prob l'
  have hv := h.arg_bound hl hx
  have hV := norm_velocityTransform (r := 5/32) (by norm_num) (ν l') hv
  rw [norm_mul]
  calc _ ≤ (5/32:ℝ) * (1/(1-5/32)) := mul_le_mul hv hV (norm_nonneg _) (by norm_num)
    _ ≤ 1/4 := by norm_num

private theorem power_analytic (h : PowerFlow L r f ν) {l : ℝ} (hl : l ∈ Icc 0 L) (c : ℂ) :
    AnalyticOnNhd ℂ (fun x => f l x ^ c) (closedBall 0 r) := fun x hx =>
  (h.analytic l hl x hx).cpow analyticAt_const (near_slit (h.near l hl x hx))

private theorem circle_mem (h : PowerFlow L r f ν) (θ : ℝ) : circleMap 0 r θ ∈ sphere (0:ℂ) r :=
  circleMap_mem_sphere 0 h.radius_pos.le θ

/-- The clipped time, equal to `l` on `[0, L]`. -/
private theorem clip_mem (h : PowerFlow L r f ν) (u : ℝ) : max 0 (min u L) ∈ Icc 0 L :=
  ⟨le_max_left _ _, max_le h.length (min_le_right _ _)⟩

private theorem clip_eq {u : ℝ} (hu : u ∈ Icc 0 L) : max 0 (min u L) = u := by
  rw [min_eq_left hu.2, max_eq_right hu.1]

private theorem clipped_continuous (h : PowerFlow L r f ν) :
    Continuous (fun q : ℝ × ℝ => f (max 0 (min q.1 L)) (circleMap 0 r q.2)) := by
  have hg : Continuous (fun q : ℝ × ℝ => ((max 0 (min q.1 L) : ℝ), circleMap 0 r q.2)) := by
    apply Continuous.prodMk
    · fun_prop
    · exact (continuous_circleMap _ _).comp continuous_snd
  exact h.cont.comp_continuous hg fun q => ⟨h.clip_mem _, h.circle_mem _⟩

theorem powerCoeff_zero (h : PowerFlow L r f ν) (a : ℝ) {l : ℝ} (hl : l ∈ Icc 0 L) :
    powerCoeff f a 0 l = 1 := by
  simp [powerCoeff, h.center l hl]

private theorem powerCoeff_contour (h : PowerFlow L r f ν) (a : ℝ) (n : ℕ) {l : ℝ} (hl : l ∈ Icc 0 L) :
    powerCoeff f a n l = ∫ θ, contourWeight r n θ * f l (circleMap 0 r θ) ^ ((a:ℂ) - n) ∂angleMeasure :=
  taylorCoeff_contour h.radius_pos
    ((h.power_analytic hl _).differentiableOn.diffContOnCl_ball Subset.rfl) n

theorem powerCoeff_continuousOn (h : PowerFlow L r f ν) (a : ℝ) (n : ℕ) :
    ContinuousOn (powerCoeff f a n) (Icc 0 L) := by
  have hc : Continuous (fun u : ℝ => ∫ θ, contourWeight r n θ *
      f (max 0 (min u L)) (circleMap 0 r θ) ^ ((a:ℂ) - n) ∂angleMeasure) := by
    unfold angleMeasure
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.mul
    · exact (contourWeight_continuous h.radius_pos n).comp continuous_snd
    · refine h.clipped_continuous.cpow continuous_const fun q => ?_
      exact near_slit (h.near _ (h.clip_mem _) _ (sphere_sub r (h.circle_mem _)))
  refine hc.continuousOn.congr fun u hu => ?_
  rw [h.powerCoeff_contour a n hu]
  simp only [clip_eq hu]

/-- The coefficients satisfy a triangular system of integral equations. -/
theorem powerCoeff_increment (h : PowerFlow L r f ν) {a : ℝ} (ha : a ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : l ∈ Icc 0 L) :
    powerCoeff f a n l = ((n:ℂ) - a) * ∫ u in (0:ℝ)..l, ∑ k ∈ range n,
      2 * circleMoment (ν u) (k+1) * (Real.exp (-u):ℂ)^(k+1) * powerCoeff f a (n-(k+1)) u := by
  letI := h.prob
  set c : ℂ := (a:ℂ) - n with hc
  have hcr : c = ((a - n : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  have hneg : a - (n:ℝ) ≤ 0 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set v : ℝ → ℂ → ℂ := fun u x => (Real.exp (-(max 0 (min u L))):ℂ) * x * f (max 0 (min u L)) x with hv
  set V : ℝ → ℂ → ℂ := fun u x => ((n:ℂ) - a) * f (max 0 (min u L)) x ^ c *
    (2 * (v u x * velocityTransform (ν u) (v u x))) with hV
  set C : ℝ := ‖(n:ℂ) - a‖ * (3/4:ℝ)^(a - n) * (1/2) with hC
  have hVbound (u : ℝ) (x : ℂ) (hx : x ∈ closedBall (0:ℂ) r) : ‖V u x‖ ≤ C := by
    have hm := h.clip_mem u
    have h1 : ‖f (max 0 (min u L)) x ^ c‖ ≤ (3/4:ℝ)^(a - n) := by
      rw [hcr]; exact near_pow_bound (h.near _ hm x hx) hneg
    have h2 : ‖2 * (v u x * velocityTransform (ν u) (v u x))‖ ≤ 1/2 := by
      rw [norm_mul, RCLike.norm_ofNat]
      have := h.drive_bound hm hx u
      simp only [hv]
      linarith
    simp only [hV, hC]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _))
  -- the derivative along each point of the circle
  have hder (x : ℂ) (hx : x ∈ sphere (0:ℂ) r) :
      ∀ᵐ u ∂volume.restrict (Icc 0 L), HasDerivAt (fun s => f s x ^ c) (V u x) u := by
    filter_upwards [h.path_deriv x hx, ae_restrict_mem measurableSet_Icc] with u hd hu
    have hs := near_slit (h.near u hu x (sphere_sub r hx))
    have hp : HasDerivAt (fun w : ℂ => w ^ c) (c * f u x ^ (c-1)) (f u x) := by
      simpa using (hasDerivAt_id (f u x)).cpow_const (c := c) hs
    refine (hp.comp u hd).congr_deriv ?_
    have hne : f u x ≠ 0 := slitPlane_ne_zero hs
    have hpow : f u x ^ (c-1) * f u x = f u x ^ c := by
      rw [cpow_sub _ _ hne, cpow_one, div_mul_cancel₀ _ hne]
    simp only [hV, hv, clip_eq hu]
    rw [← hpow, hc]
    ring
  have hac (x : ℂ) (hx : x ∈ sphere (0:ℂ) r) :
      AbsolutelyContinuousOnInterval (fun s => f s x ^ c) 0 L := by
    have hlipf : LipschitzOnWith 1 (fun s => f s x) (Icc 0 L) := by
      refine lipschitz_of_ac_velocity h.length 1 (h.path_ac x hx)
        (v := fun u => f u x * (-2 * (((Real.exp (-u):ℂ) * x * f u x) *
          velocityTransform (ν u) ((Real.exp (-u):ℂ) * x * f u x)))) ?_
      filter_upwards [h.path_deriv x hx, ae_restrict_mem measurableSet_Icc] with u hd hu
      refine ⟨hd, ?_⟩
      have h1 := near_upper (h.near u hu x (sphere_sub r hx))
      have h2 := h.drive_bound hu (sphere_sub r hx) u
      rw [norm_mul, norm_mul, norm_neg, RCLike.norm_ofNat, NNReal.coe_one]
      calc _ ≤ (5/4:ℝ) * (2 * (1/4)) := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    set K : ℝ≥0 := ⟨‖c‖ * (3/4:ℝ)^(a - n - 1), mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)⟩
      with hK
    have hlipp : LipschitzOnWith K (fun w : ℂ => w ^ c) (closedBall (1:ℂ) (1/4)) := by
      have hd (w : ℂ) (hw : w ∈ closedBall (1:ℂ) (1/4)) :
          HasDerivAt (fun w : ℂ => w ^ c) (c * w ^ (c-1)) w := by
        have hw' : ‖w-1‖ ≤ 1/4 := by simpa [dist_eq_norm] using hw
        simpa using (hasDerivAt_id w).cpow_const (c := c) (near_slit hw')
      apply (convex_closedBall (1:ℂ) (1/4)).lipschitzOnWith_of_nnnorm_deriv_le
        (fun w hw => (hd w hw).differentiableAt)
      intro w hw
      have hw' : ‖w-1‖ ≤ 1/4 := by simpa [dist_eq_norm] using hw
      rw [(hd w hw).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_mul]
      have e : c - 1 = ((a - n - 1 : ℝ) : ℂ) := by rw [hcr]; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (near_pow_bound hw' (by linarith)) (norm_nonneg _)
    have hmaps : MapsTo (fun s => f s x) (Icc 0 L) (closedBall (1:ℂ) (1/4)) := fun s hs => by
      simpa [dist_eq_norm] using h.near s hs x (sphere_sub r hx)
    have hcomp := hlipp.comp hlipf hmaps
    exact LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le h.length]; exact hcomp)
  have hinc (θ : ℝ) : f l (circleMap 0 r θ) ^ c - f 0 (circleMap 0 r θ) ^ c =
      ∫ u in (0:ℝ)..l, V u (circleMap 0 r θ) :=
    trajectory_increment h.length (hac _ (h.circle_mem θ)) (hder _ (h.circle_mem θ)) hl
  have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, h.length⟩
  have hslice (u : ℝ) (hu : u ∈ Icc 0 L) :
      Integrable (fun θ => contourWeight r n θ * f u (circleMap 0 r θ) ^ c) angleMeasure := by
    have H := (h.power_analytic hu c).continuousOn.comp_continuous (continuous_circleMap 0 r)
      fun θ => sphere_sub r (h.circle_mem θ)
    exact ((contourWeight_continuous h.radius_pos n).mul H).continuousOn.integrableOn_compact isCompact_Icc
  have hprod : Integrable (fun q : ℝ × ℝ => contourWeight r n q.1 * V q.2 (circleMap 0 r q.1))
      (angleMeasure.prod (volume.restrict (Ioc 0 l))) := by
    have hf : Continuous (fun q : ℝ × ℝ => f (max 0 (min q.2 L)) (circleMap 0 r q.1)) :=
      h.clipped_continuous.comp continuous_swap
    have hz : Continuous (fun q : ℝ × ℝ => v q.2 (circleMap 0 r q.1)) := by
      simp only [hv]
      refine Continuous.mul (Continuous.mul ?_ ((continuous_circleMap _ _).comp continuous_fst)) hf
      fun_prop
    have hpow : Continuous (fun q : ℝ × ℝ => f (max 0 (min q.2 L)) (circleMap 0 r q.1) ^ c) :=
      hf.cpow continuous_const fun q => near_slit (h.near _ (h.clip_mem _) _ (sphere_sub r (h.circle_mem _)))
    have hm (k : ℕ) : Measurable (fun q : ℝ × ℝ => circleMoment (ν q.2) k) :=
      (h.weak ⟨fun ξ => (ξ:ℂ)^k, by fun_prop⟩).comp measurable_snd
    have hvel : Measurable (fun q : ℝ × ℝ => velocityTransform (ν q.2) (v q.2 (circleMap 0 r q.1))) :=
      measurable_velocityTransform (fun q : ℝ × ℝ => ν q.2) hm hz.measurable
        fun q => h.arg_disc (h.clip_mem _) (sphere_sub r (h.circle_mem _))
    have hmeas : Measurable (fun q : ℝ × ℝ => contourWeight r n q.1 * V q.2 (circleMap 0 r q.1)) := by
      simp only [hV]
      exact ((contourWeight_continuous h.radius_pos n).comp continuous_fst).measurable.mul
        ((measurable_const.mul hpow.measurable).mul (measurable_const.mul (hz.measurable.mul hvel)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (‖contourWeight r n 0‖ * C) (ae_of_all _ fun q => ?_)
    rw [norm_mul, contourWeight_norm r n q.1]
    exact mul_le_mul_of_nonneg_left (hVbound _ _ (sphere_sub r (h.circle_mem _))) (norm_nonneg _)
  have key := taylorCoeff_increment h.radius_pos hl.1 (fun u x => f u x ^ c) V
    ((h.power_analytic h0 c).differentiableOn.diffContOnCl_ball Subset.rfl)
    ((h.power_analytic hl c).differentiableOn.diffContOnCl_ball Subset.rfl) n
    (hslice 0 h0) (hslice l hl) hprod hinc
  have hzero : taylorCoeff (fun x => f 0 x ^ c) n = 0 := by
    have e : (fun x => f 0 x ^ c) =ᶠ[𝓝 0] fun _ => (1:ℂ) := by
      filter_upwards [closedBall_mem_nhds (0:ℂ) h.radius_pos] with x hx
      rw [h.initial x hx, one_cpow]
    rw [taylorCoeff_congr e]
    simp [taylorCoeff, iteratedDeriv_const, show n ≠ 0 by omega]
  rw [hzero, sub_zero] at key
  rw [powerCoeff, ← hc, key, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hl.1] at hu
  have huL : u ∈ Icc 0 L := ⟨hu.1, hu.2.trans hl.2⟩
  have h0r : (0:ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self h.radius_pos.le
  have h0d : (0:ℂ) ∈ disc := by simp [disc]
  set E : ℂ → ℂ := fun x => (Real.exp (-u):ℂ) * f u x with hE
  set F : ℂ → ℂ := fun w => 2 * (circleResolvent (ν u) w - 1) with hF
  set H : ℂ → ℂ := fun x => f u x ^ c with hH
  have hEa : AnalyticAt ℂ E 0 := analyticAt_const.mul (h.analytic u huL 0 h0r)
  have hFa : AnalyticAt ℂ F 0 :=
    analyticAt_const.mul ((circleResolvent_analytic (ν u) 0 h0d).sub analyticAt_const)
  have hHa : AnalyticAt ℂ H 0 := h.power_analytic huL c 0 h0r
  have hG : AnalyticOnNhd ℂ (fun x => ((n:ℂ) - a) * (H x * F (x * E x))) (closedBall 0 r) := by
    intro x hx
    have hxE : AnalyticAt ℂ (fun y => y * E y) x :=
      analyticAt_id.mul (analyticAt_const.mul (h.analytic u huL x hx))
    have hmem : x * E x ∈ disc := by
      have e : x * E x = (Real.exp (-u):ℂ) * x * f u x := by rw [hE]; ring
      rw [e]; exact h.arg_disc huL hx
    have hcomp : AnalyticAt ℂ (fun y => F (y * E y)) x :=
      (analyticAt_const.mul ((circleResolvent_analytic (ν u) _ hmem).sub analyticAt_const)).comp_of_eq
        (f := fun y => y * E y) hxE rfl
    exact analyticAt_const.mul ((h.power_analytic huL c x hx).mul hcomp)
  have hsame : (∫ θ, contourWeight r n θ * V u (circleMap 0 r θ) ∂angleMeasure) =
      taylorCoeff (fun x => ((n:ℂ) - a) * (H x * F (x * E x))) n := by
    rw [taylorCoeff_contour h.radius_pos (hG.differentiableOn.diffContOnCl_ball Subset.rfl) n]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hx := sphere_sub r (h.circle_mem θ)
    have e : circleMap 0 r θ * E (circleMap 0 r θ) =
        (Real.exp (-u):ℂ) * circleMap 0 r θ * f u (circleMap 0 r θ) := by rw [hE]; ring
    have hmv := mul_velocityTransform (ν u) (h.arg_disc huL hx)
    simp only [hV, hv, clip_eq huL, hF, hH, e, hmv]
    ring
  dsimp only
  rw [hsame, taylorCoeff_const_mul, taylorCoeff_mul_comp hEa n hFa hHa, sum_range_succ']
  have hF0 : taylorCoeff F 0 = 0 := by simp [hF, circleResolvent]
  rw [hF0, zero_mul, add_zero]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn : k+1 ≤ n := Finset.mem_range.mp hk
  have hFk : taylorCoeff F (k+1) = 2 * circleMoment (ν u) (k+1) := by
    rw [hF, taylorCoeff_const_mul, taylorCoeff_sub (circleResolvent_analytic (ν u) 0 h0d) analyticAt_const,
      circleResolvent_taylor]
    simp [taylorCoeff, iteratedDeriv_const]
  have hHk : (fun x => H x * E x^(k+1)) =ᶠ[𝓝 0]
      fun x => (Real.exp (-u):ℂ)^(k+1) * f u x ^ ((a:ℂ) - ((n-(k+1) : ℕ) : ℂ)) := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) h.radius_pos] with x hx
    have hne : f u x ≠ 0 := slitPlane_ne_zero (near_slit (h.near u huL x hx))
    have e : (a:ℂ) - ((n-(k+1) : ℕ) : ℂ) = c + ((k+1 : ℕ) : ℂ) := by
      rw [hc, Nat.cast_sub hkn]; ring
    rw [e, cpow_add _ _ hne, cpow_natCast]
    simp only [hH, hE, mul_pow]
    ring
  rw [hFk, taylorCoeff_congr hHk, taylorCoeff_const_mul, powerCoeff]
  ring

end PowerFlow

private theorem circleMoment_dirac_one (k : ℕ) : circleMoment (Measure.dirac (1:Circle)) k = 1 := by
  simp [circleMoment]

namespace PowerFlow

variable {L r : ℝ} {f : ℝ → ℂ → ℂ}

/-- The real integrand of the flow whose measures are concentrated at `1`. -/
private def major (f : ℝ → ℂ → ℂ) (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range n, 2 * Real.exp (-u)^(k+1) * ‖powerCoeff f a (n-(k+1)) u‖

private theorem major_nonneg (f : ℝ → ℂ → ℂ) (a : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ major f a n u :=
  sum_nonneg fun _ _ => by positivity

private theorem major_integrable (h : PowerFlow L r f (fun _ => Measure.dirac 1)) (a : ℝ) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : IntervalIntegrable (major f a n) volume s t := by
  apply ContinuousOn.intervalIntegrable
  have hsub : uIcc s t ⊆ Icc 0 L := (ordConnected_Icc).uIcc_subset hs ht
  unfold major
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).pow _)).continuousOn).mul
    ((h.powerCoeff_continuousOn a _).mono hsub).norm

/-- For that flow every coefficient is a nonnegative real number. -/
private theorem dirac_value (h : PowerFlow L r f (fun _ => Measure.dirac 1)) {a : ℝ} (ha : a ≤ 1) (n : ℕ) :
    ∀ l ∈ Icc 0 L, powerCoeff f a n l = (‖powerCoeff f a n l‖ : ℂ) ∧
      (1 ≤ n → ‖powerCoeff f a n l‖ = ((n:ℝ) - a) * ∫ u in (0:ℝ)..l, major f a n u) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by rw [h.powerCoeff_zero a hl]; simp, fun h' => absurd h' (by omega)⟩
    have hna : 0 ≤ (n:ℝ) - a := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hint : 0 ≤ ∫ u in (0:ℝ)..l, major f a n u :=
      intervalIntegral.integral_nonneg hl.1 fun u _ => major_nonneg f a n u
    have e : powerCoeff f a n l = ((((n:ℝ) - a) * ∫ u in (0:ℝ)..l, major f a n u : ℝ) : ℂ) := by
      rw [h.powerCoeff_increment ha hn hl, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
      congr 1
      · push_cast; ring
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hl.1] at hu
      have huL : u ∈ Icc 0 L := ⟨hu.1, hu.2.trans hl.2⟩
      simp only [major, Complex.ofReal_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k+1 ≤ n := Finset.mem_range.mp hk
      have hj := (ih (n-(k+1)) (by omega) u huL).1
      rw [circleMoment_dirac_one, mul_one]
      push_cast
      rw [← hj]
    have hnorm : ‖powerCoeff f a n l‖ = ((n:ℝ) - a) * ∫ u in (0:ℝ)..l, major f a n u := by
      rw [e, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hna hint)]
    exact ⟨by rw [hnorm]; exact e, fun _ => hnorm⟩

/-- The coefficients of the flow at `1` increase with time. -/
theorem dirac_mono (h : PowerFlow L r f (fun _ => Measure.dirac 1)) {a : ℝ} (ha : a ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    ‖powerCoeff f a n s‖ ≤ ‖powerCoeff f a n t‖ := by
  have hsm : s ∈ Icc 0 L := ⟨hs, hst.trans ht⟩
  have htm : t ∈ Icc 0 L := ⟨hs.trans hst, ht⟩
  have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, h.length⟩
  rw [(h.dirac_value ha n s hsm).2 hn, (h.dirac_value ha n t htm).2 hn]
  have hna : 0 ≤ (n:ℝ) - a := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply mul_le_mul_of_nonneg_left _ hna
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.major_integrable a n h0 hsm)
    (h.major_integrable a n hsm htm)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst fun u _ => major_nonneg f a n u)

/-- The flow at `1` dominates every flow, coefficient by coefficient. -/
theorem norm_powerCoeff_le {r' : ℝ} {ν : ℝ → Measure Circle} (h : PowerFlow L r f ν)
    {f₁ : ℝ → ℂ → ℂ} (h₁ : PowerFlow L r' f₁ (fun _ => Measure.dirac 1)) {a : ℝ} (ha : a ≤ 1) (n : ℕ) :
    ∀ l ∈ Icc 0 L, ‖powerCoeff f a n l‖ ≤ ‖powerCoeff f₁ a n l‖ := by
  letI := h.prob
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h.powerCoeff_zero a hl, h₁.powerCoeff_zero a hl]
    have hna : 0 ≤ (n:ℝ) - a := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, h.length⟩
    have hnorm : ‖(n:ℂ) - a‖ = (n:ℝ) - a := by
      have e : (n:ℂ) - a = (((n:ℝ) - a : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg hna]
    rw [h.powerCoeff_increment ha hn hl, (h₁.dirac_value ha n l hl).2 hn, norm_mul, hnorm]
    apply mul_le_mul_of_nonneg_left _ hna
    refine intervalIntegral.norm_integral_le_of_norm_le hl.1 (ae_of_all _ fun u hu => ?_)
      (h₁.major_integrable a n h0 hl)
    have huL : u ∈ Icc 0 L := ⟨hu.1.le, hu.2.trans hl.2⟩
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    have hkn : k+1 ≤ n := Finset.mem_range.mp hk
    have he : ‖(Real.exp (-u):ℂ)‖ = Real.exp (-u) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, he, RCLike.norm_ofNat]
    have hm := circleMoment_norm_le_one (ν u) (k+1)
    calc 2 * ‖circleMoment (ν u) (k+1)‖ * Real.exp (-u)^(k+1) * ‖powerCoeff f a (n-(k+1)) u‖
        ≤ 2 * 1 * Real.exp (-u)^(k+1) * ‖powerCoeff f₁ a (n-(k+1)) u‖ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
            (by positivity)) (ih _ (by omega) u huL) (norm_nonneg _) (by positivity)
      _ = 2 * Real.exp (-u)^(k+1) * ‖powerCoeff f₁ a (n-(k+1)) u‖ := by ring

end PowerFlow
end Springer
