module

public import Springer.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
The upper area bound for the image of an annulus under a map of the exterior class:
the image lies in an ellipse with foci at plus and minus twice a square root of the first coefficient.
-/

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ENNReal
namespace Springer

/-- A unimodular factor can align two complex numbers. -/
theorem exists_unimodular_norm_add (x y : ℂ) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ ‖x + l * y‖ = ‖x‖ + ‖y‖ := by
  refine ⟨Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hx := Complex.norm_mul_exp_arg_mul_I x
  have hy := Complex.norm_mul_exp_arg_mul_I y
  have he : Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * I) * Complex.exp ((y.arg : ℂ) * I)
      = Complex.exp ((x.arg : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h : x + Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * I) * y
      = ((‖x‖ + ‖y‖ : ℝ) : ℂ) * Complex.exp ((x.arg : ℂ) * I) := by
    rw [Complex.ofReal_add]
    linear_combination (-1 : ℂ) * hx + (-(Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * I))) * hy
      + (‖y‖ : ℂ) * he
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The ellipse inequality from the two focal distances. -/
theorem ellipse_ineq {x y a d p q : ℝ} (hd : 0 ≤ d) (hda : d < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p ^ 2 = (x + d) ^ 2 + y ^ 2) (hq2 : q ^ 2 = (x - d) ^ 2 + y ^ 2) (hs : p + q ≤ 2 * a) :
    (a ^ 2 - d ^ 2) * x ^ 2 + a ^ 2 * y ^ 2 ≤ a ^ 2 * (a ^ 2 - d ^ 2) := by
  have ha : 0 < a := lt_of_le_of_lt hd hda
  have h1 : a * q ≤ a ^ 2 - d * x := by
    have h0 : p ≤ 2 * a - q := by linarith
    have h2 : p ^ 2 ≤ (2 * a - q) ^ 2 := pow_le_pow_left₀ hp h0 2
    nlinarith [h2, hp2, hq2]
  have h3 : (a * q) ^ 2 ≤ (a ^ 2 - d * x) ^ 2 := pow_le_pow_left₀ (mul_nonneg ha.le hq) h1 2
  rw [mul_pow, hq2] at h3
  nlinarith [h3]

/-- The real-linear map carrying the closed unit disk onto a rotated ellipse. -/
def ellipseMap (w : ℂ) (a e : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ w).comp
    ((a • Complex.reLm).smulRight (1 : ℂ) + (e • Complex.imLm).smulRight I)

theorem ellipseMap_apply (w : ℂ) (a e : ℝ) (z : ℂ) :
    ellipseMap w a e z = w * (((a * z.re : ℝ) : ℂ) + ((e * z.im : ℝ) : ℂ) * I) := by
  simp [ellipseMap, Complex.real_smul]

theorem det_ellipseMap (w : ℂ) (a e : ℝ) :
    LinearMap.det (ellipseMap w a e) = Complex.normSq w * (a * e) := by
  have h1 : LinearMap.det (LinearMap.mulLeft ℝ w) = Complex.normSq w := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have h2 : LinearMap.det ((a • Complex.reLm).smulRight (1 : ℂ) + (e • Complex.imLm).smulRight I)
      = a * e := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [ellipseMap, LinearMap.det_comp, h1, h2]

/-- Points whose focal distances add to at most `2 a` lie in the image of the unit disk. -/
theorem mem_image_ellipseMap {w c : ℂ} {a : ℝ} (hca : 2 * ‖c‖ < a)
    (h : ‖w - 2 * c‖ + ‖w + 2 * c‖ ≤ 2 * a) :
    w ∈ ellipseMap (Complex.exp ((c.arg : ℂ) * I)) a (Real.sqrt (a ^ 2 - (2 * ‖c‖) ^ 2)) ''
      Metric.closedBall 0 1 := by
  set o := Complex.exp ((c.arg : ℂ) * I) with ho
  have hon : ‖o‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ho0 : o ≠ 0 := Complex.exp_ne_zero _
  have hc : (‖c‖ : ℂ) * o = c := Complex.norm_mul_exp_arg_mul_I c
  set d : ℝ := 2 * ‖c‖ with hd
  set v := w / o with hv
  have hw : w = o * v := by rw [hv, mul_div_cancel₀ w ho0]
  have h2c : 2 * c = o * (d : ℂ) := by
    rw [hd]; push_cast; linear_combination (-2 : ℂ) * hc
  have hm : ‖w - 2 * c‖ = ‖v - (d : ℂ)‖ := by
    rw [h2c, hw, ← mul_sub, norm_mul, hon, one_mul]
  have hpl : ‖w + 2 * c‖ = ‖v + (d : ℂ)‖ := by
    rw [h2c, hw, ← mul_add, norm_mul, hon, one_mul]
  have hd0 : 0 ≤ d := by positivity
  have ha : 0 < a := lt_of_le_of_lt hd0 hca
  have hp2 : ‖v + (d : ℂ)‖ ^ 2 = (v.re + d) ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hq2 : ‖v - (d : ℂ)‖ ^ 2 = (v.re - d) ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hin := ellipse_ineq hd0 hca (norm_nonneg _) (norm_nonneg _) hp2 hq2
    (by rw [← hm, ← hpl, add_comm]; exact h)
  have hee : 0 < a ^ 2 - d ^ 2 := by nlinarith
  set e := Real.sqrt (a ^ 2 - d ^ 2) with he
  have he0 : 0 < e := Real.sqrt_pos.mpr hee
  have he2 : e ^ 2 = a ^ 2 - d ^ 2 := Real.sq_sqrt hee.le
  refine ⟨⟨v.re / a, v.im / e⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have hsq : ‖(⟨v.re / a, v.im / e⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      have hk : (v.re / a) ^ 2 + (v.im / e) ^ 2 ≤ 1 := by
        rw [div_pow, div_pow, he2, div_add_div _ _ (pow_pos ha 2).ne' hee.ne',
          div_le_one (mul_pos (pow_pos ha 2) hee)]
        nlinarith [hin]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [pow_two] using hk
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  · rw [ellipseMap_apply]
    have h1 : a * (v.re / a) = v.re := by field_simp
    have h2 : e * (v.im / e) = v.im := by field_simp
    simp only [h1, h2, Complex.re_add_im]
    exact hw.symm

/-- Maximum principle for the sum of the two focal distances on an annulus. -/
theorem focal_sum_le_on_annulus {g : ℂ → ℂ} (hg : Sigma g) {r R K : ℝ} (hr : 1 < r) (c : ℂ)
    (hK : ∀ z : ℂ, ‖z‖ = r ∨ ‖z‖ = R → ‖g z - 2 * c‖ + ‖g z + 2 * c‖ ≤ K)
    {z : ℂ} (hz : r < ‖z‖ ∧ ‖z‖ < R) : ‖g z - 2 * c‖ + ‖g z + 2 * c‖ ≤ K := by
  obtain ⟨l, hl, heq⟩ := exists_unimodular_norm_add (g z - 2 * c) (g z + 2 * c)
  rw [← heq]
  set U : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUb : Bornology.IsBounded U :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun w hw => mem_closedBall_zero_iff.mpr hw.2.le)
  have hcl : closure U ⊆ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hd : DifferentiableOn ℂ (fun w => (g w - 2 * c) + l * (g w + 2 * c)) (closure U) := by
    intro w hw
    have hwe : w ∈ exterior := lt_of_lt_of_le hr (hcl hw).1
    have hgw : DifferentiableAt ℂ g w := (hg.analytic w hwe).differentiableAt
    exact ((hgw.sub_const _).add ((hgw.add_const _).const_mul _)).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => (g w - 2 * c) + l * (g w + 2 * c)) hUb hd.diffContOnCl ?_ (subset_closure hz)
  intro w hw
  rw [hUo.frontier_eq] at hw
  have hb := hcl hw.1
  have hside : ‖w‖ = r ∨ ‖w‖ = R := by
    rcases hb.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases hb.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    exact absurd ⟨h1, h2⟩ hw.2
  calc ‖(g w - 2 * c) + l * (g w + 2 * c)‖
      ≤ ‖g w - 2 * c‖ + ‖l * (g w + 2 * c)‖ := norm_add_le _ _
    _ = ‖g w - 2 * c‖ + ‖g w + 2 * c‖ := by rw [norm_mul, hl, one_mul]
    _ ≤ K := hK w hside

/-- The focal sum on a large circle, from the decay of the remainder after two Laurent terms. -/
theorem focal_sum_le_on_circle {gz z c b : ℂ} {R M : ℝ} (hR : 0 < R) (hz : ‖z‖ = R)
    (hc : c ^ 2 = b) (hT : ‖gz - z - b / z‖ ≤ M / R ^ 2) :
    ‖gz - 2 * c‖ + ‖gz + 2 * c‖ ≤ 2 * (R + ‖b‖ / R + M / R ^ 2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hz ▸ hR)
  have hm : gz - 2 * c = (z - c) ^ 2 / z + (gz - z - b / z) := by
    rw [← hc]; field_simp; ring
  have hp : gz + 2 * c = (z + c) ^ 2 / z + (gz - z - b / z) := by
    rw [← hc]; field_simp; ring
  have h1 : ‖gz - 2 * c‖ ≤ ‖z - c‖ ^ 2 / R + M / R ^ 2 := by
    rw [hm]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hT)
    rw [norm_div, norm_pow, hz]
  have h2 : ‖gz + 2 * c‖ ≤ ‖z + c‖ ^ 2 / R + M / R ^ 2 := by
    rw [hp]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hT)
    rw [norm_div, norm_pow, hz]
  have hpar : ‖z - c‖ ^ 2 + ‖z + c‖ ^ 2 = 2 * (R ^ 2 + ‖b‖) := by
    have hcb : ‖b‖ = ‖c‖ ^ 2 := by rw [← hc, norm_pow]
    rw [← hz, hcb]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  have hsum : ‖z - c‖ ^ 2 / R + ‖z + c‖ ^ 2 / R = 2 * (R + ‖b‖ / R) := by
    rw [← add_div, hpar]; field_simp
  linarith

/-- The elementary estimate for the area of the ellipse. -/
theorem ellipse_area_estimate {R β M a : ℝ} (hR : 1 ≤ R) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (ha : a = R + β / R + M / R ^ 2) (h4 : 4 * β < a ^ 2) :
    a * Real.sqrt (a ^ 2 - 4 * β) ≤ R ^ 2 + ((β + M) ^ 2 + 2 * M) / R := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have ha0 : 0 < a := by rw [ha]; positivity
  have hs : Real.sqrt (a ^ 2 - 4 * β) ≤ a - 2 * β / a := by
    refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ ha0]; nlinarith
    · have h : (a - 2 * β / a) ^ 2 = a ^ 2 - 4 * β + (2 * β / a) ^ 2 := by
        field_simp; ring
      rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 : a * Real.sqrt (a ^ 2 - 4 * β) ≤ a ^ 2 - 2 * β := by
    refine (mul_le_mul_of_nonneg_left hs ha0.le).trans (le_of_eq ?_)
    field_simp
  refine h1.trans ?_
  set t := R⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hR
  have hexp : a ^ 2 - 2 * β
      = R ^ 2 + (β ^ 2 * t ^ 2 + 2 * β * M * t ^ 3 + M ^ 2 * t ^ 4 + 2 * M * t) := by
    rw [ha, ht]; field_simp; ring
  rw [hexp, div_eq_mul_inv, ← ht]
  have p2 : t ^ 2 ≤ t := pow_le_of_le_one ht0 ht1 two_ne_zero
  have p3 : t ^ 3 ≤ t := pow_le_of_le_one ht0 ht1 three_ne_zero
  have p4 : t ^ 4 ≤ t := pow_le_of_le_one ht0 ht1 four_ne_zero
  have q2 := mul_le_mul_of_nonneg_left p2 (sq_nonneg β)
  have q3 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ 2 * β * M by positivity)
  have q4 := mul_le_mul_of_nonneg_left p4 (sq_nonneg M)
  nlinarith [q2, q3, q4]

/-- Upper bound for the area of the image of an annulus: `π R² + O(1/R)`. -/
theorem volume_image_annulus_le {g : ℂ → ℂ} (hg : Sigma g)
    (h2 : ∀ r : ℝ, 1 < r → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, r ≤ ‖z‖ →
      ‖g z - z - forwardCoeff g 1 / z‖ ≤ M / ‖z‖ ^ 2)
    {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      volume (g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) ≤ ENNReal.ofReal (Real.pi * R ^ 2 + C / R) := by
  obtain ⟨M, hM, hT⟩ := h2 r hr
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (forwardCoeff g 1) (n := 2) two_pos
  set β := ‖forwardCoeff g 1‖ with hβ
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hcβ : ‖c‖ ^ 2 = β := by rw [hβ, ← hc, norm_pow]
  have hsph : Metric.sphere (0 : ℂ) r ⊆ exterior := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    change 1 < ‖w‖
    rw [hw]; exact hr
  have hcont : ContinuousOn (fun w => ‖g w - 2 * c‖ + ‖g w + 2 * c‖) (Metric.sphere (0 : ℂ) r) := by
    have hgc : ContinuousOn g (Metric.sphere (0 : ℂ) r) := hg.analytic.continuousOn.mono hsph
    exact (hgc.sub continuousOn_const).norm.add (hgc.add continuousOn_const).norm
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont
  refine ⟨Real.pi * ((β + M) ^ 2 + 2 * M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (‖c‖ + 1),
    eventually_ge_atTop (r + 1), eventually_ge_atTop B] with R hR1 hRc hRr hRB
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  set a := R + β / R + M / R ^ 2 with ha
  have hβR : 0 ≤ β / R := by positivity
  have hMR : 0 ≤ M / R ^ 2 := by positivity
  have haR : R ≤ a := by rw [ha]; linarith
  have hca : 2 * ‖c‖ < a := by
    have h1 : 2 * ‖c‖ < R + β / R := by
      have hsq : 0 < (R - ‖c‖) ^ 2 := by
        have : 0 < R - ‖c‖ := by linarith
        positivity
      have e : R + β / R = (R ^ 2 + β) / R := by field_simp
      rw [e, lt_div_iff₀ hR0]
      nlinarith [hsq, hcβ]
    rw [ha]; linarith
  have hsub : g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ⊆
      ellipseMap (Complex.exp ((c.arg : ℂ) * I)) a (Real.sqrt (a ^ 2 - (2 * ‖c‖) ^ 2)) ''
        Metric.closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_image_ellipseMap hca (focal_sum_le_on_annulus hg hr c ?_ hz)
    intro w hw
    rcases hw with hw | hw
    · have h := hB w (mem_sphere_zero_iff_norm.mpr hw)
      have h' := (Real.le_norm_self _).trans h
      linarith
    · have hrw : r ≤ ‖w‖ := by rw [hw]; linarith
      have h := hT w hrw
      rw [hw] at h
      exact focal_sum_le_on_circle hR0 hw hc h
  refine (measure_mono hsub).trans ?_
  have h4 : (2 * ‖c‖) ^ 2 = 4 * β := by rw [mul_pow, hcβ]; norm_num
  have h4a : 4 * β < a ^ 2 := by
    rw [← h4]; exact pow_lt_pow_left₀ hca (by positivity) two_ne_zero
  have hest := ellipse_area_estimate hR1 hβ0 hM ha h4a
  have hns : Complex.normSq (Complex.exp ((c.arg : ℂ) * I)) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
  have ha0 : 0 ≤ a := hR0.le.trans haR
  have hpiE : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [Measure.addHaar_image_linearMap, det_ellipseMap, hns, one_mul, h4,
    abs_of_nonneg (mul_nonneg ha0 (Real.sqrt_nonneg _)), Complex.volume_closedBall,
    ENNReal.ofReal_one, one_pow, one_mul, hpiE,
    ← ENNReal.ofReal_mul (mul_nonneg ha0 (Real.sqrt_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hpi := mul_le_mul_of_nonneg_right hest Real.pi_pos.le
  refine hpi.trans (le_of_eq ?_)
  ring

end Springer
