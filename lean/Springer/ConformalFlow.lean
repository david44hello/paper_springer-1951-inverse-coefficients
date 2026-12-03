module

public import Springer.ConformalBasic
public import Springer.ConformalMontel

set_option backward.proofsInPublic true
@[expose] public section

/-!
Estimates for normalized evolution families of disk maps, and the proof that such a family satisfies
the Loewner differential equation.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace Springer

/-- Locally bounded holomorphic sequences on `U` have locally uniformly convergent subsequences. -/
def MontelOn (U : Set ℂ) : Prop :=
  ∀ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) U) →
    (∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M) →
    ∃ (ν : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ν ∧
      TendstoLocallyUniformlyOn (fun n => F (ν n)) f atTop U ∧ DifferentiableOn ℂ f U

theorem disc_isOpen : IsOpen disc := Metric.isOpen_ball

theorem mem_disc_iff {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem zero_mem_disk : (0:ℂ) ∈ disc := mem_disc_iff.2 (by simp)

theorem disc_isPreconnected : IsPreconnected disc := (convex_ball (0:ℂ) 1).isPreconnected

theorem DiskMap.differentiableOn {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) :
    DifferentiableOn ℂ f disc := h.analytic.differentiableOn

theorem DiskMap.norm_le {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) {z : ℂ} (hz : z ∈ disc) :
    ‖f z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball (R := 1) h.differentiableOn
    (fun _ hw => ball_subset_closedBall (h.maps hw)) h.fixed_zero (mem_disc_iff.1 hz)

theorem dslope_zero_eq_div {f : ℂ → ℂ} (h0 : f 0 = 0) {y : ℂ} (hy : y ≠ 0) :
    dslope f 0 y = f y / y := by
  rw [dslope_of_ne _ hy, slope_def_field, h0, sub_zero, sub_zero]

theorem DiskMap.differentiableOn_dslope {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) :
    DifferentiableOn ℂ (dslope f 0) disc :=
  (Complex.differentiableOn_dslope (disc_isOpen.mem_nhds zero_mem_disk)).2 h.differentiableOn

theorem DiskMap.norm_dslope_le {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) {z : ℂ} (hz : z ∈ disc) :
    ‖dslope f 0 z‖ ≤ 1 := by
  have hm : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    intro y hy
    rw [h.fixed_zero]
    exact ball_subset_closedBall (h.maps hy)
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) h.differentiableOn hm hz

/-- Quantitative Schwarz lemma: `f w / w` is close to `1` when the derivative at `0` is. -/
theorem DiskMap.norm_one_sub_dslope_le {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) (ha0 : 0 < a)
    (ha1 : a ≤ 1) {w : ℂ} (hw : w ∈ disc) :
    ‖1 - dslope f 0 w‖ ≤ (1 - a) * ((1 + ‖w‖) / (1 - ‖w‖)) := by
  have hg := h.differentiableOn_dslope
  have hg0 : dslope f 0 0 = (a:ℂ) := by rw [dslope_same]; exact h.at_origin.deriv
  have hr : ‖w‖ < 1 := mem_disc_iff.1 hw
  have hconst : (∃ z ∈ disc, ‖dslope f 0 z‖ = 1) → a = 1 ∧ dslope f 0 w = 1 := by
    rintro ⟨z, hz, h1⟩
    have hmax : IsMaxOn (norm ∘ dslope f 0) disc z := isMaxOn_iff.2 fun y hy => by
      simpa [h1] using h.norm_dslope_le hy
    have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm disc_isPreconnected disc_isOpen
      hg hz hmax
    have e0 : dslope f 0 0 = dslope f 0 z := hc zero_mem_disk
    have ew : dslope f 0 w = dslope f 0 z := hc hw
    rw [hg0] at e0
    have ha : a = 1 := by
      have := congrArg norm e0
      rwa [h1, Complex.norm_real, Real.norm_of_nonneg ha0.le] at this
    exact ⟨ha, by rw [ew, ← e0, ha, Complex.ofReal_one]⟩
  rcases ha1.lt_or_eq with ha | ha
  swap
  · have h1 := (hconst ⟨0, zero_mem_disk, by rw [hg0, ha]; simp⟩).2
    rw [h1, ha]; simp
  have hlt : ∀ z ∈ disc, ‖dslope f 0 z‖ < 1 := fun z hz =>
    (h.norm_dslope_le hz).lt_of_ne fun h1 => ha.ne (hconst ⟨z, hz, h1⟩).1
  set g := dslope f 0 with hgdef
  have hden : ∀ z ∈ disc, 1 - (a:ℂ) * g z ≠ 0 := by
    intro z hz h0
    have h1 : ‖(a:ℂ) * g z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt (hlt z hz)
    rw [sub_eq_zero] at h0
    rw [← h0, norm_one] at h1
    exact lt_irrefl _ h1
  let k : ℂ → ℂ := fun z => (g z - a) / (1 - a * g z)
  have hk : DifferentiableOn ℂ k disc :=
    (hg.sub_const _).div ((differentiableOn_const _).sub (hg.const_mul _)) hden
  have hk0 : k 0 = 0 := by simp [k, hg0]
  have hkm : MapsTo k (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    show ‖(g z - a) / (1 - a * g z)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm]
    have hs : Complex.normSq (g z) < 1 := by
      rw [← Complex.sq_norm]; exact pow_lt_one₀ (norm_nonneg _) (hlt z hz) two_ne_zero
    have key : Complex.normSq (1 - a * g z) - Complex.normSq (g z - a)
        = (1 - a^2) * (1 - Complex.normSq (g z)) := by
      simp [Complex.normSq_apply]; ring
    have : 0 ≤ (1 - a^2) * (1 - Complex.normSq (g z)) :=
      mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hkw : ‖k w‖ ≤ ‖w‖ := Complex.norm_le_norm_of_mapsTo_ball (R := 1) hk hkm hk0 hr
  have hid : (1 - g w) * (1 + a * k w) = (1 - a) * (1 - k w) := by
    have hkdef : k w * (1 - a * g w) = g w - a := div_mul_cancel₀ _ (hden w hw)
    linear_combination hkdef
  have hak : ‖(a:ℂ) * k w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hkw
  have hlow : 1 - ‖w‖ ≤ ‖1 + (a:ℂ) * k w‖ := by
    have := norm_sub_norm_le (1:ℂ) (-((a:ℂ) * k w))
    rw [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have hup : ‖1 - k w‖ ≤ 1 + ‖w‖ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h1a : (0:ℝ) ≤ 1 - a := by linarith
  have h1r : (0:ℝ) < 1 - ‖w‖ := by linarith
  have hna : ‖(1:ℂ) - a‖ = 1 - a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg h1a]
  have hn := congrArg norm hid
  rw [norm_mul, norm_mul, hna] at hn
  rw [← mul_div_assoc, le_div_iff₀ h1r]
  calc ‖1 - g w‖ * (1 - ‖w‖) ≤ ‖1 - g w‖ * ‖1 + (a:ℂ) * k w‖ :=
        mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = (1 - a) * ‖1 - k w‖ := hn
    _ ≤ (1 - a) * (1 + ‖w‖) := mul_le_mul_of_nonneg_left hup (by linarith)

theorem disk_exists_radius {K : Set ℂ} (hK : K ⊆ disc) (hc : IsCompact K) :
    ∃ r : ℝ, r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, by simp⟩
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  exact ⟨‖x‖, mem_disc_iff.1 (hK hx), fun z hz => isMaxOn_iff.1 hmax z hz⟩

/-- Vitali's theorem on the disk, with the values prescribed along moving points. -/
theorem disk_vitali (hM : MontelOn disc) {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) disc)
    (hb : ∀ K ⊆ disc, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M)
    {S : Set ℂ} (hS : S ⊆ disc) (hacc : ∃ᶠ z in 𝓝[≠] (0:ℂ), z ∈ S) {v : ℂ → ℂ}
    (hv : ∀ s ∈ S, ∃ a : ℕ → ℂ, (∀ n, a n ∈ disc) ∧ Tendsto a atTop (𝓝 s) ∧
      Tendsto (fun n => F n (a n)) atTop (𝓝 (v s))) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ (∀ s ∈ S, f s = v s) ∧
      ∀ z ∈ disc, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
  have sub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (ms : ℕ → ℕ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g disc ∧ (∀ s ∈ S, g s = v s) ∧
      ∀ z ∈ disc, Tendsto (fun n => F (ns (ms n)) z) atTop (𝓝 (g z)) := by
    intro ns hns
    obtain ⟨ν, g, hν, hlu, hg⟩ := hM (fun n => F (ns n)) (fun n => hd _)
      (fun K hK hc => by
        obtain ⟨M, hbound⟩ := hb K hK hc
        exact ⟨M, fun n => hbound _⟩)
    refine ⟨ν, g, hg, fun s hs => ?_, fun z hz => hlu.tendsto_at hz⟩
    obtain ⟨a, had, ha, hFa⟩ := hv s hs
    have hidx : Tendsto (fun n => ns (ν n)) atTop atTop := hns.comp hν.tendsto_atTop
    have h1 : Tendsto (fun n => F (ns (ν n)) (a (ns (ν n)))) atTop (𝓝 (g s)) :=
      hlu.tendsto_comp (hg.continuousOn s (hS hs)) (hS hs)
        (tendsto_nhdsWithin_iff.2 ⟨ha.comp hidx, Eventually.of_forall fun n => had _⟩)
    exact tendsto_nhds_unique h1 (hFa.comp hidx)
  obtain ⟨_, f, hf, hfv, _⟩ := sub id tendsto_id
  refine ⟨f, hf, hfv, fun z hz => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, g, hg, hgv, hlim⟩ := sub ns hns
  have heq : EqOn g f disc :=
    (hg.analyticOnNhd disc_isOpen).eqOn_of_preconnected_of_frequently_eq
      (hf.analyticOnNhd disc_isOpen) disc_isPreconnected zero_mem_disk
      (hacc.mono fun s hs => (hgv s hs).trans (hfv s hs).symm)
  exact ⟨ms, by rw [← heq hz]; exact hlim z hz⟩

/-- A sequence of nonzero points of the disk that tends to `0`. -/
def diskProbe (k : ℕ) : ℂ := ((1 / ((k:ℝ)+2) : ℝ) : ℂ)

theorem diskProbe_mem (k : ℕ) : diskProbe k ∈ disc := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hden : (0:ℝ) < (k:ℝ)+2 := by linarith
  have hpos : (0:ℝ) ≤ 1 / ((k:ℝ)+2) := (div_pos one_pos hden).le
  rw [mem_disc_iff, diskProbe, Complex.norm_real, Real.norm_of_nonneg hpos, div_lt_one hden]
  linarith

theorem diskProbe_ne (k : ℕ) : diskProbe k ≠ 0 := by
  have hk : (0:ℝ) < 1 / ((k:ℝ)+2) := by positivity
  exact Complex.ofReal_ne_zero.2 hk.ne'

theorem diskProbe_tendsto : Tendsto diskProbe atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
  rw [Complex.ofReal_zero] at h2
  exact h2

/-- The images of the probe points under a disk map accumulate at `0`. -/
theorem DiskMap.frequently_mem {f : ℂ → ℂ} {a : ℝ} (h : DiskMap f a) {S : Set ℂ}
    (hS : ∀ k, f (diskProbe k) ∈ S) : ∃ᶠ z in 𝓝[≠] (0:ℂ), z ∈ S := by
  have hlim : Tendsto (fun k => f (diskProbe k)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k h0 => diskProbe_ne k ?_⟩
    · have hc := (h.analytic 0 zero_mem_disk).continuousAt.tendsto
      rw [h.fixed_zero] at hc
      exact hc.comp diskProbe_tendsto
    · have h0' : f (diskProbe k) = f 0 := by rw [h.fixed_zero]; exact h0
      exact h.univalent (diskProbe_mem k) zero_mem_disk h0'
  exact hlim.frequently (Eventually.of_forall hS).frequently

theorem DiskEvolution.norm_sub_le {T : ℝ} {φ : ℝ → ℂ → ℂ} {χ : ℝ → ℝ → ℂ → ℂ}
    (h : DiskEvolution T φ χ) {z : ℂ} (hz : z ∈ disc) {l m : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m)
    (hm : m ≤ T) : ‖φ m z - φ l z‖ ≤ ‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)) * (m - l) := by
  have hmap := h.map l ⟨hl, hlm.trans hm⟩
  have hwz : ‖φ l z‖ ≤ ‖z‖ := hmap.norm_le hz
  have hw : φ l z ∈ disc := hmap.maps hz
  have hχ := h.transition l m hl hlm hm
  have ha1 : Real.exp (l-m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hest := hχ.norm_one_sub_dslope_le (Real.exp_pos _) ha1 hw
  have hz1 : ‖z‖ < 1 := mem_disc_iff.1 hz
  have hdiff : φ m z - φ l z = -(φ l z * (1 - dslope (χ l m) 0 (φ l z))) := by
    have hs := sub_smul_dslope (χ l m) 0 (φ l z)
    rw [sub_zero, hχ.fixed_zero, sub_zero, smul_eq_mul] at hs
    have hc : φ m z = χ l m (φ l z) := h.comp l m hl hlm hm hz
    rw [hc]
    linear_combination -hs
  rw [hdiff, norm_neg, norm_mul]
  have hfr : (1 + ‖φ l z‖) / (1 - ‖φ l z‖) ≤ (1 + ‖z‖) / (1 - ‖z‖) :=
    div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
  have hexp : 1 - Real.exp (l-m) ≤ m - l := by
    have := Real.add_one_le_exp (l-m); linarith
  have h1 : ‖1 - dslope (χ l m) 0 (φ l z)‖ ≤ (m - l) * ((1 + ‖z‖) / (1 - ‖z‖)) :=
    hest.trans (mul_le_mul hexp hfr (div_nonneg (by positivity) (by linarith)) (by linarith))
  calc ‖φ l z‖ * ‖1 - dslope (χ l m) 0 (φ l z)‖
      ≤ ‖z‖ * ((m - l) * ((1 + ‖z‖) / (1 - ‖z‖))) :=
        mul_le_mul hwz h1 (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

theorem DiskEvolution.lipschitzOnWith {T : ℝ} {φ : ℝ → ℂ → ℂ} {χ : ℝ → ℝ → ℂ → ℂ}
    (h : DiskEvolution T φ χ) {z : ℂ} (hz : z ∈ disc) :
    LipschitzOnWith (Real.toNNReal (‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)))) (fun l => φ l z) (Icc 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hz1 : ‖z‖ < 1 := mem_disc_iff.1 hz
  have hC : 0 ≤ ‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) (by linarith))
  rw [Real.coe_toNNReal _ hC, dist_eq_norm, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h.norm_sub_le hz hx.1 hxy hy.2
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h.norm_sub_le hz hy.1 hxy hx.2

/-- The difference quotient of the transition maps between the times `l` and `m`. -/
private def flowQuot (χ : ℝ → ℝ → ℂ → ℂ) (l m : ℝ) (w : ℂ) : ℂ :=
  (1 - dslope (χ l m) 0 w) / ((m - l : ℝ) : ℂ)

section Quotient
variable {T : ℝ} {φ : ℝ → ℂ → ℂ} {χ : ℝ → ℝ → ℂ → ℂ} (h : DiskEvolution T φ χ)
  {l m : ℝ} (hl : 0 ≤ l) (hlm : l < m) (hm : m ≤ T)
include h hl hlm hm

private theorem flowQuot_differentiableOn : DifferentiableOn ℂ (flowQuot χ l m) disc :=
  ((differentiableOn_const _).sub
    (h.transition l m hl hlm.le hm).differentiableOn_dslope).div_const _

private theorem flowQuot_norm_le {w : ℂ} (hw : w ∈ disc) :
    ‖flowQuot χ l m w‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have ha1 : Real.exp (l-m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hest := (h.transition l m hl hlm.le hm).norm_one_sub_dslope_le (Real.exp_pos _) ha1 hw
  have hw1 : ‖w‖ < 1 := mem_disc_iff.1 hw
  have hexp : 1 - Real.exp (l-m) ≤ m - l := by
    have := Real.add_one_le_exp (l-m); linarith
  have hF : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) := div_nonneg (by positivity) (by linarith)
  have ht : (0:ℝ) < m - l := by linarith
  rw [flowQuot, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht,
    mul_comm _ (m - l)]
  exact hest.trans (mul_le_mul_of_nonneg_right hexp hF)

private theorem flowQuot_re_nonneg {w : ℂ} (hw : w ∈ disc) : 0 ≤ (flowQuot χ l m w).re := by
  have hg := (h.transition l m hl hlm.le hm).norm_dslope_le hw
  have hre := (Complex.re_le_norm (dslope (χ l m) 0 w)).trans hg
  rw [flowQuot, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  exact div_nonneg (by linarith) (by linarith)

private theorem flowQuot_zero :
    flowQuot χ l m 0 = (((m - l)⁻¹ * (1 - Real.exp (-(m - l))) : ℝ) : ℂ) := by
  have hg : dslope (χ l m) 0 0 = (Real.exp (l-m) : ℂ) := by
    rw [dslope_same]; exact (h.transition l m hl hlm.le hm).at_origin.deriv
  rw [flowQuot, hg, neg_sub]
  push_cast
  ring

private theorem flowQuot_slope {z : ℂ} (hz : z ∈ disc) :
    (m - l)⁻¹ • (φ m z - φ l z) = -(φ l z) * flowQuot χ l m (φ l z) := by
  have hχ := h.transition l m hl hlm.le hm
  have hs := sub_smul_dslope (χ l m) 0 (φ l z)
  rw [sub_zero, hχ.fixed_zero, sub_zero, smul_eq_mul] at hs
  have hc : φ m z = χ l m (φ l z) := h.comp l m hl hlm.le hm hz
  rw [Complex.real_smul, flowQuot, hc, ← hs, Complex.ofReal_inv]
  ring

end Quotient

/-- A function with value `1` at `0` and nonnegative real part has positive real part. -/
private theorem re_pos_of_re_nonneg {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) (h0 : f 0 = 1)
    (hre : ∀ z ∈ disc, 0 ≤ (f z).re) {z : ℂ} (hz : z ∈ disc) : 0 < (f z).re := by
  refine (hre z hz).lt_of_ne fun hz0 => ?_
  have he : DifferentiableOn ℂ (fun y => Complex.exp (-f y)) disc := hf.neg.cexp
  have hmax : IsMaxOn (norm ∘ fun y => Complex.exp (-f y)) disc z := isMaxOn_iff.2 fun y hy => by
    show ‖Complex.exp (-f y)‖ ≤ ‖Complex.exp (-f z)‖
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.neg_re, ← hz0]
    simpa using hre y hy
  have hc : Complex.exp (-f 0) = Complex.exp (-f z) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm disc_isPreconnected disc_isOpen he hz hmax
      zero_mem_disk
  have hn := congrArg norm hc
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, h0, ← hz0] at hn
  simp at hn

/-- The transition maps of a fixed time step depend continuously on the starting time. -/
private theorem continuousOn_transition (hM : MontelOn disc) {T t : ℝ} {φ : ℝ → ℂ → ℂ}
    {χ : ℝ → ℝ → ℂ → ℂ} (h : DiskEvolution T φ χ) (ht : 0 < t) {z : ℂ} (hz : z ∈ disc) :
    ContinuousOn (fun l => dslope (χ l (l+t)) 0 z) (Icc 0 (T - t)) := by
  intro l hl
  refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := tendsto_nhdsWithin_iff.1 hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx2
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set y : ℕ → ℝ := fun n => x (n+N) with hy
  have hymem : ∀ n, y n ∈ Icc 0 (T - t) := fun n => hN _ (Nat.le_add_left _ _)
  have hylim : Tendsto y atTop (𝓝 l) := hx1.comp (tendsto_add_atTop_nat N)
  have hbase : ∀ n, y n ∈ Icc 0 T := fun n => ⟨(hymem n).1, by linarith [(hymem n).2]⟩
  have hshift : ∀ n, y n + t ∈ Icc 0 T := fun n =>
    ⟨by linarith [(hymem n).1], by linarith [(hymem n).2]⟩
  have hlbase : l ∈ Icc 0 T := ⟨hl.1, by linarith [hl.2]⟩
  have hlshift : l + t ∈ Icc 0 T := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have htr : ∀ n, DiskMap (χ (y n) (y n + t)) (Real.exp (y n - (y n + t))) := fun n =>
    h.transition _ _ (hymem n).1 (by linarith) (hshift n).2
  have htrl : DiskMap (χ l (l+t)) (Real.exp (l - (l+t))) :=
    h.transition _ _ hl.1 (by linarith) hlshift.2
  have hmap := h.map l hlbase
  have hS : (φ l '' (disc \ {0})) ⊆ disc := by
    rintro _ ⟨u, hu, rfl⟩; exact hmap.maps hu.1
  have hacc : ∃ᶠ w in 𝓝[≠] (0:ℂ), w ∈ φ l '' (disc \ {0}) :=
    hmap.frequently_mem fun k => ⟨diskProbe k, ⟨diskProbe_mem k, diskProbe_ne k⟩, rfl⟩
  have hv : ∀ s ∈ φ l '' (disc \ {0}), ∃ a : ℕ → ℂ, (∀ n, a n ∈ disc) ∧ Tendsto a atTop (𝓝 s) ∧
      Tendsto (fun n => dslope (χ (y n) (y n + t)) 0 (a n)) atTop
        (𝓝 (dslope (χ l (l+t)) 0 s)) := by
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    have hpath := (h.lipschitzOnWith hu).continuousOn
    have h1 : Tendsto (fun n => φ (y n) u) atTop (𝓝 (φ l u)) :=
      (hpath l hlbase).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hylim, Eventually.of_forall hbase⟩)
    have h2 : Tendsto (fun n => φ (y n + t) u) atTop (𝓝 (φ (l+t) u)) :=
      (hpath (l+t) hlshift).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hylim.add_const t, Eventually.of_forall hshift⟩)
    have hne : ∀ s ∈ Icc 0 T, φ s u ≠ 0 := by
      intro s hs h0
      have hm := h.map s hs
      exact hu0 (hm.univalent hu zero_mem_disk (by rw [hm.fixed_zero]; exact h0))
    have hval : ∀ s : ℝ, 0 ≤ s → s + t ≤ T →
        dslope (χ s (s+t)) 0 (φ s u) = φ (s+t) u / φ s u := by
      intro s hs hst
      have hsI : s ∈ Icc 0 T := ⟨hs, by linarith⟩
      have hc : φ (s+t) u = χ s (s+t) (φ s u) := h.comp s (s+t) hs (by linarith) hst hu
      rw [dslope_zero_eq_div (h.transition s (s+t) hs (by linarith) hst).fixed_zero (hne s hsI), hc]
    refine ⟨fun n => φ (y n) u, fun n => (h.map _ (hbase n)).maps hu, h1, ?_⟩
    rw [hval l hl.1 hlshift.2]
    refine (h2.div h1 (hne l hlbase)).congr fun n => ?_
    exact (hval (y n) (hymem n).1 (hshift n).2).symm
  obtain ⟨f, hf, hfv, hlim⟩ := disk_vitali hM (fun n => (htr n).differentiableOn_dslope)
    (fun K hK _ => ⟨1, fun n w hw => (htr n).norm_dslope_le (hK hw)⟩) hS hacc hv
  have heq : EqOn f (dslope (χ l (l+t)) 0) disc :=
    (hf.analyticOnNhd disc_isOpen).eqOn_of_preconnected_of_frequently_eq
      (htrl.differentiableOn_dslope.analyticOnNhd disc_isOpen) disc_isPreconnected zero_mem_disk
      (hacc.mono hfv)
  have := hlim z hz
  rwa [heq hz] at this

/-- A normalized evolution family of disk maps satisfies the Loewner differential equation. -/
theorem DiskEvolution.exists_data_of_montel (hM : MontelOn disc) {ρ : ℝ} {ψ : ℂ → ℂ}
    {φ : ℝ → ℂ → ℂ} {χ : ℝ → ℝ → ℂ → ℂ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (h : DiskEvolution (Real.log (1/ρ)) φ χ) (hend : EqOn (φ (Real.log (1/ρ))) ψ disc) :
    ∃ p, NormalizedLoewnerData ψ ρ p φ := by
  have hT0 : 0 < Real.log (1/ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)
  set T := Real.log (1/ρ) with hT
  let step : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hpos : ∀ n, 0 < step n := fun n => by positivity
  have hstep : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfit : ∀ l < T, ∀ᶠ n in atTop, l + step n ≤ T := by
    intro l hl
    filter_upwards [hstep.eventually_lt_const (show (0:ℝ) < T - l by linarith)] with n hn
    linarith
  let Q : ℕ → ℝ → ℂ → ℂ := fun n l w =>
    if 0 ≤ l ∧ l + step n ≤ T then flowQuot χ l (l + step n) w else 1
  let p : ℝ → ℂ → ℂ := fun l w => limUnder atTop (fun n => Q n l w)
  have hQ : ∀ n l w, 0 ≤ l → l + step n ≤ T → Q n l w = flowQuot χ l (l + step n) w :=
    fun n l w h0 h1 => by simp [Q, h0, h1]
  have hslope : ∀ l, 0 ≤ l → ∀ n, l + step n ≤ T → ∀ z ∈ disc,
      (step n)⁻¹ • (φ (l + step n) z - φ l z) = -(φ l z) * flowQuot χ l (l + step n) (φ l z) := by
    intro l hl n hn z hz
    have := flowQuot_slope h hl (lt_add_of_pos_right l (hpos n)) hn hz
    rwa [add_sub_cancel_left] at this
  have hright : ∀ (z : ℂ) (l : ℝ), DifferentiableAt ℝ (fun s => φ s z) l →
      Tendsto (fun n => (step n)⁻¹ • (φ (l + step n) z - φ l z)) atTop
        (𝓝 (deriv (fun s => φ s z) l)) := by
    intro z l hd
    exact hd.hasDerivAt.tendsto_slope_zero_right.comp
      (tendsto_nhdsWithin_iff.2 ⟨hstep, Eventually.of_forall hpos⟩)
  have good : ∀ l ∈ Ioo 0 T, (∀ k, DifferentiableAt ℝ (fun s => φ s (diskProbe k)) l) →
      AnalyticOnNhd ℂ (p l) disc ∧ p l 0 = 1 ∧ (∀ z ∈ disc, 0 < (p l z).re) ∧
      ∀ z ∈ disc, Tendsto (fun n => Q n l z) atTop (𝓝 (p l z)) := by
    intro l hl hdiff
    have hlI : l ∈ Icc 0 T := Ioo_subset_Icc_self hl
    have hmap := h.map l hlI
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hfit l hl.2)
    let F : ℕ → ℂ → ℂ := fun n => flowQuot χ l (l + step (n+N))
    have hlm : ∀ n, l < l + step (n+N) := fun n => lt_add_of_pos_right _ (hpos _)
    have hmT : ∀ n, l + step (n+N) ≤ T := fun n => hN _ (Nat.le_add_left _ _)
    have hFd : ∀ n, DifferentiableOn ℂ (F n) disc := fun n =>
      flowQuot_differentiableOn h hlI.1 (hlm n) (hmT n)
    have hFb : ∀ K ⊆ disc, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M := by
      intro K hK hc
      obtain ⟨r, hr, hKr⟩ := disk_exists_radius hK hc
      refine ⟨(1 + r) / (1 - r), fun n z hz => ?_⟩
      have hz1 : ‖z‖ < 1 := mem_disc_iff.1 (hK hz)
      have hzr := hKr z hz
      have h0 := norm_nonneg z
      exact (flowQuot_norm_le h hlI.1 (hlm n) (hmT n) (hK hz)).trans
        (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
    have hS : (φ l '' range diskProbe) ⊆ disc := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hmap.maps (diskProbe_mem k)
    have hacc : ∃ᶠ w in 𝓝[≠] (0:ℂ), w ∈ φ l '' range diskProbe :=
      hmap.frequently_mem fun k => ⟨diskProbe k, ⟨k, rfl⟩, rfl⟩
    have hv : ∀ s ∈ φ l '' range diskProbe, ∃ a : ℕ → ℂ, (∀ n, a n ∈ disc) ∧
        Tendsto a atTop (𝓝 s) ∧
        Tendsto (fun n => F n (a n)) atTop (𝓝 (limUnder atTop (fun n => F n s))) := by
      intro s hs
      refine ⟨fun _ => s, fun _ => hS hs, tendsto_const_nhds, tendsto_nhds_limUnder ?_⟩
      obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hs
      have hne : φ l (diskProbe k) ≠ 0 := fun h0 => diskProbe_ne k
        (hmap.univalent (diskProbe_mem k) zero_mem_disk (by rw [hmap.fixed_zero]; exact h0))
      refine ⟨deriv (fun s => φ s (diskProbe k)) l / (-(φ l (diskProbe k))), ?_⟩
      have h1 := ((hright _ l (hdiff k)).comp (tendsto_add_atTop_nat N)).div_const
        (-(φ l (diskProbe k)))
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [hslope l hlI.1 (n+N) (hmT n) _ (diskProbe_mem k)]
      exact mul_div_cancel_left₀ _ (neg_ne_zero.2 hne)
    obtain ⟨f, hf, _, hlim⟩ := disk_vitali hM hFd hFb hS hacc hv
    have hQlim : ∀ z ∈ disc, Tendsto (fun n => Q n l z) atTop (𝓝 (f z)) := by
      intro z hz
      refine (tendsto_add_atTop_iff_nat N).1 ((hlim z hz).congr fun n => ?_)
      exact (hQ (n+N) l z hlI.1 (hmT n)).symm
    have heq : EqOn (p l) f disc := fun z hz => (hQlim z hz).limUnder_eq
    have hf0 : f 0 = 1 := by
      have hD : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).neg.exp.const_sub 1)
      have h1 : Tendsto (fun n => (step (n+N))⁻¹ * (1 - Real.exp (-(step (n+N))))) atTop (𝓝 1) := by
        have h2 := hD.tendsto_slope_zero_right.comp
          (tendsto_nhdsWithin_iff.2 ⟨hstep, Eventually.of_forall hpos⟩)
        refine (h2.comp (tendsto_add_atTop_nat N)).congr fun n => ?_
        simp
      have h3 : Tendsto (fun n => F n 0) atTop (𝓝 ((1:ℝ):ℂ)) := by
        refine ((Complex.continuous_ofReal.tendsto 1).comp h1).congr fun n => ?_
        have := flowQuot_zero h hlI.1 (hlm n) (hmT n)
        rw [add_sub_cancel_left] at this
        exact this.symm
      rw [Complex.ofReal_one] at h3
      exact tendsto_nhds_unique (hlim 0 zero_mem_disk) h3
    have hfre : ∀ z ∈ disc, 0 ≤ (f z).re := fun z hz =>
      ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hlim z hz))
        (fun n => flowQuot_re_nonneg h hlI.1 (hlm n) (hmT n) hz)
    refine ⟨(hf.analyticOnNhd disc_isOpen).congr disc_isOpen heq.symm, ?_, ?_, ?_⟩
    · rw [heq zero_mem_disk, hf0]
    · intro z hz
      rw [heq hz]
      exact re_pos_of_re_nonneg hf hf0 hfre hz
    · intro z hz
      rw [heq hz]
      exact hQlim z hz
  have hmeas : ∀ z ∈ disc, ∀ n, AEMeasurable (fun l => Q n l z) (volume.restrict (Icc 0 T)) := by
    intro z hz n
    have hsub : Icc 0 (T - step n) ⊆ Icc 0 T :=
      Icc_subset_Icc_right (by linarith [hpos n])
    have heq : (fun l => Q n l z) = fun l => (Icc 0 (T - step n)).indicator
        (fun l => flowQuot χ l (l + step n) z - 1) l + 1 := by
      funext l
      by_cases hl : 0 ≤ l ∧ l + step n ≤ T
      · have hmem : l ∈ Icc 0 (T - step n) := ⟨hl.1, by linarith [hl.2]⟩
        rw [indicator_of_mem hmem, sub_add_cancel, hQ n l z hl.1 hl.2]
      · have hmem : l ∉ Icc 0 (T - step n) := fun ha => hl ⟨ha.1, by linarith [ha.2]⟩
        rw [indicator_of_notMem hmem, zero_add]
        simp only [Q, hl, ite_false]
    have hcont : ContinuousOn (fun l => flowQuot χ l (l + step n) z - 1) (Icc 0 (T - step n)) := by
      have h1 := continuousOn_transition hM h (hpos n) hz
      have h2 : ContinuousOn (fun l => (1 - dslope (χ l (l + step n)) 0 z) / (step n : ℂ) - 1)
          (Icc 0 (T - step n)) :=
        ((continuousOn_const.sub h1).div_const _).sub continuousOn_const
      refine h2.congr fun l _ => ?_
      simp only [flowQuot, add_sub_cancel_left]
    rw [heq]
    refine AEMeasurable.add_const ((aemeasurable_indicator_iff measurableSet_Icc).2 ?_) _
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub]
    exact hcont.aemeasurable measurableSet_Icc
  have hdiffae : ∀ z ∈ disc, ∀ᵐ l ∂volume.restrict (Icc 0 T),
      l ∈ Ioo 0 T → DifferentiableAt ℝ (fun s => φ s z) l := by
    intro z hz
    filter_upwards [(h.lipschitzOnWith hz).ae_differentiableWithinAt (μ := volume)
      measurableSet_Icc] with l hl hlI
    exact hl.differentiableAt (Icc_mem_nhds hlI.1 hlI.2)
  have hIoo : ∀ᵐ l ∂volume.restrict (Icc 0 T), l ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    exact ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ l ∂volume.restrict (Icc 0 T), l ∈ Ioo 0 T ∧
      ∀ k, DifferentiableAt ℝ (fun s => φ s (diskProbe k)) l := by
    have hall := ae_all_iff.2 fun k => hdiffae (diskProbe k) (diskProbe_mem k)
    filter_upwards [hIoo, hall] with l h1 h2
    exact ⟨h1, fun k => h2 k h1⟩
  refine ⟨p, ⟨?_, ?_, h.initial, hend, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    exact aemeasurable_of_tendsto_metrizable_ae atTop (hmeas z hz)
      (hae.mono fun l hl => (good l hl.1 hl.2).2.2.2 z hz)
  · exact hae.mono fun l hl =>
      ⟨(good l hl.1 hl.2).1, (good l hl.1 hl.2).2.1, (good l hl.1 hl.2).2.2.1⟩
  · exact fun l hl => (h.map l hl).maps
  · exact fun l hl => (h.map l hl).univalent
  · exact fun l hl => (h.map l hl).analytic
  · exact fun l hl => (h.map l hl).fixed_zero
  · exact fun l hl => (h.map l hl).at_origin
  · intro z hz
    refine LipschitzOnWith.absolutelyContinuousOnInterval
      (K := Real.toNNReal (‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)))) ?_
    rw [uIcc_of_le hT0.le]
    exact h.lipschitzOnWith hz
  · intro z hz
    filter_upwards [hae, hdiffae z hz] with l hl hd
    have hdl := hd hl.1
    have hlI : l ∈ Icc 0 T := Ioo_subset_Icc_self hl.1
    have hw : φ l z ∈ disc := (h.map l hlI).maps hz
    have h1 := hright z l hdl
    have h2 : Tendsto (fun n => (step n)⁻¹ • (φ (l + step n) z - φ l z)) atTop
        (𝓝 (-(φ l z) * p l (φ l z))) := by
      refine (((good l hl.1 hl.2).2.2.2 _ hw).const_mul (-(φ l z))).congr' ?_
      filter_upwards [hfit l hl.1.2] with n hn
      rw [hQ n l _ hlI.1 hn, hslope l hlI.1 n hn z hz]
    exact hdl.hasDerivAt.congr_deriv (tendsto_nhds_unique h1 h2)

theorem montelOn_disc : MontelOn disc := fun _ hd hb => montel_subsequence disc_isOpen hd hb

/-- A normalized evolution family of disk maps ending at `ψ` is Loewner data for `ψ`. -/
theorem DiskEvolution.exists_data {ρ : ℝ} {ψ : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {χ : ℝ → ℝ → ℂ → ℂ}
    (hρ : 0<ρ) (hρ1 : ρ<1) (h : DiskEvolution (Real.log (1/ρ)) φ χ)
    (hend : EqOn (φ (Real.log (1/ρ))) ψ disc) : ∃ p, NormalizedLoewnerData ψ ρ p φ :=
  DiskEvolution.exists_data_of_montel montelOn_disc hρ hρ1 h hend

end Springer
