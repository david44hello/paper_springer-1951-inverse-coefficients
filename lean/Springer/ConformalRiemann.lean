module

public import Springer.ConformalMontel

set_option backward.proofsInPublic true
@[expose] public section

/-!
The Riemann map of a bounded connected domain on which zero-free holomorphic functions have
square roots.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ComplexConjugate
namespace Springer

/-- The automorphism of the unit disk that sends `w` to `0`. -/
def diskShift (w z : ℂ) : ℂ := (z - w) / (1 - conj w * z)

private lemma diskShift_den_ne {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : 1 - conj w * z ≠ 0 := by
  intro h
  have h1 : conj w * z = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖w‖ * ‖z‖ = 1 := by
    simpa [norm_mul, Complex.norm_conj] using congrArg norm h1
  have h3 : ‖w‖ * ‖z‖ < 1 :=
    calc ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
      _ < 1 := by rwa [mul_one]
  exact h3.ne h2

private lemma diskShift_norm_lt {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : ‖diskShift w z‖ < 1 := by
  have hden := diskShift_den_ne hw hz
  rw [diskShift, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have key : Complex.normSq (1 - conj w * z) - Complex.normSq (z - w)
      = (1 - Complex.normSq w) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  have hw2 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have hz2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hpos : 0 < (1 - Complex.normSq w) * (1 - Complex.normSq z) :=
    mul_pos (sub_pos.mpr hw2) (sub_pos.mpr hz2)
  have hlt : Complex.normSq (z - w) < Complex.normSq (1 - conj w * z) := by linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt

private lemma diskShift_injOn {w : ℂ} (hw : ‖w‖ < 1) : InjOn (diskShift w) disc := by
  intro a ha b hb hab
  have ha' : ‖a‖ < 1 := by simpa [disc] using ha
  have hb' : ‖b‖ < 1 := by simpa [disc] using hb
  have hda := diskShift_den_ne hw ha'
  have hdb := diskShift_den_ne hw hb'
  have hww : 1 - conj w * w ≠ 0 := diskShift_den_ne hw hw
  rw [diskShift, diskShift, div_eq_div_iff hda hdb] at hab
  have h : (a - b) * (1 - conj w * w) = 0 := by linear_combination hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hww)

private lemma diskShift_hasDerivAt {w z : ℂ} (hden : 1 - conj w * z ≠ 0) :
    HasDerivAt (diskShift w) ((1 - conj w * w) / (1 - conj w * z) ^ 2) z := by
  have hnum : HasDerivAt (fun y : ℂ => y - w) 1 z := (hasDerivAt_id z).sub_const w
  have hbot : HasDerivAt (fun y : ℂ => 1 - conj w * y) (-conj w) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj w)).const_sub 1
  have h := hnum.div hbot hden
  have he : (1 * (1 - conj w * z) - (z - w) * -conj w) = 1 - conj w * w := by ring
  rw [he] at h
  exact h

/-- One-to-one holomorphic maps of `U` into the unit disk that fix `0`. -/
private structure Admissible (U : Set ℂ) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g U
  inj : InjOn g U
  maps : MapsTo g U disc
  zero : g 0 = 0

/-- If an admissible map omits a point of the disk, another one has a larger derivative at `0`. -/
private lemma exists_larger_deriv {U : Set ℂ} (hUo : IsOpen U) (h0 : (0:ℂ) ∈ U) (hsq : HasSqrtOn U)
    {g : ℂ → ℂ} (hg : Admissible U g) (hg' : deriv g 0 ≠ 0) {w : ℂ} (hw : w ∈ disc)
    (hom : w ∉ g '' U) : ∃ k, Admissible U k ∧ ‖deriv g 0‖ < ‖deriv k 0‖ := by
  have hw1 : ‖w‖ < 1 := by simpa [disc] using hw
  have hgdisc : ∀ z ∈ U, ‖g z‖ < 1 := fun z hz => by simpa [disc] using hg.maps hz
  have hw0 : w ≠ 0 := fun h => hom ⟨0, h0, h ▸ hg.zero⟩
  set F : ℂ → ℂ := fun z => diskShift w (g z) with hF_def
  have hFd : DifferentiableOn ℂ F U := fun z hz =>
    ((diskShift_hasDerivAt (diskShift_den_ne hw1 (hgdisc z hz))).differentiableAt.comp z
      (hg.diff.differentiableAt (hUo.mem_nhds hz))).differentiableWithinAt
  have hFne : ∀ z ∈ U, F z ≠ 0 := by
    intro z hz h
    have hden := diskShift_den_ne hw1 (hgdisc z hz)
    have : g z - w = 0 := by
      have h' : (g z - w) / (1 - conj w * g z) = 0 := h
      exact (div_eq_zero_iff.mp h').resolve_right hden
    exact hom ⟨z, hz, sub_eq_zero.mp this⟩
  obtain ⟨G, hGd, hG2⟩ := hsq F hFd hFne
  have hGdisc : ∀ z ∈ U, ‖G z‖ < 1 := by
    intro z hz
    have h1 : ‖G z‖ ^ 2 < 1 := by
      rw [← norm_pow, hG2 z hz]
      exact diskShift_norm_lt hw1 (hgdisc z hz)
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hGinj : InjOn G U := by
    intro a ha b hb hab
    have hF : F a = F b := by rw [← hG2 a ha, ← hG2 b hb, hab]
    exact hg.inj ha hb (diskShift_injOn hw1 (hg.maps ha) (hg.maps hb) hF)
  set c : ℂ := G 0 with hc_def
  have hc1 : ‖c‖ < 1 := hGdisc 0 h0
  have hF0 : F 0 = -w := by simp [hF_def, diskShift, hg.zero]
  have hc2 : c ^ 2 = -w := by rw [hc_def, hG2 0 h0, hF0]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc2
    exact hw0 (neg_eq_zero.mp hc2.symm)
  set k : ℂ → ℂ := fun z => diskShift c (G z) with hk_def
  have hkd : DifferentiableOn ℂ k U := fun z hz =>
    ((diskShift_hasDerivAt (diskShift_den_ne hc1 (hGdisc z hz))).differentiableAt.comp z
      (hGd.differentiableAt (hUo.mem_nhds hz))).differentiableWithinAt
  have hkadm : Admissible U k := by
    refine ⟨hkd, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      have haG : G a ∈ disc := by simpa [disc] using hGdisc a ha
      have hbG : G b ∈ disc := by simpa [disc] using hGdisc b hb
      exact hGinj ha hb (diskShift_injOn hc1 haG hbG hab)
    · intro z hz
      simpa [disc, hk_def] using diskShift_norm_lt hc1 (hGdisc z hz)
    · simp [hk_def, diskShift, ← hc_def]
  refine ⟨k, hkadm, ?_⟩
  -- the derivative of the square root at `0`
  have hG' : HasDerivAt G (deriv G 0) 0 := (hGd.differentiableAt (hUo.mem_nhds h0)).hasDerivAt
  have hg0 : HasDerivAt g (deriv g 0) 0 := (hg.diff.differentiableAt (hUo.mem_nhds h0)).hasDerivAt
  have hshift0 : HasDerivAt (diskShift w) (1 - conj w * w) (g 0) := by
    rw [hg.zero]
    simpa using diskShift_hasDerivAt (w := w) (z := 0) (by simp)
  have hF' : HasDerivAt F ((1 - conj w * w) * deriv g 0) 0 := hshift0.comp 0 hg0
  have hsqd : HasDerivAt F (2 * c * deriv G 0) 0 := by
    have h := hG'.fun_pow 2
    have h' : HasDerivAt (fun z => G z ^ 2) (2 * c * deriv G 0) 0 := by
      simpa [hc_def] using h
    exact h'.congr_of_eventuallyEq
      (Filter.mem_of_superset (hUo.mem_nhds h0) fun z hz => (hG2 z hz).symm)
  have hrel : 2 * c * deriv G 0 = (1 - conj w * w) * deriv g 0 := hsqd.unique hF'
  have hcc : 1 - conj c * c ≠ 0 := diskShift_den_ne hc1 hc1
  have hk' : HasDerivAt k (deriv G 0 / (1 - conj c * c)) 0 := by
    have h1 : HasDerivAt (diskShift c) ((1 - conj c * c) / (1 - conj c * c) ^ 2) (G 0) := by
      rw [← hc_def]
      exact diskShift_hasDerivAt hcc
    have h2 := h1.comp 0 hG'
    have he : (1 - conj c * c) / (1 - conj c * c) ^ 2 * deriv G 0
        = deriv G 0 / (1 - conj c * c) := by
      field_simp
    rw [he] at h2
    exact h2
  rw [hk'.deriv]
  -- compare the norms
  set s : ℝ := ‖c‖ with hs_def
  have hs0 : 0 < s := norm_pos_iff.mpr hc0
  have hs1 : s < 1 := hc1
  have hws : ‖w‖ = s ^ 2 := by rw [hs_def, ← norm_pow, hc2, norm_neg]
  have hnorm1 : ∀ v : ℂ, ‖v‖ < 1 → ‖1 - conj v * v‖ = 1 - ‖v‖ ^ 2 := by
    intro v hv
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg]
    exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hv.le)
  have hrelN : 2 * s * ‖deriv G 0‖ = (1 - (s ^ 2) ^ 2) * ‖deriv g 0‖ := by
    have h := congrArg norm hrel
    rw [norm_mul, norm_mul, norm_mul, hnorm1 w hw1, hws] at h
    simpa [hs_def] using h
  have hs2 : 0 < 1 - s ^ 2 := sub_pos.mpr (pow_lt_one₀ hs0.le hs1 two_ne_zero)
  rw [norm_div, hnorm1 c hc1, ← hs_def, lt_div_iff₀ hs2]
  have hD : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr hg'
  have hgain : 2 * s < 1 + s ^ 2 := by
    have : 0 < (1 - s) ^ 2 := pow_pos (sub_pos.mpr hs1) 2
    nlinarith
  have h1 : 2 * s * (‖deriv g 0‖ * (1 - s ^ 2)) < 2 * s * ‖deriv G 0‖ := by
    rw [hrelN]
    have h2 : 0 < ‖deriv g 0‖ * (1 - s ^ 2) := mul_pos hD hs2
    calc 2 * s * (‖deriv g 0‖ * (1 - s ^ 2))
        < (1 + s ^ 2) * (‖deriv g 0‖ * (1 - s ^ 2)) := mul_lt_mul_of_pos_right hgain h2
      _ = (1 - (s ^ 2) ^ 2) * ‖deriv g 0‖ := by ring
  exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- A holomorphic one-to-one function maps open subsets of its domain to open sets. -/
private lemma isOpen_image_of_injOn {U : Set ℂ} {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g U)
    (hi : InjOn g U) {V : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (g '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have han : AnalyticOnNhd ℂ g (ball x r) :=
    (hd.mono (hball.trans hVU)).analyticOnNhd isOpen_ball
  rcases han.is_constant_or_isOpen (convex_ball x r).isPreconnected with ⟨v, hv⟩ | hopen
  · have hmem : x + ((r/2 : ℝ) : ℂ) ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have heq := hi (hVU (hball hmem)) (hVU hx) ((hv _ hmem).trans (hv x (mem_ball_self hr)).symm)
    have h0 : ((r/2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : r/2 = 0 := by exact_mod_cast h0
    linarith
  · exact Filter.mem_of_superset ((hopen _ Subset.rfl isOpen_ball).mem_nhds
      (mem_image_of_mem g (mem_ball_self hr))) (Set.image_mono hball)

/-- The inverse of a holomorphic one-to-one function is holomorphic. -/
lemma differentiableOn_invFunOn_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g U) (hi : InjOn g U) :
    DifferentiableOn ℂ (invFunOn g U) (g '' U) := by
  set f : ℂ → ℂ := invFunOn g U with hf_def
  have hleft : ∀ x ∈ U, f (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hcont : ∀ x ∈ U, ContinuousAt f (g x) := by
    intro x hx
    rw [ContinuousAt, hleft x hx]
    refine (nhds_basis_opens x).tendsto_right_iff.mpr ?_
    rintro V ⟨hxV, hVo⟩
    have hopen := isOpen_image_of_injOn hd hi (hVo.inter hU) inter_subset_right
    filter_upwards [hopen.mem_nhds (mem_image_of_mem g ⟨hxV, hx⟩)]
    rintro y ⟨z, ⟨hzV, hzU⟩, rfl⟩
    rwa [hleft z hzU]
  rintro w0 ⟨x0, hx0, rfl⟩
  have han : AnalyticAt ℂ g x0 := hd.analyticAt (hU.mem_nhds hx0)
  have hiso : ∀ᶠ x in 𝓝[≠] x0, deriv g x ≠ 0 := by
    refine han.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and (hU.eventually_mem hx0))
    have hdiff : DifferentiableOn ℂ g (ball x0 r) := hd.mono fun z hz => (hball z hz).2
    have hmem : x0 + ((r/2 : ℝ) : ℂ) ∈ ball x0 r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x0 r).isPreconnected hdiff
      (fun z hz => (hball z hz).1) hmem (mem_ball_self hr)
    have heq := hi (hball _ hmem).2 hx0 hconst
    have h0 : ((r/2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : r/2 = 0 := by exact_mod_cast h0
    linarith
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hiso.and (hU.eventually_mem hx0))
  set W : Set ℂ := g '' ball x0 r with hW_def
  have hWo : IsOpen W :=
    isOpen_image_of_injOn hd hi isOpen_ball fun z hz => (hball z hz).2
  have hw0W : g x0 ∈ W := mem_image_of_mem g (mem_ball_self hr)
  have hpunct : DifferentiableOn ℂ f (W \ {g x0}) := by
    rintro w ⟨⟨x, hx, rfl⟩, hne⟩
    have hxU := (hball x hx).2
    have hxne : x ≠ x0 := fun h => hne (by rw [h]; rfl)
    have hder : deriv g x ≠ 0 := (hball x hx).1 hxne
    have hg' : HasDerivAt g (deriv g x) (f (g x)) := by
      rw [hleft x hxU]
      exact (hd.differentiableAt (hU.mem_nhds hxU)).hasDerivAt
    have hright : ∀ᶠ y in 𝓝 (g x), g (f y) = y := by
      have hopen := isOpen_image_of_injOn hd hi hU Subset.rfl
      filter_upwards [hopen.mem_nhds (mem_image_of_mem g hxU)] with y hy
      exact invFunOn_eq hy
    exact (hg'.of_local_left_inverse (hcont x hxU) hder hright).differentiableAt.differentiableWithinAt
  have hW : DifferentiableOn ℂ f W :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hWo.mem_nhds hw0W)).mp
      ⟨hpunct, hcont x0 hx0⟩
  exact (hW.differentiableAt (hWo.mem_nhds hw0W)).differentiableWithinAt

/-- **Riemann mapping theorem** for a bounded connected domain on which zero-free holomorphic
functions have square roots. -/
theorem exists_riemann_map {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) (h0 : (0:ℂ) ∈ U) (hsq : HasSqrtOn U) :
    ∃ (f : ℂ → ℂ) (β : ℝ), 0 < β ∧ DifferentiableOn ℂ f disc ∧ InjOn f disc ∧ f '' disc = U ∧
      f 0 = 0 ∧ HasDerivAt f (β:ℂ) 0 := by
  -- a first admissible map: a contraction
  obtain ⟨M, hM0, hM⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  have hMne : (M:ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  set g0 : ℂ → ℂ := fun z => z / (M:ℂ) with hg0_def
  have hg0 : Admissible U g0 := by
    refine ⟨(differentiable_id.div_const _).differentiableOn, ?_, ?_, by simp [hg0_def]⟩
    · intro a _ b _ hab
      exact (div_left_inj' hMne).mp hab
    · intro z hz
      have hz' : ‖z‖ < M := by simpa using hM hz
      have : ‖z / (M:ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, div_lt_one hM0]
        exact hz'
      simpa [disc, hg0_def] using this
  have hg0' : deriv g0 0 = (M:ℂ)⁻¹ := by
    have : HasDerivAt g0 (1 / (M:ℂ)) 0 := (hasDerivAt_id (0:ℂ)).div_const _
    rw [this.deriv, one_div]
  -- the supremum of the derivatives at `0`
  set S : Set ℝ := {t | ∃ g, Admissible U g ∧ t = ‖deriv g 0‖} with hS_def
  have hSne : S.Nonempty := ⟨_, g0, hg0, rfl⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo 0 h0
  have hSbdd : BddAbove S := by
    refine ⟨1/δ, ?_⟩
    rintro t ⟨g, hg, rfl⟩
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (hg.diff.mono hδU) ?_ hδ
    intro z hz
    have h1 : ‖g z‖ < 1 := by simpa [disc] using hg.maps (hδU hz)
    rw [hg.zero, mem_closedBall, dist_zero_right]
    exact h1.le
  obtain ⟨u, _, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose G hGadm hGu using huS
  have hbound : ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖G n z‖ ≤ B := by
    intro K hK _
    refine ⟨1, fun n z hz => ?_⟩
    have h1 : ‖G n z‖ < 1 := by simpa [disc] using (hGadm n).maps (hK hz)
    exact h1.le
  obtain ⟨ν, g, hν, hlim, hgd⟩ := montel_subsequence hUo (fun n => (hGadm n).diff) hbound
  have hderivlim : Tendsto (fun n => deriv (G (ν n)) 0) atTop (𝓝 (deriv g 0)) :=
    (hlim.deriv (Eventually.of_forall fun n => (hGadm (ν n)).diff) hUo).tendsto_at h0
  have hnorm : ‖deriv g 0‖ = sSup S := by
    refine tendsto_nhds_unique hderivlim.norm ?_
    refine (hu.comp hν.tendsto_atTop).congr fun n => ?_
    exact hGu (ν n)
  have hMS : ‖(M:ℂ)⁻¹‖ ≤ sSup S := le_csSup hSbdd ⟨g0, hg0, by rw [hg0']⟩
  have hSpos : 0 < sSup S := lt_of_lt_of_le (norm_pos_iff.mpr (inv_ne_zero hMne)) hMS
  have hg' : deriv g 0 ≠ 0 := norm_pos_iff.mp (hnorm ▸ hSpos)
  have hgzero : g 0 = 0 := by
    refine tendsto_nhds_unique (hlim.tendsto_at h0) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (hGadm (ν n)).zero.symm
  have hnonconst : ¬ ∃ c, EqOn g (fun _ => c) U := by
    rintro ⟨c, hc⟩
    have h1 : g =ᶠ[𝓝 0] fun _ => c := Filter.mem_of_superset (hUo.mem_nhds h0) hc
    exact hg' (by rw [h1.deriv_eq, deriv_const])
  have hginj : InjOn g U :=
    hurwitz_injOn hUo hUc (fun n => (hGadm (ν n)).diff) (fun n => (hGadm (ν n)).inj) hlim hnonconst
  have hgmaps : MapsTo g U disc := by
    have hle : g '' U ⊆ closedBall (0:ℂ) 1 := by
      rintro y ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      refine le_of_tendsto' (hlim.tendsto_at hz).norm fun n => ?_
      have h1 : ‖G (ν n) z‖ < 1 := by simpa [disc] using (hGadm (ν n)).maps hz
      exact h1.le
    have hopen : IsOpen (g '' U) := isOpen_image_of_injOn hgd hginj hUo Subset.rfl
    have hin := interior_maximal hle hopen
    rw [interior_closedBall (0:ℂ) one_ne_zero] at hin
    exact fun z hz => hin (mem_image_of_mem g hz)
  have hgadm : Admissible U g := ⟨hgd, hginj, hgmaps, hgzero⟩
  -- the extremal map is onto
  have honto : disc ⊆ g '' U := by
    intro w hw
    by_contra hom
    obtain ⟨k, hk, hlt⟩ := exists_larger_deriv hUo h0 hsq hgadm hg' hw hom
    have hle : ‖deriv k 0‖ ≤ sSup S := le_csSup hSbdd ⟨k, hk, rfl⟩
    rw [hnorm] at hlt
    exact absurd hle (not_le.mpr hlt)
  -- rotate so that the derivative at `0` is positive, and invert
  set t : ℝ := sSup S with ht_def
  set lam : ℂ := (t:ℂ) / deriv g 0 with hlam_def
  have hlam : ‖lam‖ = 1 := by
    rw [hlam_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hSpos.le, hnorm,
      div_self hSpos.ne']
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    exact zero_ne_one hlam
  set h : ℂ → ℂ := fun z => lam * g z with hh_def
  have hhd : DifferentiableOn ℂ h U := hgd.const_mul lam
  have hhinj : InjOn h U := fun a ha b hb hab => hginj ha hb (mul_left_cancel₀ hlam0 hab)
  have hhimage : h '' U = disc := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      have h1 : ‖g z‖ < 1 := by simpa [disc] using hgmaps hz
      simpa [disc, hh_def, norm_mul, hlam] using h1
    · intro y hy
      have hy' : lam⁻¹ * y ∈ disc := by
        have h1 : ‖y‖ < 1 := by simpa [disc] using hy
        simpa [disc, norm_mul, norm_inv, hlam] using h1
      obtain ⟨z, hz, hzy⟩ := honto hy'
      refine ⟨z, hz, ?_⟩
      rw [hh_def]
      simp only [hzy]
      rw [mul_inv_cancel_left₀ hlam0]
  have hh0 : h 0 = 0 := by simp [hh_def, hgzero]
  have hh' : HasDerivAt h (t:ℂ) 0 := by
    have h1 := ((hgd.differentiableAt (hUo.mem_nhds h0)).hasDerivAt).const_mul lam
    have he : lam * deriv g 0 = (t:ℂ) := by rw [hlam_def, div_mul_cancel₀ _ hg']
    rwa [he] at h1
  set f : ℂ → ℂ := invFunOn h U with hf_def
  have hfd : DifferentiableOn ℂ f disc := by
    rw [← hhimage]
    exact differentiableOn_invFunOn_of_injOn hUo hhd hhinj
  have hpre : ∀ y ∈ disc, ∃ x ∈ U, h x = y := by
    intro y hy
    rwa [← hhimage] at hy
  have hright : ∀ y ∈ disc, h (f y) = y := fun y hy => invFunOn_eq (hpre y hy)
  have hfmem : ∀ y ∈ disc, f y ∈ U := fun y hy => invFunOn_mem (hpre y hy)
  have hleft : ∀ x ∈ U, f (h x) = x := fun x hx => hhinj.leftInvOn_invFunOn hx
  have hfinj : InjOn f disc := fun a ha b hb hab => by
    rw [← hright a ha, ← hright b hb, hab]
  have hfimage : f '' disc = U := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hfmem y hy
    · intro x hx
      exact ⟨h x, hhimage ▸ mem_image_of_mem h hx, hleft x hx⟩
  have hf0 : f 0 = 0 := by
    have := hleft 0 h0
    rwa [hh0] at this
  have hdisc0 : (0:ℂ) ∈ disc := by simp [disc]
  have hf' : HasDerivAt f ((t⁻¹ : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt h (t:ℂ) (f 0) := by rw [hf0]; exact hh'
    have hdo : IsOpen disc := isOpen_ball
    have h2 : HasDerivAt f (t:ℂ)⁻¹ 0 :=
      h1.of_local_left_inverse (hfd.differentiableAt (hdo.mem_nhds hdisc0)).continuousAt
        (by exact_mod_cast hSpos.ne') (Filter.mem_of_superset (hdo.mem_nhds hdisc0) hright)
    rwa [← Complex.ofReal_inv] at h2
  exact ⟨f, t⁻¹, inv_pos.mpr hSpos, hfd, hfinj, hfimage, hf0, hf'⟩

end Springer
