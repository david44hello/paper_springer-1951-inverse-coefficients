module

public import Springer.ConformalRoot
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option backward.proofsInPublic true
@[expose] public section

/-!
A dilation `z ↦ ψ (r z)` of a normalized disk map is the end of a normalized evolution.

The image of the dilation is joined to the whole disk by a decreasing family of simply connected
domains.  Their Riemann maps give the evolution, and the intermediate value theorem for their
derivatives at 0 gives the normalized time.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology

namespace Springer

/-- Montel's theorem in the form used here. -/
def MontelProperty : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → ∀ {F : ℕ → ℂ → ℂ}, (∀ n, DifferentiableOn ℂ (F n) U) →
    (∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M) →
    ∃ (ν : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ν ∧
      TendstoLocallyUniformlyOn (fun n => F (ν n)) f atTop U ∧ DifferentiableOn ℂ f U

/-- The Riemann mapping theorem in the form used here. -/
def RiemannProperty : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → IsPreconnected U → Bornology.IsBounded U → (0:ℂ) ∈ U → HasSqrtOn U →
    ∃ (f : ℂ → ℂ) (β : ℝ), 0 < β ∧ DifferentiableOn ℂ f disc ∧ InjOn f disc ∧ f '' disc = U ∧
      f 0 = 0 ∧ HasDerivAt f (β:ℂ) 0

/-- `F` maps the disk one-to-one onto `W`, with `F 0 = 0` and derivative `b > 0` there. -/
structure MapsOnto (F : ℂ → ℂ) (b : ℝ) (W : Set ℂ) : Prop where
  pos : 0 < b
  diff : DifferentiableOn ℂ F disc
  inj : InjOn F disc
  image : F '' disc = W
  zero : F 0 = 0
  deriv : HasDerivAt F (b:ℂ) 0

lemma isOpen_disc : IsOpen disc := isOpen_ball

lemma zero_mem_disc : (0:ℂ) ∈ disc := mem_ball_self one_pos

lemma mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := mem_ball_zero_iff

lemma isPreconnected_disc : IsPreconnected disc := (convex_ball (0:ℂ) 1).isPreconnected

lemma disc_mem_nhds_zero : disc ∈ 𝓝 (0:ℂ) := isOpen_disc.mem_nhds zero_mem_disc

/-- A holomorphic function on the disk with a nonzero derivative at 0 is an open map there. -/
lemma isOpen_image_of_deriv_ne {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc) {c : ℂ}
    (hd : HasDerivAt F c 0) (hc : c ≠ 0) {s : Set ℂ} (hs : s ⊆ disc) (hso : IsOpen s) :
    IsOpen (F '' s) := by
  rcases (hF.analyticOnNhd isOpen_disc).is_constant_or_isOpen isPreconnected_disc with
    ⟨w, hw⟩ | hopen
  · have hev : F =ᶠ[𝓝 0] fun _ => w := by
      filter_upwards [disc_mem_nhds_zero] with z hz using hw z hz
    exact absurd (hd.unique ((hasDerivAt_const (0:ℂ) w).congr_of_eventuallyEq hev)) hc
  · exact hopen s hs hso

lemma norm_le_one_of_disk {ω : ℂ → ℂ} (hd : DifferentiableOn ℂ ω disc)
    (hm : MapsTo ω disc disc) (h0 : ω 0 = 0) {c : ℂ} (hc : HasDerivAt ω c 0) : ‖c‖ ≤ 1 := by
  rw [← hc.deriv]
  refine Complex.norm_deriv_le_one_of_mapsTo_ball hd (fun z hz => ?_) one_pos
  rw [h0]
  exact ball_subset_closedBall (hm hz)

lemma eqOn_id_of_disk {ω : ℂ → ℂ} (hd : DifferentiableOn ℂ ω disc)
    (hm : MapsTo ω disc disc) (h0 : ω 0 = 0) (hc : HasDerivAt ω 1 0) : EqOn ω id disc := by
  have h := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := ω) (c := 0) (z₀ := 0)
    (R₁ := 1) (R₂ := 1) hd (fun z hz => by rw [h0]; exact ball_subset_closedBall (hm hz))
    zero_mem_disc (by rw [dslope_same, hc.deriv]; simp)
  intro z hz
  have h1 := h hz
  rw [dslope_same, hc.deriv, h0] at h1
  simpa using h1

/-- If the image of `F` lies in that of the one-to-one map `G`, then `F = G ∘ ω`. -/
lemma exists_factor {F G : ℂ → ℂ} {a b : ℂ} (hF : DifferentiableOn ℂ F disc)
    (hG : DifferentiableOn ℂ G disc) (hGi : InjOn G disc) (hsub : F '' disc ⊆ G '' disc)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hFd : HasDerivAt F a 0) (hGd : HasDerivAt G b 0)
    (hb : b ≠ 0) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω disc ∧ MapsTo ω disc disc ∧ ω 0 = 0 ∧
      EqOn (G ∘ ω) F disc ∧ HasDerivAt ω (a / b) 0 := by
  set ω : ℂ → ℂ := fun z => invFunOn G disc (F z) with hω
  set Ginv : ℂ → ℂ := invFunOn G disc with hGinv
  have hex : ∀ z ∈ disc, ∃ y ∈ disc, G y = F z := fun z hz => hsub (mem_image_of_mem F hz)
  have hm : MapsTo ω disc disc := fun z hz => invFunOn_mem (hex z hz)
  have hcomp : EqOn (G ∘ ω) F disc := fun z hz => invFunOn_eq (hex z hz)
  have hleft : ∀ y ∈ disc, Ginv (G y) = y := fun y hy => hGi.leftInvOn_invFunOn hy
  have h0 : ω 0 = 0 := by
    show Ginv (F 0) = 0
    have back := hleft 0 zero_mem_disc
    rw [hG0] at back
    rw [hF0]
    exact back
  have hopen : ∀ s ⊆ disc, IsOpen s → IsOpen (G '' s) :=
    fun s hs hso => isOpen_image_of_deriv_ne hG hGd hb hs hso
  have hGD : IsOpen (G '' disc) := hopen disc Subset.rfl isOpen_disc
  have hGinvc : ∀ y ∈ disc, ContinuousAt Ginv (G y) := by
    intro y hy
    rw [ContinuousAt, hleft y hy, _root_.tendsto_nhds]
    intro N hN hyN
    have h1 : G '' (N ∩ disc) ∈ 𝓝 (G y) :=
      (hopen _ inter_subset_right (hN.inter isOpen_disc)).mem_nhds
        (mem_image_of_mem G ⟨hyN, hy⟩)
    refine mem_of_superset h1 ?_
    rintro w ⟨x, ⟨hxN, hxD⟩, rfl⟩
    show Ginv (G x) ∈ N
    rwa [hleft x hxD]
  have hωc : ∀ z ∈ disc, ContinuousAt ω z := by
    intro z hz
    have h1 := hGinvc (ω z) (hm hz)
    rw [show G (ω z) = F z from hcomp hz] at h1
    exact h1.comp (hF.differentiableAt (isOpen_disc.mem_nhds hz)).continuousAt
  have hder : ∀ z ∈ disc, deriv G (ω z) ≠ 0 → DifferentiableAt ℂ ω z := by
    intro z hz hne
    have hy := hm hz
    have h1 := hGinvc (ω z) hy
    have h2 : HasDerivAt G (deriv G (ω z)) (Ginv (G (ω z))) := by
      rw [hleft _ hy]
      exact (hG.differentiableAt (isOpen_disc.mem_nhds hy)).hasDerivAt
    have h3 : ∀ᶠ w in 𝓝 (G (ω z)), G (Ginv w) = w := by
      filter_upwards [hGD.mem_nhds (mem_image_of_mem G hy)] with w hw
      exact invFunOn_eq hw
    have h4 := (HasDerivAt.of_local_left_inverse h1 h2 hne h3).differentiableAt
    rw [show G (ω z) = F z from hcomp hz] at h4
    exact h4.comp z (hF.differentiableAt (isOpen_disc.mem_nhds hz))
  have hd : DifferentiableOn ℂ ω disc := by
    rcases (hF.analyticOnNhd isOpen_disc).is_constant_or_isOpen isPreconnected_disc with
      ⟨w, hw⟩ | hFopen
    · have hconst : EqOn ω (fun _ => 0) disc := by
        intro z hz
        show Ginv (F z) = 0
        have value : F z = 0 := (hw z hz).trans ((hw 0 zero_mem_disc).symm.trans hF0)
        have back := hleft 0 zero_mem_disc
        rw [hG0] at back
        rw [value]
        exact back
      exact (differentiableOn_const (0:ℂ)).congr hconst
    intro z0 hz0
    apply DifferentiableAt.differentiableWithinAt
    have hy0 := hm hz0
    have hGan : AnalyticOnNhd ℂ (_root_.deriv G) disc := (hG.analyticOnNhd isOpen_disc).deriv
    have hGne : ∀ᶠ y in 𝓝[≠] (ω z0), _root_.deriv G y ≠ 0 := by
      rcases (hGan _ hy0).eventually_eq_zero_or_eventually_ne_zero with h | h
      · have := hGan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_disc hy0 h
        exact absurd (hGd.deriv.symm.trans (this zero_mem_disc)) hb
      · exact h
    have hFan := (hF.analyticOnNhd isOpen_disc) z0 hz0
    have hFne : ∀ᶠ z in 𝓝[≠] z0, F z ≠ F z0 := by
      rcases (hFan.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero
        (f := fun z => F z - F z0) with h | h
      · have hEq := (hF.analyticOnNhd isOpen_disc).eqOn_of_preconnected_of_eventuallyEq
          (g := fun _ => F z0) analyticOnNhd_const isPreconnected_disc hz0
          (h.mono fun z hz => sub_eq_zero.1 hz)
        have h1 := hFopen disc Subset.rfl isOpen_disc
        have h2 : F '' disc = {F z0} := by
          apply Subset.antisymm
          · rintro w ⟨z, hz, rfl⟩; exact hEq hz
          · rintro w rfl; exact mem_image_of_mem F hz0
        rw [h2] at h1
        exact absurd h1 (not_isOpen_singleton _)
      · exact h.mono fun z hz => sub_ne_zero.1 hz
    have hpunct : ∀ᶠ z in 𝓝[≠] z0, DifferentiableAt ℂ ω z := by
      have hDz : ∀ᶠ z in 𝓝[≠] z0, z ∈ disc :=
        mem_nhdsWithin_of_mem_nhds (isOpen_disc.mem_nhds hz0)
      have hωne : Tendsto ω (𝓝[≠] z0) (𝓝[≠] (ω z0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hωc z0 hz0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [hFne, hDz] with z hz hzD h
        apply hz
        rw [← show G (ω z) = F z from hcomp hzD, ← show G (ω z0) = F z0 from hcomp hz0, h]
      filter_upwards [hωne.eventually hGne, hDz] with z hz hzD
      exact hder z hzD hz
    obtain ⟨s, hs, hsub'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpunct
    have h1 : DifferentiableOn ℂ ω (s \ {z0}) := fun z hz =>
      (hsub' ⟨hz.1, hz.2⟩ : DifferentiableAt ℂ ω z).differentiableWithinAt
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨h1, hωc z0 hz0⟩).differentiableAt hs
  refine ⟨ω, hd, hm, h0, hcomp, ?_⟩
  have hω' := (hd.differentiableAt disc_mem_nhds_zero).hasDerivAt
  have hGω : HasDerivAt (G ∘ ω) (b * _root_.deriv ω 0) 0 := by
    have : HasDerivAt G b (ω 0) := by rw [h0]; exact hGd
    exact this.comp 0 hω'
  have hev : F =ᶠ[𝓝 0] G ∘ ω := by
    filter_upwards [disc_mem_nhds_zero] with z hz using (hcomp hz).symm
  have h1 : a = b * _root_.deriv ω 0 := hFd.unique (hGω.congr_of_eventuallyEq hev)
  rw [h1, mul_div_cancel_left₀ _ hb]
  exact hω'

/-- Schwarz: the derivative at 0 grows with the image. -/
lemma MapsOnto.le_of_subset {F G : ℂ → ℂ} {b c : ℝ} {W : Set ℂ} (hG : MapsOnto G c W)
    (hF : DifferentiableOn ℂ F disc) (hF0 : F 0 = 0) (hFd : HasDerivAt F (b:ℂ) 0)
    (hsub : F '' disc ⊆ W) : b ≤ c := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast hG.pos.ne'
  obtain ⟨ω, hd, hm, h0, _, hω⟩ := exists_factor hF hG.diff hG.inj (hG.image ▸ hsub) hF0
    hG.zero hFd hG.deriv hc
  have h := norm_le_one_of_disk hd hm h0 hω
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hG.pos, div_le_one hG.pos] at h
  exact (le_abs_self b).trans h

/-- The set of points whose norm lies in an interval of nonnegative reals is connected. -/
lemma isPreconnected_norm_mem {I : Set ℝ} (hI : IsPreconnected I) (hpos : ∀ t ∈ I, 0 ≤ t) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ I} := by
  have e : {z : ℂ | ‖z‖ ∈ I}
      = (fun p : ℝ × ℝ => (p.1:ℂ) * Complex.exp (p.2 * Complex.I)) '' (I ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      show ‖(t:ℂ) * Complex.exp (θ * Complex.I)‖ ∈ I
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hpos t ht)]
  rw [e]
  exact (hI.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn

/-- A component of an open set with connected unbounded complement is unholed. -/
lemma unholed_component {O : Set ℂ} (hO : IsOpen O) (hB : IsPreconnected Oᶜ)
    (hBu : ¬ Bornology.IsBounded Oᶜ) {x : ℂ} (hx : x ∈ O) : Unholed (connectedComponentIn O x) := by
  intro a ha
  by_cases haO : a ∈ O
  swap
  · exact ⟨Oᶜ, haO, compl_subset_compl.2 (connectedComponentIn_subset O x), hB, hBu⟩
  set W := connectedComponentIn O a with hW
  have haW : a ∈ W := mem_connectedComponentIn haO
  have hWo : IsOpen W := hO.connectedComponentIn
  have hdisj : ∀ y ∈ W, y ∉ connectedComponentIn O x := by
    intro y hy hy'
    apply ha
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact haW
  have hfr : ∃ b ∈ closure W, b ∉ O := by
    by_contra hcon
    push Not at hcon
    have hclosed : closure W ⊆ W := by
      have hpre : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
      exact hpre.subset_connectedComponentIn (subset_closure haW) hcon
    have hclopen : IsClopen W := ⟨closure_subset_iff_isClosed.1 hclosed, hWo⟩
    rcases isClopen_iff.1 hclopen with h | h
    · rw [h] at haW; exact haW
    · obtain ⟨y, hy⟩ : Oᶜ.Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        exact hBu (h0 ▸ Bornology.isBounded_empty)
      exact hy (connectedComponentIn_subset O a (show y ∈ W by rw [h]; exact mem_univ _))
  obtain ⟨b, hbW, hbO⟩ := hfr
  have hpre : IsPreconnected (insert b W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert b W)
      (insert_subset hbW subset_closure)
  refine ⟨insert b W ∪ Oᶜ, Or.inl (mem_insert_of_mem b haW), ?_, ?_, ?_⟩
  · rintro y ((rfl | hy) | hy)
    · exact fun h => hbO (connectedComponentIn_subset O x h)
    · exact hdisj y hy
    · exact fun h => hy (connectedComponentIn_subset O x h)
  · exact hpre.union b (mem_insert b W) hbO hB
  · exact fun h => hBu (h.subset subset_union_right)

lemma isOpen_forall_mul_ne_one {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℂ} (hf : ∀ x ∈ K, ContinuousAt f x) : IsOpen {v : ℂ | ∀ x ∈ K, v * f x ≠ 1} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  refine hK.eventually_forall_of_forall_eventually (P := fun v x => v * f x ≠ 1) fun x hx => ?_
  have h : ContinuousAt (fun p : ℂ × X => p.1 * f p.2) (v, x) :=
    continuousAt_fst.mul (ContinuousAt.comp (g := f) (f := Prod.snd) (x := (v, x))
      (hf x hx) continuousAt_snd)
  exact h.eventually_ne (hv x hx)

lemma not_isBounded_image_inv {S : Set ℂ} {h : ℂ → ℂ} (hc : Tendsto h (𝓝[≠] 0) (𝓝[≠] 0))
    (hS : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ∈ S) : ¬ Bornology.IsBounded ((fun x => (h x)⁻¹) '' S) := by
  intro hb
  obtain ⟨R, _, hR⟩ := hb.exists_pos_norm_le
  have h1 : Tendsto (fun x => ‖(h x)⁻¹‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_inv_nhdsNE_zero_atTop.comp hc
  obtain ⟨x, hx, hxS⟩ := ((h1.eventually_gt_atTop R).and hS).exists
  exact (not_le.2 hx) (hR _ (mem_image_of_mem _ hxS))

/-- The dilation of a normalized disk map is the end of a normalized evolution. -/
theorem diskEvolution_dilate_of (hM : MontelProperty) (hRiem : RiemannProperty)
    {ρ : ℝ} {ψ : ℂ → ℂ} (hρ : 0<ρ) (hρ1 : ρ<1) (hψ : DiskMap ψ ρ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ φ χ, DiskEvolution (Real.log (1/(r*ρ))) φ χ ∧
      EqOn (φ (Real.log (1/(r*ρ)))) (fun z => ψ ((r:ℂ)*z)) disc := by
  set a : ℝ := r * ρ with ha
  have ha0 : 0 < a := mul_pos hr hρ
  have ha1 : a < 1 := by
    calc r * ρ ≤ r * 1 := by exact mul_le_mul_of_nonneg_left hρ1.le hr.le
      _ < 1 := by rw [mul_one]; exact hr1
  set g : ℂ → ℂ := fun z => ψ ((r:ℂ)*z) with hg
  have hψd : DifferentiableOn ℂ ψ disc := hψ.analytic.differentiableOn
  have hψat : ∀ z ∈ disc, DifferentiableAt ℂ ψ z :=
    fun z hz => hψd.differentiableAt (isOpen_disc.mem_nhds hz)
  have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hψopen : ∀ s ⊆ disc, IsOpen s → IsOpen (ψ '' s) :=
    fun s hs hso => isOpen_image_of_deriv_ne hψd hψ.at_origin hρc hs hso
  have hnr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hrmem : ∀ z ∈ disc, (r:ℂ)*z ∈ disc ∧ (r:ℂ)*z ∈ closedBall (0:ℂ) r := by
    intro z hz
    rw [mem_disc] at hz
    have h1 : ‖(r:ℂ)*z‖ ≤ r := by
      rw [norm_mul, hnr]; exact mul_le_of_le_one_right hr.le hz.le
    exact ⟨mem_disc.2 (h1.trans_lt hr1), mem_closedBall_zero_iff.2 h1⟩
  have hcbr : closedBall (0:ℂ) r ⊆ disc := closedBall_subset_ball hr1
  have hgd : DifferentiableOn ℂ g disc := fun z hz =>
    ((hψat _ (hrmem z hz).1).comp z (differentiableAt_id.const_mul _)).differentiableWithinAt
  have hgm : MapsTo g disc disc := fun z hz => hψ.maps (hrmem z hz).1
  have hgi : InjOn g disc := by
    intro x hx y hy h
    have h1 := hψ.univalent (hrmem x hx).1 (hrmem y hy).1 h
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h1
  have hg0 : g 0 = 0 := by simp [hg, hψ.fixed_zero]
  have hgder : HasDerivAt g (a:ℂ) 0 := by
    have h1 : HasDerivAt ψ (ρ:ℂ) ((r:ℂ)*0) := by rw [mul_zero]; exact hψ.at_origin
    have h2 := h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul (r:ℂ))
    refine h2.congr_deriv ?_
    rw [ha]; push_cast; ring
  have hac : (a:ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  set K : Set ℂ := ψ '' closedBall (0:ℂ) r with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 r).image_of_continuousOn
    (hψd.continuousOn.mono hcbr)
  have hKD : K ⊆ disc := by
    rintro v ⟨z, hz, rfl⟩; exact hψ.maps (hcbr hz)
  have hgK : g '' disc ⊆ K := by
    rintro v ⟨z, hz, rfl⟩; exact mem_image_of_mem ψ (hrmem z hz).2
  have hgopen : IsOpen (g '' disc) :=
    isOpen_image_of_deriv_ne hgd hgder hac Subset.rfl isOpen_disc
  have h0g : (0:ℂ) ∈ g '' disc := ⟨0, zero_mem_disc, hg0⟩
  have h0K : (0:ℂ) ∈ K := hgK h0g
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ball (0:ℂ) δ ⊆ K := by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hgopen 0 h0g
    exact ⟨δ, hδ, h.trans hgK⟩
  have hint : interior K ⊆ g '' disc := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := interior_subset hv
    rw [mem_closedBall_zero_iff] at hz
    rcases hz.lt_or_eq with hlt | heq
    · refine ⟨z / r, mem_disc.2 ?_, ?_⟩
      · rw [norm_div, hnr, div_lt_one hr]; exact hlt
      · show ψ ((r:ℂ) * (z / r)) = ψ z
        rw [mul_div_cancel₀ z (by exact_mod_cast hr.ne')]
    · exfalso
      have hzD : z ∈ disc := mem_disc.2 (heq ▸ hr1)
      have h1 : ∀ᶠ t : ℝ in 𝓝 1, ψ ((t:ℂ)*z) ∈ interior K ∧ (t:ℂ)*z ∈ disc := by
        have hc : Tendsto (fun t : ℝ => (t:ℂ)*z) (𝓝 1) (𝓝 z) := by
          have : Continuous (fun t : ℝ => (t:ℂ)*z) := by fun_prop
          simpa using this.tendsto 1
        have h2 := (hψat z hzD).continuousAt.tendsto.comp hc
        exact (h2.eventually (isOpen_interior.mem_nhds hv)).and
          (hc.eventually (isOpen_disc.mem_nhds hzD))
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 1, False := by
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht1
        obtain ⟨y, hy, hyz⟩ := interior_subset ht.1
        have h3 := hψ.univalent (hcbr hy) ht.2 hyz
        rw [h3, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans ht1), heq] at hy
        have : r < t * r := lt_mul_of_one_lt_left hr ht1
        linarith
      exact h2.exists.choose_spec
  have hcompl : IsPreconnected Kᶜ := by
    set A : Set ℂ := ψ '' {z : ℂ | ‖z‖ ∈ Ioo r 1} with hA
    have hAK : A ⊆ Kᶜ := by
      rintro v ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
      have h1 := hψ.univalent (hcbr hy) (mem_disc.2 hz.2) hyz
      rw [h1, mem_closedBall_zero_iff] at hy
      exact (not_lt.2 hy) hz.1
    have hApre : IsPreconnected A :=
      (isPreconnected_norm_mem isPreconnected_Ioo fun t ht => (hr.trans ht.1).le).image ψ
        (hψd.continuousOn.mono fun z hz => mem_disc.2 hz.2)
    obtain ⟨a0, ha0A⟩ : A.Nonempty := by
      obtain ⟨t, ht⟩ := exists_between hr1
      refine ⟨ψ t, t, ?_, rfl⟩
      show ‖(t:ℂ)‖ ∈ Ioo r 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans ht.1)]
      exact ht
    refine isPreconnected_of_forall a0 fun v hv => ?_
    set W := connectedComponentIn Kᶜ v with hW
    have hvW : v ∈ W := mem_connectedComponentIn hv
    have hWK : W ⊆ Kᶜ := connectedComponentIn_subset _ _
    have hmeet : (W ∩ A).Nonempty := by
      have hfr : ∃ b ∈ closure W, b ∈ K := by
        by_contra hcon
        push Not at hcon
        have hclosed : closure W ⊆ W :=
          (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
            (subset_closure hvW) hcon
        have hclopen : IsClopen W :=
          ⟨closure_subset_iff_isClosed.1 hclosed, hK.isClosed.isOpen_compl.connectedComponentIn⟩
        rcases isClopen_iff.1 hclopen with h | h
        · rw [h] at hvW; exact hvW
        · exact hWK (show (0:ℂ) ∈ W by rw [h]; exact mem_univ _) h0K
      obtain ⟨b, hbW, hbK⟩ := hfr
      have hbD : b ∈ ψ '' disc := by
        obtain ⟨z, hz, rfl⟩ := hbK
        exact mem_image_of_mem ψ (hcbr hz)
      obtain ⟨w, hwD, hwW⟩ := mem_closure_iff.1 hbW _ (hψopen disc Subset.rfl isOpen_disc) hbD
      refine ⟨w, hwW, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hwD
      refine ⟨z, ⟨?_, mem_disc.1 hz⟩, rfl⟩
      by_contra h
      exact hWK hwW (mem_image_of_mem ψ (mem_closedBall_zero_iff.2 (not_lt.1 h)))
    obtain ⟨w, hwW, hwA⟩ := hmeet
    exact ⟨W ∪ A, union_subset hWK hAK, Or.inr ha0A, Or.inl hvW,
      isPreconnected_connectedComponentIn.union w hwW hwA hApre⟩
  -- the inverted exterior of `K` and its Riemann map
  set U : Set ℂ := {w : ℂ | ∀ k ∈ K, w * k ≠ 1} with hUdef
  have hUo : IsOpen U := isOpen_forall_mul_ne_one hK (f := id) fun x _ => continuousAt_id
  have h0U : (0:ℂ) ∈ U := fun k _ => by simp
  have hUb : Bornology.IsBounded U := by
    refine isBounded_iff_forall_norm_le.2 ⟨2/δ, fun w hw => ?_⟩
    by_contra h
    rw [not_le] at h
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_pos two_pos hδ).trans h)
    refine hw w⁻¹ (hδK (mem_ball_zero_iff.2 ?_)) (mul_inv_cancel₀ hw0)
    rw [norm_inv]
    have h1 : (2/δ)⁻¹ = δ/2 := inv_div 2 δ
    exact (inv_strictAnti₀ (div_pos two_pos hδ) h).trans (h1 ▸ half_lt_self hδ)
  have hne0 : ∀ v ∈ Kᶜ, v ≠ (0:ℂ) := fun v hv h => hv (h ▸ h0K)
  have hUc : IsPreconnected U := by
    have himg : IsPreconnected (Inv.inv '' Kᶜ) :=
      hcompl.image _ (continuousOn_inv₀.mono fun v hv => hne0 v hv)
    refine himg.subset_closure (t := U) ?_ ?_
    · rintro w ⟨v, hv, rfl⟩ k hk h
      apply hv
      have : v = k := by
        have h1 := congrArg (v * ·) h
        simp only [← mul_assoc, mul_inv_cancel₀ (hne0 v hv), one_mul, mul_one] at h1
        exact h1.symm
      exact this ▸ hk
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
        set t : ℝ := max (R+1) (2/ε) with ht
        have ht0 : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have htn : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        refine ⟨(t:ℂ)⁻¹, mem_image_of_mem _ fun h => ?_, ?_⟩
        · have h1 := hR _ h
          rw [htn] at h1
          have := le_max_left (R+1) (2/ε)
          linarith
        · rw [dist_zero_left, norm_inv, htn]
          have h1 : t⁻¹ ≤ (2/ε)⁻¹ := inv_anti₀ (div_pos two_pos hε) (le_max_right _ _)
          rw [inv_div] at h1
          exact h1.trans_lt (half_lt_self hε)
      · refine subset_closure ⟨w⁻¹, fun h => ?_, inv_inv w⟩
        exact hw _ h (mul_inv_cancel₀ hw0)
  have hUun : Unholed U := by
    have hpunct : IsPreconnected (K \ {0}) := by
      have e : K \ {0} = ψ '' {z : ℂ | ‖z‖ ∈ Ioc 0 r} := by
        apply Subset.antisymm
        · rintro v ⟨⟨z, hz, rfl⟩, hv⟩
          refine ⟨z, ⟨norm_pos_iff.2 fun h => ?_, mem_closedBall_zero_iff.1 hz⟩, rfl⟩
          exact hv (by rw [h, hψ.fixed_zero]; rfl)
        · rintro v ⟨z, hz, rfl⟩
          have hzc : z ∈ closedBall (0:ℂ) r := mem_closedBall_zero_iff.2 hz.2
          refine ⟨mem_image_of_mem ψ hzc, fun h => ?_⟩
          have h1 : ψ z = ψ 0 := by rw [hψ.fixed_zero]; exact h
          have h2 := hψ.univalent (hcbr hzc) zero_mem_disc h1
          exact (norm_pos_iff.1 hz.1) h2
      rw [e]
      exact (isPreconnected_norm_mem isPreconnected_Ioc fun t ht => ht.1.le).image ψ
        (hψd.continuousOn.mono fun z hz => hcbr (mem_closedBall_zero_iff.2 hz.2))
    have e : Uᶜ = (fun x : ℂ => x⁻¹) '' (K \ {0}) := by
      apply Subset.antisymm
      · intro w hw
        simp only [hUdef, mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hw
        obtain ⟨k, hk, h⟩ := hw
        have hk0 : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
        exact ⟨k, ⟨hk, hk0⟩, (eq_inv_of_mul_eq_one_left h).symm⟩
      · rintro w ⟨k, ⟨hk, hk0⟩, rfl⟩ h
        exact h k hk (inv_mul_cancel₀ hk0)
    have hCpre : IsPreconnected Uᶜ := by
      rw [e]
      exact hpunct.image _ (continuousOn_inv₀.mono fun v hv => hv.2)
    have hCu : ¬ Bornology.IsBounded Uᶜ := by
      rw [e]
      refine not_isBounded_image_inv (h := id) tendsto_id ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hδ), self_mem_nhdsWithin]
        with x hx hx0 using ⟨hδK hx, hx0⟩
    exact fun w hw => ⟨Uᶜ, hw, Subset.rfl, hCpre, hCu⟩
  obtain ⟨f, γ, hγ, hfd, hfi, hfim, hf0, hfder⟩ :=
    hRiem hUo hUc hUb h0U (hasSqrtOn_of_unholed hUo hUc hUun)
  have hγc : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hfat : ∀ x ∈ disc, ContinuousAt f x :=
    fun x hx => (hfd.differentiableAt (isOpen_disc.mem_nhds hx)).continuousAt
  have hfopen : ∀ s ⊆ disc, IsOpen s → IsOpen (f '' s) :=
    fun s hs hso => isOpen_image_of_deriv_ne hfd hfder hγc hs hso
  have hfne : ∀ x ∈ disc, x ≠ 0 → f x ≠ 0 :=
    fun x hx hx0 h => hx0 (hfi hx zero_mem_disc (h.trans hf0.symm))
  -- the decreasing family
  set V : ℝ → Set ℂ := fun s => {v : ℂ | ∀ x ∈ disc, ‖x‖ ≤ s → v * f x ≠ 1} with hV
  have hKV : ∀ s, K ⊆ V s := by
    intro s v hv x hx _ h
    have hfx : f x ∈ U := hfim ▸ mem_image_of_mem f hx
    exact hfx v hv (by rw [mul_comm]; exact h)
  have hV1 : V 1 ⊆ K := by
    intro v hv
    by_contra hvK
    have hv0 := hne0 v hvK
    have hinv : v⁻¹ ∈ U := by
      intro k hk h
      apply hvK
      have h1 := congrArg (v * ·) h
      simp only [← mul_assoc, mul_inv_cancel₀ hv0, one_mul, mul_one] at h1
      exact h1 ▸ hk
    rw [← hfim] at hinv
    obtain ⟨x, hx, hfx⟩ := hinv
    exact hv x hx (mem_disc.1 hx).le (by rw [hfx, mul_inv_cancel₀ hv0])
  have hVanti : ∀ s t, s ≤ t → V t ⊆ V s := fun s t hst v hv x hx h => hv x hx (h.trans hst)
  have hVopen : ∀ s < 1, IsOpen (V s) := by
    intro s hs
    have hsub : closedBall (0:ℂ) s ⊆ disc := closedBall_subset_ball hs
    have e : V s = {v : ℂ | ∀ x ∈ closedBall (0:ℂ) s, v * f x ≠ 1} := by
      ext v
      constructor
      · intro hv x hx
        exact hv x (hsub hx) (mem_closedBall_zero_iff.1 hx)
      · intro hv x _ hx
        exact hv x (mem_closedBall_zero_iff.2 hx)
    rw [e]
    exact isOpen_forall_mul_ne_one (isCompact_closedBall 0 s) fun x hx => hfat x (hsub hx)
  obtain ⟨s1, hs10, hs11, hs1D⟩ : ∃ s1, 0 < s1 ∧ s1 < 1 ∧ disc ⊆ V s1 := by
    have h1 : ∀ᶠ x in 𝓝 (0:ℂ), ‖f x‖ < 1/2 := by
      have h2 := (hfat 0 zero_mem_disc).norm.tendsto
      rw [hf0, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ε/2) (1/2), lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun v hv x _ hx heq => ?_⟩
    have h3 : ‖f x‖ < 1/2 := by
      apply h
      rw [dist_zero_right]
      exact (hx.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have h4 : ‖v * f x‖ < 1 := by
      rw [norm_mul]
      have := mul_le_mul (mem_disc.1 hv).le h3.le (norm_nonneg _) zero_le_one
      linarith
    rw [heq, norm_one] at h4
    exact lt_irrefl _ h4
  set Om : ℝ → Set ℂ := fun s => connectedComponentIn (interior (V s) ∩ disc) 0 with hOm
  have hgV : ∀ s, g '' disc ⊆ interior (V s) ∩ disc := fun s =>
    subset_inter (interior_maximal (hgK.trans (hKV s)) hgopen) (image_subset_iff.2 hgm)
  have h0O : ∀ s, (0:ℂ) ∈ interior (V s) ∩ disc := fun s => hgV s h0g
  have hgOm : ∀ s, g '' disc ⊆ Om s := fun s =>
    (isPreconnected_disc.image g hgd.continuousOn).subset_connectedComponentIn h0g (hgV s)
  have hOmO : ∀ s, Om s ⊆ interior (V s) ∩ disc := fun s => connectedComponentIn_subset _ _
  have hOmanti : ∀ s t, s ≤ t → Om t ⊆ Om s := fun s t hst =>
    connectedComponentIn_mono 0 (inter_subset_inter_left _ (interior_mono (hVanti s t hst)))
  have hOm1 : Om 1 = g '' disc := Subset.antisymm
    (fun v hv => hint (interior_mono hV1 (hOmO 1 hv).1)) (hgOm 1)
  have hOms1 : Om s1 = disc := Subset.antisymm (fun v hv => (hOmO s1 hv).2)
    (isPreconnected_disc.subset_connectedComponentIn zero_mem_disc
      (subset_inter (interior_maximal hs1D isOpen_disc) Subset.rfl))
  have hOmriem : ∀ s, 0 < s → s < 1 → ∃ (F : ℂ → ℂ) (b : ℝ), MapsOnto F b (Om s) := by
    intro s hs0 hs1
    have hsub : closedBall (0:ℂ) s ⊆ disc := closedBall_subset_ball hs1
    have hOo : IsOpen (interior (V s) ∩ disc) := isOpen_interior.inter isOpen_disc
    have e : (V s)ᶜ = (fun x => (f x)⁻¹) '' {x : ℂ | ‖x‖ ∈ Ioc 0 s} := by
      apply Subset.antisymm
      · intro v hv
        simp only [hV, mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hv
        obtain ⟨x, _, hxs, h⟩ := hv
        have hfx : f x ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
        have hx0 : x ≠ 0 := fun h0 => hfx (h0 ▸ hf0)
        exact ⟨x, ⟨norm_pos_iff.2 hx0, hxs⟩, (eq_inv_of_mul_eq_one_left h).symm⟩
      · rintro v ⟨x, hx, rfl⟩ hv
        have hxD : x ∈ disc := hsub (mem_closedBall_zero_iff.2 hx.2)
        exact hv x hxD hx.2 (inv_mul_cancel₀ (hfne x hxD (norm_pos_iff.1 hx.1)))
    have hpre : IsPreconnected (V s)ᶜ := by
      rw [e]
      refine (isPreconnected_norm_mem isPreconnected_Ioc fun t ht => ht.1.le).image _ ?_
      intro x hx
      have hxD : x ∈ disc := hsub (mem_closedBall_zero_iff.2 hx.2)
      exact ((hfat x hxD).inv₀ (hfne x hxD (norm_pos_iff.1 hx.1))).continuousWithinAt
    have hunb : ¬ Bornology.IsBounded (V s)ᶜ := by
      rw [e]
      have hball : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ∈ ball (0:ℂ) s :=
        nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hs0)
      refine not_isBounded_image_inv (h := f) ?_ ?_
      · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (hfat 0 zero_mem_disc).tendsto
          rw [hf0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
          exact hfne x (ball_subset_ball hs1.le hx) hx0
      · filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
        exact ⟨norm_pos_iff.2 hx0, (mem_ball_zero_iff.1 hx).le⟩
    have hcompl : (interior (V s) ∩ disc)ᶜ = (V s)ᶜ ∪ {v : ℂ | ‖v‖ ∈ Ici 1} := by
      rw [(hVopen s hs1).interior_eq, compl_inter]
      congr 1
      ext v
      simp [mem_disc]
    have hBpre : IsPreconnected (interior (V s) ∩ disc)ᶜ := by
      rw [hcompl]
      obtain ⟨w, hw, hw1⟩ : ∃ w ∈ (V s)ᶜ, 1 ≤ ‖w‖ := by
        by_contra hcon
        push Not at hcon
        exact hunb (isBounded_iff_forall_norm_le.2 ⟨1, fun w hw => (hcon w hw).le⟩)
      exact hpre.union w hw hw1
        (isPreconnected_norm_mem isPreconnected_Ici fun t ht => zero_le_one.trans ht)
    have hBu : ¬ Bornology.IsBounded (interior (V s) ∩ disc)ᶜ := by
      rw [hcompl]
      exact fun h => hunb (h.subset subset_union_left)
    have hOmo : IsOpen (Om s) := hOo.connectedComponentIn
    have hOmc : IsPreconnected (Om s) := isPreconnected_connectedComponentIn
    have hun : Unholed (Om s) := unholed_component hOo hBpre hBu (h0O s)
    obtain ⟨F, b, h1, h2, h3, h4, h5, h6⟩ := hRiem hOmo hOmc
      (isBounded_ball.subset fun v hv => (hOmO s hv).2) (hgOm s h0g)
      (hasSqrtOn_of_unholed hOmo hOmc hun)
    exact ⟨F, b, h1, h2, h3, h4, h5, h6⟩
  have hex : ∀ s : ℝ, ∃ (F : ℂ → ℂ) (b : ℝ), s ∈ Ioc 0 1 → MapsOnto F b (Om s) := by
    intro s
    by_cases hs : s ∈ Ioc (0:ℝ) 1
    swap
    · exact ⟨0, 0, fun h => absurd h hs⟩
    rcases hs.2.lt_or_eq with hlt | heq
    · obtain ⟨F, b, h⟩ := hOmriem s hs.1 hlt
      exact ⟨F, b, fun _ => h⟩
    · refine ⟨g, a, fun _ => ?_⟩
      rw [heq, hOm1]
      exact ⟨ha0, hgd, hgi, rfl, hg0, hgder⟩
  choose F β hF using hex
  have hβanti : ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, s ≤ t → β t ≤ β s := by
    intro s hs t ht hst
    have h1 := hF t ht
    exact (hF s hs).le_of_subset h1.diff h1.zero h1.deriv (h1.image ▸ hOmanti s t hst)
  have h1I : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hs1I : s1 ∈ Ioc (0:ℝ) 1 := ⟨hs10, hs11.le⟩
  have hβ1 : β 1 = a := by
    have h1 := hF 1 h1I
    have h2 : MapsOnto g a (Om 1) := hOm1 ▸ ⟨ha0, hgd, hgi, rfl, hg0, hgder⟩
    exact le_antisymm (h2.le_of_subset h1.diff h1.zero h1.deriv h1.image.subset)
      (h1.le_of_subset h2.diff h2.zero h2.deriv h2.image.subset)
  have hid : MapsOnto id 1 disc :=
    ⟨one_pos, differentiableOn_id, injOn_id _, image_id _, rfl, by simpa using hasDerivAt_id (0:ℂ)⟩
  have hβs1 : β s1 = 1 := by
    have h1 := hF s1 hs1I
    have h2 : MapsOnto id 1 (Om s1) := hOms1.symm ▸ hid
    exact le_antisymm (h2.le_of_subset h1.diff h1.zero h1.deriv h1.image.subset)
      (h1.le_of_subset h2.diff h2.zero h2.deriv h2.image.subset)
  -- continuity from the side of smaller domains
  have habove : ∀ s0 ∈ Ioc (0:ℝ) 1, s0 < 1 → ∀ q < β s0, ∃ s, s0 < s ∧ s < 1 ∧ q < β s := by
    intro s0 hs0 hs01 q hq
    have h0 := hF s0 hs0
    obtain ⟨σ, hσq, hσ1⟩ := exists_between (show max (q / β s0) 0 < 1 from
      max_lt ((div_lt_one h0.pos).2 hq) one_pos)
    have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσq
    have hσn : ‖(σ:ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
    have hσD : closedBall (0:ℂ) σ ⊆ disc := closedBall_subset_ball hσ1
    set C : Set ℂ := F s0 '' closedBall (0:ℂ) σ with hC
    have hCc : IsCompact C :=
      (isCompact_closedBall 0 σ).image_of_continuousOn (h0.diff.continuousOn.mono hσD)
    have hCOm : C ⊆ Om s0 := h0.image ▸ image_mono hσD
    haveI : Nonempty (Ioo s0 1) := (nonempty_Ioo.2 hs01).to_subtype
    have hcover : C ⊆ ⋃ s : Ioo s0 1, V s := by
      intro v hv
      rw [mem_iUnion]
      have hvV : v ∈ V s0 := by
        have h1 := (hOmO s0 (hCOm hv)).1
        exact interior_subset h1
      by_cases h : ∀ x ∈ disc, v * f x ≠ 1
      · obtain ⟨s, hs⟩ := exists_between hs01
        exact ⟨⟨s, hs⟩, fun x hx _ => h x hx⟩
      · push Not at h
        obtain ⟨x, hx, hxv⟩ := h
        have hxs : s0 < ‖x‖ := by
          by_contra h
          exact hvV x hx (not_lt.1 h) hxv
        obtain ⟨s, hs, hsx⟩ := exists_between (lt_min hxs hs01)
        refine ⟨⟨s, hs, hsx.trans_le (min_le_right _ _)⟩, fun y hy hys hyv => ?_⟩
        have hv0 : v ≠ 0 := fun h0 => by rw [h0, zero_mul] at hyv; exact zero_ne_one hyv
        have : y = x := hfi hy hx (mul_left_cancel₀ hv0 (hyv.trans hxv.symm))
        rw [this] at hys
        exact absurd (hys.trans_lt (hsx.trans_le (min_le_left _ _))) (lt_irrefl _)
    obtain ⟨⟨s, hs⟩, hCs⟩ := hCc.elim_directed_cover (fun s : Ioo s0 1 => V s)
      (fun s => hVopen s s.2.2) hcover (fun s t =>
        ⟨⟨min s.1 t.1, lt_min s.2.1 t.2.1, (min_le_left _ _).trans_lt s.2.2⟩,
          hVanti _ _ (min_le_left _ _), hVanti _ _ (min_le_right _ _)⟩)
    refine ⟨s, hs.1, hs.2, ?_⟩
    have hsI : s ∈ Ioc (0:ℝ) 1 := ⟨hs0.1.trans hs.1, hs.2.le⟩
    have hCpre : IsPreconnected C := (convex_closedBall (0:ℂ) σ).isPreconnected.image _
      (h0.diff.continuousOn.mono hσD)
    have h0C : (0:ℂ) ∈ C := ⟨0, mem_closedBall_self hσ0.le, h0.zero⟩
    have hCOms : C ⊆ Om s := by
      refine hCpre.subset_connectedComponentIn h0C (subset_inter ?_ ?_)
      · rw [(hVopen s hs.2).interior_eq]; exact hCs
      · exact fun v hv => (hOmO s0 (hCOm hv)).2
    have hmul : ∀ z ∈ disc, (σ:ℂ)*z ∈ closedBall (0:ℂ) σ := by
      intro z hz
      rw [mem_closedBall_zero_iff, norm_mul, hσn]
      exact mul_le_of_le_one_right hσ0.le (mem_disc.1 hz).le
    set G : ℂ → ℂ := fun z => F s0 ((σ:ℂ)*z) with hG
    have hGd : DifferentiableOn ℂ G disc := fun z hz =>
      ((h0.diff.differentiableAt (isOpen_disc.mem_nhds (hσD (hmul z hz)))).comp z
        (differentiableAt_id.const_mul _)).differentiableWithinAt
    have hGder : HasDerivAt G ((σ * β s0 : ℝ):ℂ) 0 := by
      have h1 : HasDerivAt (F s0) (β s0 : ℂ) ((σ:ℂ)*0) := by rw [mul_zero]; exact h0.deriv
      have h2 := h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul (σ:ℂ))
      refine h2.congr_deriv ?_
      push_cast; ring
    have hle : σ * β s0 ≤ β s := (hF s hsI).le_of_subset hGd (by simp [hG, h0.zero]) hGder
      (by rintro v ⟨z, hz, rfl⟩; exact hCOms (mem_image_of_mem _ (hmul z hz)))
    refine lt_of_lt_of_le ?_ hle
    exact (div_lt_iff₀ h0.pos).1 ((le_max_left _ _).trans_lt hσq)
  -- continuity from the side of larger domains
  have hbelow : ∀ s0 ∈ Ioc (0:ℝ) 1, ∀ q > β s0, ∃ s, 0 < s ∧ s < s0 ∧ β s < q := by
    intro s0 hs0 q hq
    by_contra hcon
    push Not at hcon
    set u : ℕ → ℝ := fun n => s0 - s0 / (n+2) with hu
    have hupos : ∀ n, 0 < u n ∧ u n < s0 := by
      intro n
      have h2 : (0:ℝ) < n+2 := by positivity
      have h3 : s0 / (n+2) < s0 := div_lt_self hs0.1 (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      exact ⟨by simp only [hu]; linarith, by simp only [hu]; linarith [div_pos hs0.1 h2]⟩
    have humono : Monotone u := by
      intro m n hmn
      have : s0 / (n+2) ≤ s0 / (m+2) :=
        div_le_div_of_nonneg_left hs0.1.le (by positivity) (by exact_mod_cast by omega)
      simp only [hu]; linarith
    have hulim : Tendsto u atTop (𝓝 s0) := by
      have h1 : Tendsto (fun n : ℕ => s0 / ((n:ℝ)+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [hu] using h1.const_sub s0
    have huI : ∀ n, u n ∈ Ioc (0:ℝ) 1 := fun n =>
      ⟨(hupos n).1, ((hupos n).2.le).trans hs0.2⟩
    have hFu := fun n => hF (u n) (huI n)
    have hFD : ∀ n, MapsTo (F (u n)) disc disc := fun n z hz =>
      (hOmO (u n) ((hFu n).image ▸ mem_image_of_mem _ hz)).2
    obtain ⟨ν, h, hν, hlim, hhd⟩ := hM isOpen_disc (F := fun n => F (u n))
      (fun n => (hFu n).diff)
      (fun C hC _ => ⟨1, fun n z hz => (mem_disc.1 (hFD n (hC hz))).le⟩)
    have hpt : ∀ z ∈ disc, Tendsto (fun n => F (u (ν n)) z) atTop (𝓝 (h z)) :=
      fun z hz => hlim.tendsto_at hz
    have hh0 : h 0 = 0 := by
      refine tendsto_nhds_unique (hpt 0 zero_mem_disc) ?_
      simp only [(hFu _).zero]
      exact tendsto_const_nhds
    have hdlim : Tendsto (fun n => (β (u (ν n)) : ℂ)) atTop (𝓝 (_root_.deriv h 0)) := by
      have h1 := (hlim.deriv (Eventually.of_forall fun n => (hFu (ν n)).diff)
        isOpen_disc).tendsto_at zero_mem_disc
      exact h1.congr fun n => (hFu (ν n)).deriv.deriv
    have hre : q ≤ (_root_.deriv h 0).re := by
      have h1 := (Complex.continuous_re.tendsto _).comp hdlim
      refine ge_of_tendsto' h1 fun n => ?_
      simpa using hcon (u (ν n)) (hupos _).1 (hupos _).2
    have hreal : _root_.deriv h 0 = ((_root_.deriv h 0).re : ℂ) := by
      have h1 := (Complex.continuous_im.tendsto _).comp hdlim
      have h2 : (_root_.deriv h 0).im = 0 :=
        tendsto_nhds_unique h1 (by
          simp only [Function.comp_def, Complex.ofReal_im]
          exact tendsto_const_nhds)
      exact Complex.ext (by simp) (by simp [h2])
    have h0b := hF s0 hs0
    have hq0 : 0 < (_root_.deriv h 0).re := (h0b.pos.trans hq).trans_le hre
    have hhne : _root_.deriv h 0 ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hq0; exact lt_irrefl _ hq0
    have hhder : HasDerivAt h (_root_.deriv h 0) 0 :=
      (hhd.differentiableAt disc_mem_nhds_zero).hasDerivAt
    have hhopen : IsOpen (h '' disc) :=
      isOpen_image_of_deriv_ne hhd hhder hhne Subset.rfl isOpen_disc
    have hcl : ∀ z ∈ disc, ∀ m, h z ∈ closure (V (u m)) := by
      intro z hz m
      refine mem_closure_of_tendsto (hpt z hz) ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have h1 : F (u (ν n)) z ∈ V (u (ν n)) :=
        interior_subset (hOmO _ ((hFu (ν n)).image ▸ mem_image_of_mem _ hz)).1
      exact hVanti _ _ (humono (hn.trans hν.le_apply)) h1
    have hhV : h '' disc ⊆ V s0 := by
      intro v hv x hx hxs hxv
      have hv0 : v ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxv; exact zero_ne_one hxv
      have hfx : f x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hxv; exact zero_ne_one hxv
      have hx0 : x ≠ 0 := fun h0 => hfx (h0 ▸ hf0)
      have hveq : (f x)⁻¹ = v := (eq_inv_of_mul_eq_one_left hxv).symm
      have h1 : ∀ᶠ t : ℝ in 𝓝 1, (f ((t:ℂ)*x))⁻¹ ∈ h '' disc ∧ (t:ℂ)*x ∈ disc := by
        have hc : Tendsto (fun t : ℝ => (t:ℂ)*x) (𝓝 1) (𝓝 x) := by
          have : Continuous (fun t : ℝ => (t:ℂ)*x) := by fun_prop
          simpa using this.tendsto 1
        have h2 := (((hfat x hx).inv₀ hfx).tendsto).comp hc
        refine (h2.eventually (hhopen.mem_nhds ?_)).and (hc.eventually (isOpen_disc.mem_nhds hx))
        show (f x)⁻¹ ∈ h '' disc
        rw [hveq]; exact hv
      have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
      obtain ⟨t, ⟨htv, htD⟩, ht⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
      set y : ℂ := (t:ℂ)*x with hy
      have hys : ‖y‖ < s0 := by
        rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_lt_of_lt_one_left (norm_pos_iff.2 hx0) ht.2).trans_le hxs
      have hy0 : y ≠ 0 := mul_ne_zero (by exact_mod_cast ht.1.ne') hx0
      have hfy := hfne y htD hy0
      obtain ⟨m, hm⟩ := (hulim.eventually_const_lt hys).exists
      obtain ⟨z, hz, hzv⟩ := htv
      have h3 := hcl z hz m
      rw [hzv] at h3
      have hball : ball (0:ℂ) (u m) ⊆ disc := ball_subset_ball (huI m).2
      have hN : {w : ℂ | w⁻¹ ∈ f '' ball (0:ℂ) (u m)} ∩ {w | w ≠ 0} ∈ 𝓝 (f y)⁻¹ := by
        have h4 : f '' ball (0:ℂ) (u m) ∈ 𝓝 ((f y)⁻¹)⁻¹ := by
          rw [inv_inv]
          exact (hfopen _ hball isOpen_ball).mem_nhds
            (mem_image_of_mem f (mem_ball_zero_iff.2 hm))
        exact inter_mem ((continuousAt_inv₀ (inv_ne_zero hfy)).preimage_mem_nhds h4)
          (isOpen_ne.mem_nhds (inv_ne_zero hfy))
      obtain ⟨w, ⟨⟨x', hx', hfx'⟩, hw0⟩, hwV⟩ := mem_closure_iff_nhds.1 h3 _ hN
      exact hwV x' (hball hx') (mem_ball_zero_iff.1 hx').le (by rw [hfx', mul_inv_cancel₀ hw0])
    have hhOm : h '' disc ⊆ Om s0 := by
      refine (isPreconnected_disc.image h hhd.continuousOn).subset_connectedComponentIn
        ⟨0, zero_mem_disc, hh0⟩ (subset_inter (interior_maximal hhV hhopen) ?_)
      have h1 : h '' disc ⊆ closedBall (0:ℂ) 1 := by
        rintro v ⟨z, hz, rfl⟩
        refine isClosed_closedBall.mem_of_tendsto (hpt z hz) (Eventually.of_forall fun n => ?_)
        exact ball_subset_closedBall (hFD _ hz)
      have h2 := interior_maximal h1 hhopen
      rwa [interior_closedBall (0:ℂ) one_ne_zero] at h2
    have hle : (_root_.deriv h 0).re ≤ β s0 :=
      h0b.le_of_subset hhd hh0 (hreal ▸ hhder) hhOm
    exact absurd (hre.trans hle) (not_le.2 hq)
  have hβc : ContinuousOn β (Icc s1 1) := by
    rw [Metric.continuousOn_iff]
    intro s0 hs0 ε hε
    have hs0I : s0 ∈ Ioc (0:ℝ) 1 := ⟨hs10.trans_le hs0.1, hs0.2⟩
    obtain ⟨d1, hd1, h1⟩ : ∃ d > 0, ∀ s ∈ Icc s1 1, s0 ≤ s → s - s0 < d → β s0 - ε < β s := by
      rcases hs0.2.lt_or_eq with hlt | heq
      · obtain ⟨t, ht0, ht1, htq⟩ := habove s0 hs0I hlt (β s0 - ε) (by linarith)
        refine ⟨t - s0, sub_pos.2 ht0, fun s hs hss hsd => htq.trans_le ?_⟩
        exact hβanti s ⟨hs10.trans_le hs.1, hs.2⟩ t ⟨hs0I.1.trans ht0, ht1.le⟩ (by linarith)
      · refine ⟨1, one_pos, fun s hs hss _ => ?_⟩
        have : s = s0 := le_antisymm (heq ▸ hs.2) hss
        rw [this]; linarith
    obtain ⟨t, ht0, ht1, htq⟩ := hbelow s0 hs0I (β s0 + ε) (by linarith)
    refine ⟨min d1 (s0 - t), lt_min hd1 (sub_pos.2 ht1), fun s hs hsd => ?_⟩
    have hsI : s ∈ Ioc (0:ℝ) 1 := ⟨hs10.trans_le hs.1, hs.2⟩
    rw [Real.dist_eq, abs_lt] at hsd ⊢
    have hm1 := min_le_left d1 (s0 - t)
    have hm2 := min_le_right d1 (s0 - t)
    rcases le_total s0 s with hss | hss
    · have h2 := h1 s hs hss (by linarith [hsd.2])
      have h3 := hβanti s0 hs0I s hsI hss
      exact ⟨by linarith, by linarith⟩
    · have h2 := hβanti s hsI s0 hs0I hss
      have h3 := hβanti t ⟨ht0, ht1.le.trans hs0I.2⟩ s hsI (by linarith [hsd.1])
      exact ⟨by linarith, by linarith⟩
  -- normalized time
  set T : ℝ := Real.log (1/a) with hT
  have hτ : ∀ l : ℝ, ∃ s : ℝ, l ∈ Icc 0 T → s ∈ Icc s1 1 ∧ β s = a * Real.exp l := by
    intro l
    by_cases hl : l ∈ Icc 0 T
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    have h1 : a * Real.exp l ∈ Icc (β 1) (β s1) := by
      rw [hβ1, hβs1]
      constructor
      · exact le_mul_of_one_le_right ha0.le (Real.one_le_exp hl.1)
      · have h2 := Real.exp_le_exp.2 hl.2
        rw [hT, Real.exp_log (one_div_pos.2 ha0)] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 ha0.le
        rwa [mul_one_div_cancel ha0.ne'] at h3
    obtain ⟨s, hs, h2⟩ := intermediate_value_Icc' hs11.le hβc h1
    exact ⟨s, fun _ => ⟨hs, h2⟩⟩
  choose τ hτ using hτ
  have hτI : ∀ l ∈ Icc 0 T, τ l ∈ Ioc (0:ℝ) 1 := fun l hl =>
    ⟨hs10.trans_le (hτ l hl).1.1, (hτ l hl).1.2⟩
  have hmap : ∀ l, ∃ ω : ℂ → ℂ, l ∈ Icc 0 T → DiskMap ω (Real.exp (-l)) ∧
      EqOn (F (τ l) ∘ ω) g disc := by
    intro l
    by_cases hl : l ∈ Icc 0 T
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    have h1 := hF (τ l) (hτI l hl)
    have hb : (β (τ l) : ℂ) ≠ 0 := by exact_mod_cast h1.pos.ne'
    obtain ⟨ω, hd, hm, h0, hcomp, hω⟩ := exists_factor hgd h1.diff h1.inj
      (h1.image.symm ▸ hgOm (τ l)) hg0 h1.zero hgder h1.deriv hb
    refine ⟨ω, fun _ => ⟨⟨hd.analyticOnNhd isOpen_disc, hm, ?_, h0, ?_⟩, hcomp⟩⟩
    · intro x hx y hy h
      apply hgi hx hy
      rw [← hcomp hx, ← hcomp hy, comp_apply, comp_apply, h]
    · refine hω.congr_deriv ?_
      rw [(hτ l hl).2, Real.exp_neg]
      push_cast
      have : (Complex.exp l) ≠ 0 := Complex.exp_ne_zero _
      field_simp
  choose φ hφ using hmap
  have htrans : ∀ l m : ℝ, ∃ ω : ℂ → ℂ, 0 ≤ l → l ≤ m → m ≤ T →
      DiskMap ω (Real.exp (l-m)) ∧ EqOn (F (τ m) ∘ ω) (F (τ l)) disc := by
    intro l m
    by_cases h : 0 ≤ l ∧ l ≤ m ∧ m ≤ T
    swap
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    have hl : l ∈ Icc 0 T := ⟨h.1, h.2.1.trans h.2.2⟩
    have hm : m ∈ Icc 0 T := ⟨h.1.trans h.2.1, h.2.2⟩
    have h1 := hF (τ l) (hτI l hl)
    have h2 := hF (τ m) (hτI m hm)
    have hτle : τ m ≤ τ l := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 := hβanti (τ l) (hτI l hl) (τ m) (hτI m hm) hlt.le
      rw [(hτ l hl).2, (hτ m hm).2] at h3
      have h4 : m ≤ l := Real.exp_le_exp.1 (le_of_mul_le_mul_left h3 ha0)
      have h5 : l = m := le_antisymm h.2.1 h4
      rw [h5] at hlt
      exact lt_irrefl _ hlt
    have hb : (β (τ m) : ℂ) ≠ 0 := by exact_mod_cast h2.pos.ne'
    have hsub : F (τ l) '' disc ⊆ F (τ m) '' disc := by
      rw [h1.image, h2.image]; exact hOmanti _ _ hτle
    obtain ⟨ω, hd, hmaps, h0, hcomp, hω⟩ := exists_factor h1.diff h2.diff h2.inj hsub
      h1.zero h2.zero h1.deriv h2.deriv hb
    refine ⟨ω, fun _ _ _ => ⟨⟨hd.analyticOnNhd isOpen_disc, hmaps, ?_, h0, ?_⟩, hcomp⟩⟩
    · intro x hx y hy hxy
      apply h1.inj hx hy
      rw [← hcomp hx, ← hcomp hy, comp_apply, comp_apply, hxy]
    · refine hω.congr_deriv ?_
      rw [(hτ l hl).2, (hτ m hm).2, Real.exp_sub]
      push_cast
      have hne : (a:ℂ) ≠ 0 := hac
      have : (Complex.exp m) ≠ 0 := Complex.exp_ne_zero _
      field_simp
  choose χ hχ using htrans
  have hTI : T ∈ Icc 0 T := ⟨Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith), le_rfl⟩
  have h0I : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hTI.1⟩
  refine ⟨φ, χ, ⟨fun l hl => (hφ l hl).1, ?_, fun l m h1 h2 h3 => (hχ l m h1 h2 h3).1, ?_⟩, ?_⟩
  · have h1 := (hφ 0 h0I).1
    have h2 : HasDerivAt (φ 0) 1 0 := by simpa using h1.at_origin
    exact eqOn_id_of_disk h1.analytic.differentiableOn h1.maps h1.fixed_zero h2
  · intro l m h1 h2 h3 z hz
    have hl : l ∈ Icc 0 T := ⟨h1, h2.trans h3⟩
    have hm : m ∈ Icc 0 T := ⟨h1.trans h2, h3⟩
    have hFm := hF (τ m) (hτI m hm)
    have hDφ := (hφ l hl).1.maps hz
    have hDχ := (hχ l m h1 h2 h3).1.maps hDφ
    apply hFm.inj ((hφ m hm).1.maps hz) hDχ
    have e1 : F (τ m) (φ m z) = g z := (hφ m hm).2 hz
    have e2 : F (τ m) (χ l m (φ l z)) = F (τ l) (φ l z) := (hχ l m h1 h2 h3).2 hDφ
    have e3 : F (τ l) (φ l z) = g z := (hφ l hl).2 hz
    show F (τ m) (φ m z) = F (τ m) (χ l m (φ l z))
    rw [e1, e2, e3]
  · intro z hz
    have hFT := hF (τ T) (hτI T hTI)
    have hβT : β (τ T) = 1 := by
      rw [(hτ T hTI).2, hT, Real.exp_log (one_div_pos.2 ha0), mul_one_div_cancel ha0.ne']
    have hFD : MapsTo (F (τ T)) disc disc := fun w hw =>
      (hOmO (τ T) (hFT.image ▸ mem_image_of_mem _ hw)).2
    have h1 : HasDerivAt (F (τ T)) 1 0 := by simpa [hβT] using hFT.deriv
    have hid' := eqOn_id_of_disk hFT.diff hFD hFT.zero h1
    have h2 : F (τ T) (φ T z) = g z := (hφ T hTI).2 hz
    rw [hid' ((hφ T hTI).1.maps hz)] at h2
    exact h2

end Springer
