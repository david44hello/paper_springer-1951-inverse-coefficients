module

public import Springer.ConformalBasic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

set_option backward.proofsInPublic true
@[expose] public section

/-!
Zero-free holomorphic functions on an unholed domain have holomorphic square roots.

The proof integrates along finite families of segments.  A point outside the domain has a
continuous logarithm of `w - a` on every compact subset of the domain, which gives Dixon's
form of Cauchy's theorem and from it primitives.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real NNReal

namespace Springer

/-- An integral over `[0,1]` of functions holomorphic in `z` is holomorphic in `z`. -/
theorem differentiableOn_integral_unit {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (U ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun z => Φ z t) U) :
    DifferentiableOn ℂ (fun z => ∫ t in (0:ℝ)..1, Φ z t) U := by
  intro z0 hz0
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hU z0 hz0
  set r : ℝ≥0 := ⟨R/2, by positivity⟩ with hr
  have hrR : (r:ℝ) = R/2 := rfl
  have hr0 : (0:ℝ) < r := by rw [hrR]; positivity
  have hsub' : closedBall z0 (r:ℝ) ⊆ U :=
    (closedBall_subset_ball (by rw [hrR]; linarith)).trans hsub
  set F : ℂ → ℂ := fun z => ∫ t in (0:ℝ)..1, Φ z t with hF
  have hFc : ContinuousOn F (closedBall z0 (r:ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    have hg : Continuous (fun p : closedBall z0 (r:ℝ) × ℝ =>
        Φ p.1 (projIcc (0:ℝ) 1 zero_le_one p.2)) := by
      refine hc.comp_continuous (f := fun p : closedBall z0 (r:ℝ) × ℝ =>
        ((p.1:ℂ), (projIcc (0:ℝ) 1 zero_le_one p.2 : ℝ))) ?_ ?_
      · exact (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      · intro p; exact ⟨hsub' p.1.2, (projIcc (0:ℝ) 1 zero_le_one p.2).2⟩
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (x : closedBall z0 (r:ℝ)) (t : ℝ) =>
        Φ x (projIcc (0:ℝ) 1 zero_le_one t)) hg 0 1
    refine h.congr fun x => ?_
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [projIcc_of_mem zero_le_one ht]
  have hci : CircleIntegrable F z0 r :=
    (hFc.mono sphere_subset_closedBall).circleIntegrable r.coe_nonneg
  have hps := hasFPowerSeriesOn_cauchy_integral hci (show (0:ℝ≥0) < r by exact_mod_cast hr0)
  have heq : EqOn F (fun w => (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ z in C(z0, r), (z - w)⁻¹ • F z) (ball z0 (r:ℝ)) := by
    intro w hw
    have h1 : ∀ t ∈ Icc (0:ℝ) 1,
        (∮ z in C(z0, r), (z - w)⁻¹ • Φ z t) = (2 * π * Complex.I : ℂ) • Φ w t :=
      fun t ht => ((hd t ht).mono hsub').circleIntegral_sub_inv_smul hw
    have hmem : ∀ θ : ℝ, circleMap z0 r θ ∈ closedBall z0 (r:ℝ) :=
      fun θ => circleMap_mem_closedBall z0 r.coe_nonneg θ
    have hne : ∀ θ : ℝ, circleMap z0 r θ - w ≠ 0 := by
      intro θ h0
      have h2 := circleMap_mem_sphere z0 r.coe_nonneg θ
      rw [sub_eq_zero.1 h0, mem_sphere] at h2
      rw [mem_ball] at hw
      linarith
    set H : ℝ → ℝ → ℂ := fun θ t =>
      deriv (circleMap z0 r) θ • (circleMap z0 r θ - w)⁻¹ • Φ (circleMap z0 r θ) t with hH
    have hHc : ContinuousOn (Function.uncurry H) (uIcc 0 (2*π) ×ˢ uIcc (0:ℝ) 1) := by
      have e : Function.uncurry H = fun p : ℝ × ℝ => (circleMap 0 r p.1 * Complex.I) *
          ((circleMap z0 r p.1 - w)⁻¹ * Φ (circleMap z0 r p.1) p.2) := by
        funext p; simp [Function.uncurry, hH, deriv_circleMap, smul_eq_mul]
      rw [e, uIcc_of_le zero_le_one]
      have hcm : Continuous (fun p : ℝ × ℝ => circleMap z0 r p.1) :=
        (continuous_circleMap z0 r).comp continuous_fst
      refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
      · exact (((continuous_circleMap 0 r).comp continuous_fst).mul continuous_const).continuousOn
      · exact ((hcm.sub continuous_const).continuousOn).inv₀ (fun p _ => hne p.1)
      · exact hc.comp (f := fun p : ℝ × ℝ => (circleMap z0 r p.1, p.2))
          (hcm.prodMk continuous_snd).continuousOn (fun p hp => ⟨hsub' (hmem p.1), hp.2⟩)
    have hHi : IntegrableOn (Function.uncurry H) (uIoc 0 (2*π) ×ˢ uIoc (0:ℝ) 1) :=
      (hHc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have h2 : (∮ z in C(z0, r), (z - w)⁻¹ • F z)
        = ∫ t in (0:ℝ)..1, ∮ z in C(z0, r), (z - w)⁻¹ • Φ z t := by
      simp only [circleIntegral, hF, ← intervalIntegral.integral_smul]
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap hHi
    have h3 : (∫ t in (0:ℝ)..1, ∮ z in C(z0, r), (z - w)⁻¹ • Φ z t)
        = ∫ t in (0:ℝ)..1, (2 * π * Complex.I : ℂ) • Φ w t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact h1 t ht
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    show F w = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(z0, r), (z - w)⁻¹ • F z
    rw [h2, h3, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have hev : F =ᶠ[𝓝 z0] fun w => (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ z in C(z0, r), (z - w)⁻¹ • F z :=
    heq.eventuallyEq_of_mem (ball_mem_nhds z0 hr0)
  exact (hps.analyticAt.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-! ### Segments and finite families of segments -/

/-- The point at parameter `t` of the segment `e`. -/
def segPoint (e : ℂ × ℂ) (t : ℝ) : ℂ := e.1 + (t:ℂ) * (e.2 - e.1)

/-- The integral of `g` along the segment from `e.1` to `e.2`. -/
def segInt (g : ℂ → ℂ) (e : ℂ × ℂ) : ℂ := ∫ t in (0:ℝ)..1, g (segPoint e t) * (e.2 - e.1)

/-- The integral of `g` along a family of segments. -/
def chainInt (g : ℂ → ℂ) (c : List (ℂ × ℂ)) : ℂ := (c.map (segInt g)).sum

/-- The sum of the increments of `F` over a family of segments. -/
def chainDiff (F : ℂ → ℂ) (c : List (ℂ × ℂ)) : ℂ := (c.map fun e => F e.2 - F e.1).sum

/-- The points covered by a family of segments. -/
def chainTrace (c : List (ℂ × ℂ)) : Set ℂ := ⋃ e ∈ c, segment ℝ e.1 e.2

lemma continuous_segPoint (e : ℂ × ℂ) : Continuous (segPoint e) := by
  unfold segPoint; fun_prop

lemma segPoint_mem (e : ℂ × ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    segPoint e t ∈ segment ℝ e.1 e.2 := by
  rw [segment_eq_image']
  exact ⟨t, ht, by simp [segPoint, Complex.real_smul]⟩

lemma segment_subset_chainTrace {c : List (ℂ × ℂ)} {e : ℂ × ℂ} (he : e ∈ c) :
    segment ℝ e.1 e.2 ⊆ chainTrace c :=
  fun _ hz => mem_biUnion he hz

lemma segPoint_mem_chainTrace {c : List (ℂ × ℂ)} {e : ℂ × ℂ} (he : e ∈ c) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : segPoint e t ∈ chainTrace c :=
  segment_subset_chainTrace he (segPoint_mem e ht)

lemma isCompact_chainTrace (c : List (ℂ × ℂ)) : IsCompact (chainTrace c) := by
  refine c.finite_toSet.isCompact_biUnion fun e _ => ?_
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

lemma chainTrace_append (c d : List (ℂ × ℂ)) :
    chainTrace (c ++ d) = chainTrace c ∪ chainTrace d := by
  ext z; simp [chainTrace, or_and_right, exists_or]

lemma chainTrace_map_swap (c : List (ℂ × ℂ)) : chainTrace (c.map Prod.swap) = chainTrace c := by
  ext z
  simp only [chainTrace, mem_iUnion, List.mem_map]
  constructor
  · rintro ⟨e, ⟨d, hd, rfl⟩, hz⟩
    exact ⟨d, hd, by rwa [segment_symm]⟩
  · rintro ⟨d, hd, hz⟩
    exact ⟨d.swap, ⟨d, hd, rfl⟩, by rwa [Prod.fst_swap, Prod.snd_swap, segment_symm]⟩

lemma chainInt_append (g : ℂ → ℂ) (c d : List (ℂ × ℂ)) :
    chainInt g (c ++ d) = chainInt g c + chainInt g d := by
  simp [chainInt]

lemma chainDiff_append (F : ℂ → ℂ) (c d : List (ℂ × ℂ)) :
    chainDiff F (c ++ d) = chainDiff F c + chainDiff F d := by
  simp [chainDiff]

lemma segInt_swap (g : ℂ → ℂ) (e : ℂ × ℂ) : segInt g e.swap = -segInt g e := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => g (segPoint e t) * (e.2 - e.1)) (a := (0:ℝ)) (b := 1) 1
  simp only [sub_self, sub_zero] at h
  unfold segInt
  rw [← h, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  have hp : segPoint e.swap t = segPoint e (1 - t) := by
    simp only [segPoint, Prod.fst_swap, Prod.snd_swap]
    push_cast; ring
  simp only [hp, Prod.fst_swap, Prod.snd_swap]
  ring

lemma chainInt_map_swap (g : ℂ → ℂ) (c : List (ℂ × ℂ)) :
    chainInt g (c.map Prod.swap) = -chainInt g c := by
  induction c with
  | nil => simp [chainInt]
  | cons e c ih =>
    simp only [chainInt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, segInt_swap]; ring

lemma chainDiff_map_swap (F : ℂ → ℂ) (c : List (ℂ × ℂ)) :
    chainDiff F (c.map Prod.swap) = -chainDiff F c := by
  induction c with
  | nil => simp [chainDiff]
  | cons e c ih =>
    simp only [chainDiff, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Prod.fst_swap, Prod.snd_swap]; ring

lemma segInt_congr {g h : ℂ → ℂ} {e : ℂ × ℂ} (hgh : EqOn g h (segment ℝ e.1 e.2)) :
    segInt g e = segInt h e := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  show g (segPoint e t) * (e.2 - e.1) = h (segPoint e t) * (e.2 - e.1)
  rw [hgh (segPoint_mem e ht)]

lemma chainInt_congr {g h : ℂ → ℂ} {c : List (ℂ × ℂ)} (hgh : EqOn g h (chainTrace c)) :
    chainInt g c = chainInt h c := by
  unfold chainInt
  congr 1
  exact List.map_congr_left fun e he => segInt_congr (hgh.mono (segment_subset_chainTrace he))

lemma intervalIntegrable_seg {g : ℂ → ℂ} {e : ℂ × ℂ} (hg : ContinuousOn g (segment ℝ e.1 e.2)) :
    IntervalIntegrable (fun t => g (segPoint e t) * (e.2 - e.1)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hg.comp (continuous_segPoint e).continuousOn
    (fun t ht => segPoint_mem e ht)).mul continuousOn_const

lemma chainInt_sub_const_mul {g h : ℂ → ℂ} (k : ℂ) {c : List (ℂ × ℂ)}
    (hg : ContinuousOn g (chainTrace c)) (hh : ContinuousOn h (chainTrace c)) :
    chainInt (fun w => g w - k * h w) c = chainInt g c - k * chainInt h c := by
  induction c with
  | nil => simp [chainInt]
  | cons e c ih =>
    have he : segment ℝ e.1 e.2 ⊆ chainTrace (e :: c) :=
      segment_subset_chainTrace List.mem_cons_self
    have hc : chainTrace c ⊆ chainTrace (e :: c) := by
      refine iUnion₂_subset fun d hd => segment_subset_chainTrace (List.mem_cons_of_mem _ hd)
    have h1 : segInt (fun w => g w - k * h w) e = segInt g e - k * segInt h e := by
      unfold segInt
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intervalIntegrable_seg (hg.mono he))
        ((intervalIntegrable_seg (hh.mono he)).const_mul k)]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    have h2 := ih (hg.mono hc) (hh.mono hc)
    simp only [chainInt, List.map_cons, List.sum_cons] at h2 ⊢
    rw [h1, h2]; ring

lemma segInt_eq_sub {g f : ℂ → ℂ} {e : ℂ × ℂ} (hf : ContinuousOn f (segment ℝ e.1 e.2))
    (hg : ∀ w ∈ segment ℝ e.1 e.2, HasDerivAt g (f w) w) : segInt f e = g e.2 - g e.1 := by
  have hp : ∀ t : ℝ, HasDerivAt (segPoint e) (e.2 - e.1) t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const (e.2 - e.1)).const_add e.1
    simp only [id_eq, Complex.ofReal_one, one_mul] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t => g (segPoint e t)) (f' := fun t => f (segPoint e t) * (e.2 - e.1))
    (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact (hg _ (segPoint_mem e ht)).comp t (hp t))
    (intervalIntegrable_seg hf)
  have h0 : segPoint e 0 = e.1 := by simp [segPoint]
  have h1 : segPoint e 1 = e.2 := by simp [segPoint]
  rw [h0, h1] at h
  exact h

/-! ### Continuous logarithms of `w - a` -/

/-- `w - a` has a continuous logarithm for `w` in `K`. -/
def HasLogOn (K : Set ℂ) (a : ℂ) : Prop :=
  ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ w ∈ K, Complex.exp (L w) = w - a

lemma HasLogOn.notMem {K : Set ℂ} {a : ℂ} (h : HasLogOn K a) : a ∉ K := by
  obtain ⟨L, _, hL⟩ := h
  intro ha
  have := hL a ha
  rw [sub_self] at this
  exact Complex.exp_ne_zero _ this

lemma one_sub_mem_slitPlane {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have := Complex.re_le_norm x
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma HasLogOn.of_close {K : Set ℂ} {a b : ℂ} (h : HasLogOn K a)
    (hab : ∀ w ∈ K, ‖b - a‖ < ‖w - a‖) : HasLogOn K b := by
  have haK := h.notMem
  obtain ⟨L, hLc, hL⟩ := h
  have hne : ∀ w ∈ K, w - a ≠ 0 := fun w hw h0 => haK (sub_eq_zero.1 h0 ▸ hw)
  have hslit : ∀ w ∈ K, 1 - (b - a) / (w - a) ∈ Complex.slitPlane := by
    intro w hw
    apply one_sub_mem_slitPlane
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne w hw))]
    exact hab w hw
  refine ⟨fun w => L w + Complex.log (1 - (b - a) / (w - a)), hLc.add ?_, ?_⟩
  · refine ContinuousOn.clog ?_ hslit
    exact continuousOn_const.sub
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne)
  · intro w hw
    rw [Complex.exp_add, hL w hw, Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw))]
    have := hne w hw
    field_simp
    ring

lemma hasLogOn_of_large {K : Set ℂ} {R : ℝ} {b : ℂ} (hR : 0 ≤ R) (hK : ∀ w ∈ K, ‖w‖ ≤ R)
    (hb : R < ‖b‖) : HasLogOn K b := by
  have hb0 : b ≠ 0 := norm_pos_iff.1 (hR.trans_lt hb)
  have hslit : ∀ w ∈ K, 1 - w / b ∈ Complex.slitPlane := by
    intro w hw
    apply one_sub_mem_slitPlane
    rw [norm_div, div_lt_one (norm_pos_iff.2 hb0)]
    exact (hK w hw).trans_lt hb
  refine ⟨fun w => Complex.log (-b) + Complex.log (1 - w / b), continuousOn_const.add ?_, ?_⟩
  · exact ContinuousOn.clog (continuousOn_const.sub (continuousOn_id.div_const b)) hslit
  · intro w hw
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hb0),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw))]
    field_simp
    ring

lemma exists_dist_of_notMem {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : a ∉ K) :
    ∃ δ > 0, ∀ w ∈ K, δ ≤ ‖w - a‖ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl a ha
  refine ⟨δ, hδ, fun w hw => ?_⟩
  by_contra h
  rw [not_le, ← dist_eq_norm] at h
  exact hsub (mem_ball.2 h) hw

lemma isOpen_hasLogOn {K : Set ℂ} (hK : IsCompact K) : IsOpen {a | HasLogOn K a} := by
  rw [Metric.isOpen_iff]
  intro a ha
  obtain ⟨δ, hδ, h⟩ := exists_dist_of_notMem hK (HasLogOn.notMem ha)
  refine ⟨δ, hδ, fun b hb => ?_⟩
  rw [mem_ball, dist_eq_norm] at hb
  exact HasLogOn.of_close ha fun w hw => hb.trans_le (h w hw)

lemma isOpen_not_hasLogOn {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {a | a ∉ K ∧ ¬ HasLogOn K a} := by
  rw [Metric.isOpen_iff]
  rintro a ⟨haK, ha⟩
  obtain ⟨δ, hδ, h⟩ := exists_dist_of_notMem hK haK
  refine ⟨δ/2, by positivity, fun b hb => ?_⟩
  rw [mem_ball, dist_eq_norm] at hb
  have hbw : ∀ w ∈ K, ‖a - b‖ < ‖w - b‖ := by
    intro w hw
    have h1 := h w hw
    have h2 : ‖w - a‖ ≤ ‖w - b‖ + ‖b - a‖ := norm_sub_le_norm_sub_add_norm_sub w b a
    rw [norm_sub_rev a b]
    linarith
  refine ⟨fun hbK => ?_, fun hlog => ha (hlog.of_close hbw)⟩
  have h1 := h b hbK
  linarith

lemma hasLogOn_of_unholed {U K : Set ℂ} (h : Unholed U) (hK : IsCompact K) (hKU : K ⊆ U)
    {a : ℂ} (ha : a ∉ U) : HasLogOn K a := by
  obtain ⟨C, haC, hCU, hCp, hCb⟩ := h a ha
  obtain ⟨R, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hCK : ∀ z ∈ C, z ∉ K := fun z hz hzK => hCU hz (hKU hzK)
  have hbig : ∃ b ∈ C, R < ‖b‖ := by
    by_contra hcon
    push Not at hcon
    exact hCb (isBounded_iff_forall_norm_le.2 ⟨R, hcon⟩)
  obtain ⟨b, hbC, hb⟩ := hbig
  have hsub : C ⊆ {z | HasLogOn K z} := by
    refine hCp.subset_left_of_subset_union (isOpen_hasLogOn hK) (isOpen_not_hasLogOn hK)
      ?_ ?_ ⟨b, hbC, hasLogOn_of_large hR.1.le hR.2 hb⟩
    · exact disjoint_left.2 fun z hz hz' => hz'.2 hz
    · intro z hz
      by_cases hl : HasLogOn K z
      · exact Or.inl hl
      · exact Or.inr ⟨hCK z hz, hl⟩
  exact hsub haC

/-- A family of segments whose increments cancel does not wind around a point with a logarithm. -/
lemma chainInt_inv_eq_zero {c : List (ℂ × ℂ)} (hcyc : ∀ F, chainDiff F c = 0) {a : ℂ}
    (ha : HasLogOn (chainTrace c) a) : chainInt (fun w => (w - a)⁻¹) c = 0 := by
  have haK := ha.notMem
  obtain ⟨L, hLc, hL⟩ := ha
  have hseg : ∀ e ∈ c, segInt (fun w => (w - a)⁻¹) e = L e.2 - L e.1 := by
    intro e he
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, segPoint e t ∈ chainTrace c :=
      fun t ht => segPoint_mem_chainTrace he ht
    have hne : ∀ t ∈ Icc (0:ℝ) 1, segPoint e t - a ≠ 0 :=
      fun t ht h0 => haK (sub_eq_zero.1 h0 ▸ hmem t ht)
    set m : ℝ → ℂ := fun t => L (segPoint e t) with hm
    have hmc : ContinuousOn m (Icc 0 1) :=
      hLc.comp (continuous_segPoint e).continuousOn hmem
    have hp : ∀ t : ℝ, HasDerivAt (segPoint e) (e.2 - e.1) t := by
      intro t
      have h := ((hasDerivAt_id t).ofReal_comp.mul_const (e.2 - e.1)).const_add e.1
      simp only [id_eq, Complex.ofReal_one, one_mul] at h
      exact h
    have hmd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt m ((segPoint e t - a)⁻¹ * (e.2 - e.1)) t := by
      intro t ht
      have ht' := Ioo_subset_Icc_self ht
      have hnhds : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hmt : ContinuousAt m t := hmc.continuousAt hnhds
      set q : ℝ → ℂ := fun s => (segPoint e s - a) / (segPoint e t - a) with hq
      have hq1 : q t = 1 := div_self (hne t ht')
      have hqd : HasDerivAt q ((e.2 - e.1) / (segPoint e t - a)) t :=
        ((hp t).sub_const a).div_const _
      have hlog : HasDerivAt (fun s => m t + Complex.log (q s))
          ((e.2 - e.1) / (segPoint e t - a)) t := by
        have h := (hqd.clog_real (by rw [hq1]; exact Complex.one_mem_slitPlane)).const_add (m t)
        rwa [hq1, div_one] at h
      have hsmall : ∀ᶠ s in 𝓝 t, ‖m s - m t‖ < π := by
        have h : Tendsto (fun s => ‖m s - m t‖) (𝓝 t) (𝓝 0) := by
          have := (hmt.sub_const (m t)).norm
          simpa [ContinuousAt] using this
        exact h.eventually (gt_mem_nhds Real.pi_pos)
      have hev : m =ᶠ[𝓝 t] fun s => m t + Complex.log (q s) := by
        filter_upwards [hsmall, hnhds] with s hs hsI
        have hqs : q s = Complex.exp (m s - m t) := by
          rw [Complex.exp_sub, hm]
          simp only [hq]
          rw [hL _ (hmem s hsI), hL _ (hmem t ht')]
        have him : |(m s - m t).im| < π := (Complex.abs_im_le_norm _).trans_lt hs
        rw [abs_lt] at him
        rw [hqs, Complex.log_exp him.1 him.2.le]
        ring
      have h := hlog.congr_of_eventuallyEq hev
      rwa [div_eq_inv_mul] at h
    have hint : IntervalIntegrable (fun t => (segPoint e t - a)⁻¹ * (e.2 - e.1)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (((continuous_segPoint e).sub continuous_const).continuousOn.inv₀ hne).mul
        continuousOn_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hmc hmd hint
    have h0 : segPoint e 0 = e.1 := by simp [segPoint]
    have h1 : segPoint e 1 = e.2 := by simp [segPoint]
    simp only [hm, h0, h1] at h
    exact h
  have : chainInt (fun w => (w - a)⁻¹) c = chainDiff L c := by
    unfold chainInt chainDiff
    congr 1
    exact List.map_congr_left hseg
  rw [this, hcyc]

/-! ### Dixon's argument -/

lemma continuousOn_dslope_pair {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fun p : ℂ × ℂ => dslope f p.2 p.1) (U ×ˢ U) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  apply ContinuousAt.continuousWithinAt
  have hfc : ∀ x ∈ U, ContinuousAt f x := fun x hx => (hf.differentiableAt (hU.mem_nhds hx)).continuousAt
  by_cases hzw : z = w
  · subst hzw
    have han : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
    have hstrict := han.hasStrictDerivAt
    have hdc : ContinuousAt (deriv f) z := han.deriv.continuousAt
    rw [Metric.continuousAt_iff']
    intro ε hε
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z),
        ‖f p.1 - f p.2 - (p.1 - p.2) • deriv f z‖ ≤ ε/2 * ‖p.1 - p.2‖ := by
      have h := (hstrict.hasStrictFDerivAt.isLittleO).def (show 0 < ε/2 by positivity)
      simpa using h
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), dist (deriv f p.2) (deriv f z) < ε :=
      (hdc.tendsto.comp (continuous_snd.tendsto (z, z))).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [h1, h2] with p hp1 hp2
    show dist (dslope f p.2 p.1) (dslope f z z) < ε
    rw [dslope_same]
    by_cases hp : p.1 = p.2
    · rw [hp, dslope_same]; exact hp2
    · rw [dslope_of_ne _ hp, slope_def_field, dist_eq_norm]
      have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
      have e : (f p.1 - f p.2) / (p.1 - p.2) - deriv f z
          = (f p.1 - f p.2 - (p.1 - p.2) • deriv f z) / (p.1 - p.2) := by
        rw [smul_eq_mul]; field_simp
      rw [e, norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
      have := norm_pos_iff.2 hne
      nlinarith
  · have hev : (fun p : ℂ × ℂ => (f p.1 - f p.2) / (p.1 - p.2))
        =ᶠ[𝓝 (z, w)] fun p => dslope f p.2 p.1 := by
      have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
      filter_upwards [hopen.mem_nhds hzw] with p hp
      rw [dslope_of_ne _ hp, slope_def_field]
    refine ContinuousAt.congr ?_ hev
    have h1 : ContinuousAt (fun p : ℂ × ℂ => f p.1) (z, w) :=
      ContinuousAt.comp (g := f) (f := Prod.fst) (x := (z, w)) (hfc z hz) continuousAt_fst
    have h2 : ContinuousAt (fun p : ℂ × ℂ => f p.2) (z, w) :=
      ContinuousAt.comp (g := f) (f := Prod.snd) (x := (z, w)) (hfc w hw) continuousAt_snd
    exact (h1.sub h2).div (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.2 hzw)

lemma differentiableOn_chainInt {V : Set ℂ} {g : ℂ → ℂ → ℂ} {c : List (ℂ × ℂ)}
    (h : ∀ e ∈ c, DifferentiableOn ℂ (fun z => segInt (g z) e) V) :
    DifferentiableOn ℂ (fun z => chainInt (g z) c) V := by
  induction c with
  | nil => simpa [chainInt] using differentiableOn_const (0:ℂ)
  | cons e c ih =>
    simp only [chainInt, List.map_cons, List.sum_cons]
    exact (h e List.mem_cons_self).add
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

lemma tendsto_chainInt_zero {l : Filter ℂ} {g : ℂ → ℂ → ℂ} {c : List (ℂ × ℂ)}
    (h : ∀ e ∈ c, Tendsto (fun z => segInt (g z) e) l (𝓝 0)) :
    Tendsto (fun z => chainInt (g z) c) l (𝓝 0) := by
  induction c with
  | nil => exact tendsto_const_nhds
  | cons e c ih =>
    simp only [chainInt, List.map_cons, List.sum_cons]
    have := (h e List.mem_cons_self).add (ih fun d hd => h d (List.mem_cons_of_mem _ hd))
    simpa [chainInt] using this

lemma chainInt_dslope_eq_zero {U : Set ℂ} (hU : IsOpen U) {c : List (ℂ × ℂ)}
    (hcU : chainTrace c ⊆ U) (hcyc : ∀ F, chainDiff F c = 0)
    (hlog : ∀ a ∉ U, HasLogOn (chainTrace c) a) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (z : ℂ) (hz : z ∈ U) : chainInt (fun w => dslope f w z) c = 0 := by
  set K := chainTrace c with hKdef
  have hK : IsCompact K := isCompact_chainTrace c
  set W : Set ℂ := {a | HasLogOn K a} with hWdef
  have hW : IsOpen W := isOpen_hasLogOn hK
  set G : ℂ → ℂ := fun x => chainInt (fun w => dslope f w x) c with hG
  set k : ℂ → ℂ := fun x => chainInt (fun w => f w * (w - x)⁻¹) c with hk
  have hfc : ContinuousOn f K := hf.continuousOn.mono hcU
  have hGk : ∀ x ∈ U, x ∈ W → G x = k x := by
    intro x _ hxW
    have hxK : x ∉ K := HasLogOn.notMem hxW
    have hne : ∀ w ∈ K, w - x ≠ 0 := fun w hw h0 => hxK (sub_eq_zero.1 h0 ▸ hw)
    have hinv : ContinuousOn (fun w => (w - x)⁻¹) K :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have h1 : G x = chainInt (fun w => f w * (w - x)⁻¹ - f x * (w - x)⁻¹) c := by
      apply chainInt_congr
      intro w hw
      have hxw : x ≠ w := fun h => hxK (h ▸ hw)
      have h1 := sub_ne_zero.2 hxw
      have h2 := hne w hw
      show dslope f w x = f w * (w - x)⁻¹ - f x * (w - x)⁻¹
      rw [dslope_of_ne _ hxw, slope_def_field]
      field_simp
      ring
    rw [h1, chainInt_sub_const_mul (f x) (g := fun w => f w * (w - x)⁻¹)
      (h := fun w => (w - x)⁻¹) (hfc.mul hinv) hinv,
      chainInt_inv_eq_zero hcyc hxW, mul_zero, sub_zero]
  have hGd : DifferentiableOn ℂ G U := by
    refine differentiableOn_chainInt (g := fun x w => dslope f w x) fun e he => ?_
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, segPoint e t ∈ U :=
      fun t ht => hcU (segPoint_mem_chainTrace he ht)
    refine differentiableOn_integral_unit hU
      (Φ := fun x t => dslope f (segPoint e t) x * (e.2 - e.1)) ?_ ?_
    · refine ContinuousOn.mul ?_ continuousOn_const
      exact (continuousOn_dslope_pair hU hf).comp
        (f := fun p : ℂ × ℝ => (p.1, segPoint e p.2))
        (continuous_fst.prodMk ((continuous_segPoint e).comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, hmem _ hp.2⟩)
    · intro t ht
      exact ((Complex.differentiableOn_dslope (hU.mem_nhds (hmem t ht))).2 hf).mul_const _
  have hkd : DifferentiableOn ℂ k W := by
    refine differentiableOn_chainInt (g := fun x w => f w * (w - x)⁻¹) fun e he => ?_
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, segPoint e t ∈ K :=
      fun t ht => segPoint_mem_chainTrace he ht
    have hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ W, segPoint e t - x ≠ 0 :=
      fun t ht x hx h0 => HasLogOn.notMem hx (sub_eq_zero.1 h0 ▸ hmem t ht)
    refine differentiableOn_integral_unit hW
      (Φ := fun x t => f (segPoint e t) * (segPoint e t - x)⁻¹ * (e.2 - e.1)) ?_ ?_
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const
      · exact hfc.comp (f := fun p : ℂ × ℝ => segPoint e p.2)
          ((continuous_segPoint e).comp continuous_snd).continuousOn (fun p hp => hmem _ hp.2)
      · exact (((continuous_segPoint e).comp continuous_snd).sub
          continuous_fst).continuousOn.inv₀ (fun p hp => hne _ hp.2 _ hp.1)
    · intro t ht
      exact (((differentiableOn_const _).sub differentiableOn_id).inv
        (fun x hx => hne t ht x hx)).const_mul _ |>.mul_const _
  classical
  set H : ℂ → ℂ := fun x => if x ∈ U then G x else k x with hH
  have hHk : ∀ x ∈ W, H x = k x := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp only [hH, if_pos hxU]; exact hGk x hxU hx
    · simp only [hH, if_neg hxU]
  have hHd : Differentiable ℂ H := by
    intro x
    by_cases hxU : x ∈ U
    · have hev : H =ᶠ[𝓝 x] G := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        simp only [hH, if_pos hy]
      exact (hGd.differentiableAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hev
    · have hxW : x ∈ W := hlog x hxU
      have hev : H =ᶠ[𝓝 x] k := by
        filter_upwards [hW.mem_nhds hxW] with y hy
        exact hHk y hy
      exact (hkd.differentiableAt (hW.mem_nhds hxW)).congr_of_eventuallyEq hev
  have hlim : Tendsto H (cocompact ℂ) (𝓝 0) := by
    obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfc
    have hbig : ∀ᶠ x : ℂ in cocompact ℂ, R < ‖x‖ :=
      tendsto_norm_cocompact_atTop.eventually_gt_atTop R
    have hk0 : Tendsto k (cocompact ℂ) (𝓝 0) := by
      refine tendsto_chainInt_zero (g := fun x w => f w * (w - x)⁻¹) fun e he => ?_
      have hbound : ∀ᶠ x : ℂ in cocompact ℂ,
          ‖segInt (fun w => f w * (w - x)⁻¹) e‖ ≤ |M| * (‖x‖ - R)⁻¹ * ‖e.2 - e.1‖ := by
        filter_upwards [hbig] with x hx
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
          (C := |M| * (‖x‖ - R)⁻¹ * ‖e.2 - e.1‖)
          (f := fun t => f (segPoint e t) * (segPoint e t - x)⁻¹ * (e.2 - e.1)) (fun t ht => by
            rw [uIoc_of_le zero_le_one] at ht
            have hm := segPoint_mem_chainTrace he (Ioc_subset_Icc_self ht)
            rw [norm_mul, norm_mul, norm_inv]
            have hpos : 0 < ‖x‖ - R := sub_pos.2 hx
            have hle : ‖x‖ - R ≤ ‖segPoint e t - x‖ := by
              rw [norm_sub_rev]
              exact (sub_le_sub_left (hR _ hm) _).trans (norm_sub_norm_le _ _)
            gcongr
            exact (hM _ hm).trans (le_abs_self M))
        simpa [segInt] using h
      refine squeeze_zero_norm' hbound ?_
      have h1 : Tendsto (fun x : ℂ => ‖x‖ - R) (cocompact ℂ) atTop :=
        tendsto_atTop_add_const_right _ (-R) tendsto_norm_cocompact_atTop
      have h2 := (h1.inv_tendsto_atTop.const_mul |M|).mul_const ‖e.2 - e.1‖
      simpa using h2
    refine hk0.congr' ?_
    filter_upwards [hbig] with x hx
    exact (hHk x (hasLogOn_of_large hR0.le hR hx)).symm
  have h0 := hHd.apply_eq_of_tendsto_cocompact z hlim
  simpa only [hH, if_pos hz, hG] using h0

/-- Cauchy's theorem for a family of segments that winds around nothing outside `U`. -/
lemma chainInt_eq_zero {U : Set ℂ} (hU : IsOpen U) (h : Unholed U) {c : List (ℂ × ℂ)}
    (hcU : chainTrace c ⊆ U) (hcyc : ∀ F, chainDiff F c = 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : chainInt f c = 0 := by
  rcases c.eq_nil_or_concat with rfl | ⟨d, e, hc⟩
  · simp [chainInt]
  have hK : IsCompact (chainTrace c) := isCompact_chainTrace c
  have hne : (chainTrace c).Nonempty :=
    ⟨e.1, segment_subset_chainTrace (e := e) (by simp [hc]) (left_mem_segment ℝ _ _)⟩
  have hz : ∃ z ∈ U, z ∉ chainTrace c := by
    by_contra hcon
    push Not at hcon
    have hEq : U = chainTrace c := Subset.antisymm hcon hcU
    have hclopen : IsClopen U := ⟨hEq ▸ hK.isClosed, hU⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · rw [h0] at hEq; exact hne.ne_empty hEq.symm
    · rw [h1] at hEq; exact noncompact_univ ℂ (hEq ▸ hK)
  obtain ⟨z, hzU, hzK⟩ := hz
  set g : ℂ → ℂ := fun w => (w - z) * f w with hg
  have hgd : DifferentiableOn ℂ g U := (differentiableOn_id.sub_const z).mul hf
  have h0 := chainInt_dslope_eq_zero hU hcU hcyc
    (fun a ha => hasLogOn_of_unholed h hK hcU ha) hgd z hzU
  rw [← h0]
  apply chainInt_congr
  intro w hw
  have hzw : z ≠ w := fun h => hzK (h ▸ hw)
  have h1 := sub_ne_zero.2 hzw
  show f w = dslope g w z
  rw [dslope_of_ne _ hzw, slope_def_field]
  simp only [hg, sub_self, zero_mul, zero_sub]
  field_simp
  ring

/-- Holomorphic functions on an unholed domain have primitives. -/
theorem exists_primitive_of_unholed {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h : Unholed U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ P : ℂ → ℂ, ∀ z ∈ U, HasDerivAt P (f z) z := by
  rcases U.eq_empty_or_nonempty with hE | ⟨z0, hz0⟩
  · exact ⟨0, fun z hz => by simp [hE] at hz⟩
  set J : ℂ → Prop := fun z => ∃ c : List (ℂ × ℂ), chainTrace c ⊆ U ∧
    ∀ F : ℂ → ℂ, chainDiff F c = F z - F z0 with hJ
  have happ : ∀ {c : List (ℂ × ℂ)} {z w : ℂ}, chainTrace c ⊆ U →
      (∀ F : ℂ → ℂ, chainDiff F c = F z - F z0) → segment ℝ z w ⊆ U →
      chainTrace (c ++ [(z, w)]) ⊆ U ∧
        ∀ F : ℂ → ℂ, chainDiff F (c ++ [(z, w)]) = F w - F z0 := by
    intro c z w hc hF hs
    refine ⟨?_, fun F => ?_⟩
    · rw [chainTrace_append]
      refine union_subset hc ?_
      simpa [chainTrace] using hs
    · rw [chainDiff_append, hF]
      simp [chainDiff]
  have hstep : ∀ z w, J z → segment ℝ z w ⊆ U → J w := by
    rintro z w ⟨c, hc, hF⟩ hs
    exact ⟨_, happ hc hF hs⟩
  have hball : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U := fun z hz => Metric.isOpen_iff.1 hUo z hz
  have hall : U ⊆ {z | z ∈ U ∧ J z} := by
    have hS : IsOpen {z | z ∈ U ∧ J z} := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hz, hJz⟩
      obtain ⟨r, hr, hsub⟩ := hball z hz
      exact ⟨r, hr, fun w hw => ⟨hsub hw, hstep z w hJz
        (((convex_ball z r).segment_subset (mem_ball_self hr) hw).trans hsub)⟩⟩
    have hT : IsOpen {z | z ∈ U ∧ ¬ J z} := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hz, hJz⟩
      obtain ⟨r, hr, hsub⟩ := hball z hz
      exact ⟨r, hr, fun w hw => ⟨hsub hw, fun hJw => hJz (hstep w z hJw
        (((convex_ball z r).segment_subset hw (mem_ball_self hr)).trans hsub))⟩⟩
    have hJ0 : J z0 := ⟨[], by simp [chainTrace], fun F => by simp [chainDiff]⟩
    refine hUc.subset_left_of_subset_union hS hT ?_ ?_ ⟨z0, hz0, hz0, hJ0⟩
    · exact disjoint_left.2 fun z hz hz' => hz'.2 hz.2
    · intro z hz
      by_cases hJz : J z
      · exact Or.inl ⟨hz, hJz⟩
      · exact Or.inr ⟨hz, hJz⟩
  have hex : ∀ z ∈ U, J z := fun z hz => (hall hz).2
  choose C hCU hCF using hex
  classical
  set P : ℂ → ℂ := fun z => if hz : z ∈ U then chainInt f (C z hz) else 0 with hP
  have hindep : ∀ (z : ℂ) (c : List (ℂ × ℂ)), chainTrace c ⊆ U →
      (∀ F : ℂ → ℂ, chainDiff F c = F z - F z0) → ∀ hz : z ∈ U,
      chainInt f c = chainInt f (C z hz) := by
    intro z c hc hF hz
    have h0 : chainInt f (c ++ (C z hz).map Prod.swap) = 0 := by
      refine chainInt_eq_zero hUo h ?_ (fun F => ?_) hf
      · rw [chainTrace_append, chainTrace_map_swap]
        exact union_subset hc (hCU z hz)
      · rw [chainDiff_append, chainDiff_map_swap, hF, hCF z hz]; ring
    rw [chainInt_append, chainInt_map_swap] at h0
    linear_combination h0
  refine ⟨P, fun z hz => ?_⟩
  obtain ⟨r, hr, hsub⟩ := hball z hz
  obtain ⟨g, hg⟩ := (hf.mono hsub).isExactOn_ball
  have hev : P =ᶠ[𝓝 z] fun w => P z + (g w - g z) := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hs : segment ℝ z w ⊆ ball z r := (convex_ball z r).segment_subset (mem_ball_self hr) hw
    have hwU := hsub hw
    obtain ⟨h1, h2⟩ := happ (hCU z hz) (hCF z hz) (hs.trans hsub)
    have h3 := hindep w _ h1 h2 hwU
    have h4 : segInt f (z, w) = g w - g z :=
      segInt_eq_sub (g := g) (e := (z, w)) (hf.continuousOn.mono (hs.trans hsub))
        (fun x hx => hg x (hs hx))
    simp only [hP, dif_pos hwU, dif_pos hz]
    rw [← h3, chainInt_append]
    simp [chainInt, h4]
  have h1 : HasDerivAt (fun w => P z + (g w - g z)) (f z) z :=
    ((hg z (mem_ball_self hr)).sub_const (g z)).const_add (P z)
  exact h1.congr_of_eventuallyEq hev

/-- Zero-free holomorphic functions on an unholed domain have holomorphic square roots. -/
theorem hasSqrtOn_of_unholed {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h : Unholed U) : HasSqrtOn U := by
  intro F hF hF0
  rcases U.eq_empty_or_nonempty with hE | ⟨z0, hz0⟩
  · exact ⟨fun _ => 0, differentiableOn_const _, fun z hz => by simp [hE] at hz⟩
  have hq : DifferentiableOn ℂ (fun z => deriv F z / F z) U := (hF.deriv hUo).div hF hF0
  obtain ⟨P, hP⟩ := exists_primitive_of_unholed hUo hUc h hq
  have hHd : ∀ z ∈ U, HasDerivAt (fun w => F w * Complex.exp (-P w)) 0 z := by
    intro z hz
    have h1 := (hF.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h2 := (hP z hz).neg.cexp
    refine (h1.mul h2).congr_deriv ?_
    have := hF0 z hz
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hconst : ∀ z ∈ U, F z * Complex.exp (-P z) = F z0 * Complex.exp (-P z0) :=
    fun z hz => hUo.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hHd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hHd w hw).deriv) hz hz0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (F z0 * Complex.exp (-P z0)) two_pos
  refine ⟨fun z => s * Complex.exp (P z / 2), fun z hz => ?_, fun z hz => ?_⟩
  · exact (((hP z hz).differentiableAt.div_const 2).cexp.const_mul s).differentiableWithinAt
  · have h2 : Complex.exp (P z / 2) ^ 2 = Complex.exp (P z) := by
      rw [sq, ← Complex.exp_add, add_halves]
    rw [mul_pow, hs, h2, ← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]

end Springer
