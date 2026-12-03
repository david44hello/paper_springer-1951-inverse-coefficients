module

public import Springer.ConformalBasic

set_option backward.proofsInPublic true
@[expose] public section

/-!
Montel's theorem for locally bounded holomorphic sequences, and Hurwitz's theorem on limits of
one-to-one maps, in the forms used for the Loewner evolution.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Springer

/-- Cauchy's estimate gives one Lipschitz constant for all functions with the same bound. -/
private lemma norm_sub_le_of_bound_closedBall {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F U) {x : ℂ} {r M : ℝ} (hr : 0 < r) (hsub : closedBall x (2*r) ⊆ U)
    (hM : ∀ z ∈ closedBall x (2*r), ‖F z‖ ≤ M) :
    ∀ a ∈ closedBall x r, ∀ b ∈ closedBall x r, ‖F a - F b‖ ≤ M/r * ‖a - b‖ := by
  have hsmall : ∀ z ∈ closedBall x r, closedBall z r ⊆ closedBall x (2*r) := by
    intro z hz
    apply closedBall_subset_closedBall'
    have := mem_closedBall.mp hz
    linarith
  have hinside : closedBall x r ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hdiff : ∀ z ∈ closedBall x r, DifferentiableAt ℂ F z := fun z hz =>
    hd.differentiableAt (hU.mem_nhds (hinside hz))
  have hbound : ∀ z ∈ closedBall x r, ‖deriv F z‖ ≤ M/r := by
    intro z hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ ?_
    · exact hd.diffContOnCl_ball ((hsmall z hz).trans hsub)
    · intro y hy
      exact hM y (hsmall z hz (sphere_subset_closedBall hy))
  intro a ha b hb
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le hdiff hbound hb ha

/-- **Montel**: a locally bounded sequence of holomorphic functions has a locally uniformly
convergent subsequence, with a holomorphic limit. -/
theorem montel_subsequence {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M) :
    ∃ (ν : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ν ∧
      TendstoLocallyUniformlyOn (fun n => F (ν n)) f atTop U ∧ DifferentiableOn ℂ f U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, 0, strictMono_id, ?_, differentiableOn_empty⟩
    intro u _ x hx
    exact absurd hx (notMem_empty x)
  have : Nonempty U := hne.to_subtype
  set q : ℕ → U := TopologicalSpace.denseSeq U with hq
  have hpoint : ∀ k, ∃ M : ℝ, ∀ n, ‖F n (q k)‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := hb {(q k : ℂ)} (singleton_subset_iff.mpr (q k).2) isCompact_singleton
    exact ⟨M, fun n => hM n _ rfl⟩
  choose M hM using hpoint
  have hcompact : IsCompact (Set.pi univ fun k => closedBall (0:ℂ) (M k)) :=
    isCompact_univ_pi fun k => isCompact_closedBall _ _
  have hmem : ∀ n, (fun k => F n (q k)) ∈ Set.pi univ fun k => closedBall (0:ℂ) (M k) := by
    intro n k _
    simpa using hM k n
  obtain ⟨a, _, ν, hν, hlim⟩ := hcompact.tendsto_subseq hmem
  have hconv : ∀ k, Tendsto (fun n => F (ν n) (q k)) atTop (𝓝 (a k)) := fun k =>
    tendsto_pi_nhds.mp hlim k
  have hlocal : ∀ x ∈ U, ∃ s > 0, closedBall x s ⊆ U ∧
      UniformCauchySeqOn (fun n => F (ν n)) atTop (closedBall x s) := by
    intro x hx
    obtain ⟨e, he, heU⟩ := Metric.isOpen_iff.mp hU x hx
    set r : ℝ := e/3 with hr_def
    have hr : 0 < r := by positivity
    have hbig : closedBall x (2*r) ⊆ U :=
      (closedBall_subset_ball (by rw [hr_def]; linarith)).trans heU
    have hhalf : closedBall x (r/2) ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans hbig
    refine ⟨r/2, by positivity, hhalf, ?_⟩
    obtain ⟨B, hB⟩ := hb _ hbig (isCompact_closedBall _ _)
    set L : ℝ := |B|/r + 1 with hL_def
    have hL : 0 < L := by positivity
    have hlip : ∀ n, ∀ a ∈ closedBall x r, ∀ b ∈ closedBall x r,
        ‖F n a - F n b‖ ≤ L * ‖a - b‖ := by
      intro n y hy z hz
      refine (norm_sub_le_of_bound_closedBall hU (hd n) hr hbig
        (fun w hw => (hB n w hw).trans (le_abs_self B)) y hy z hz).trans ?_
      exact mul_le_mul_of_nonneg_right (by rw [hL_def]; linarith) (norm_nonneg _)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set δ : ℝ := min (r/2) (ε/(4*L)) with hδ_def
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hcover : closedBall x (r/2) ⊆ ⋃ k, ball (q k : ℂ) δ := by
      intro z hz
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq U).exists_dist_lt
        (⟨z, hhalf hz⟩ : U) hδ
      exact mem_iUnion.mpr ⟨k, mem_ball.mpr hk⟩
    obtain ⟨T, hT⟩ := (isCompact_closedBall x (r/2)).elim_finite_subcover _
      (fun k => isOpen_ball) hcover
    have hfinite : ∀ᶠ N in atTop, ∀ k ∈ T, ∀ n ≥ N, dist (F (ν n) (q k)) (a k) < ε/8 := by
      rw [eventually_all_finset]
      intro k _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv k) (ε/8) (by positivity)
      filter_upwards [eventually_ge_atTop N] with N' hN' n hn
      exact hN n (hN'.trans hn)
    obtain ⟨N, hN⟩ := hfinite.exists
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    obtain ⟨k, hkT, hzk⟩ := mem_iUnion₂.mp (hT hz)
    have hzr : z ∈ closedBall x r := closedBall_subset_closedBall (by linarith) hz
    have hqr : (q k : ℂ) ∈ closedBall x r := by
      rw [mem_closedBall]
      have h1 : dist (q k : ℂ) z < δ := by rw [dist_comm]; exact mem_ball.mp hzk
      have h2 : dist z x ≤ r/2 := mem_closedBall.mp hz
      have h3 : δ ≤ r/2 := min_le_left _ _
      linarith [dist_triangle (q k : ℂ) z x]
    have hstep : ∀ j, dist (F (ν j) z) (F (ν j) (q k)) ≤ ε/4 := by
      intro j
      rw [dist_eq_norm]
      refine (hlip (ν j) z hzr _ hqr).trans ?_
      have h1 : ‖z - (q k : ℂ)‖ ≤ ε/(4*L) := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hzk).le.trans (min_le_right _ _)
      calc L * ‖z - (q k : ℂ)‖ ≤ L * (ε/(4*L)) := mul_le_mul_of_nonneg_left h1 hL.le
        _ = ε/4 := by field_simp
    have hmid : dist (F (ν m) (q k)) (F (ν n) (q k)) < ε/4 := by
      have h1 := hN k hkT m hm
      have h2 := hN k hkT n hn
      linarith [dist_triangle_right (F (ν m) (q k)) (F (ν n) (q k)) (a k)]
    have h3 := dist_triangle4 (F (ν m) z) (F (ν m) (q k)) (F (ν n) (q k)) (F (ν n) z)
    rw [dist_comm (F (ν n) (q k)) (F (ν n) z)] at h3
    linarith [hstep m, hstep n]
  set f : ℂ → ℂ := fun z => limUnder atTop (fun n => F (ν n) z) with hf_def
  have hpointwise : ∀ x ∈ U, Tendsto (fun n => F (ν n) x) atTop (𝓝 (f x)) := by
    intro x hx
    obtain ⟨s, hs, _, hC⟩ := hlocal x hx
    have hcs : CauchySeq (fun n => F (ν n) x) := hC.cauchy_map (mem_closedBall_self hs.le)
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcs)
  have hloc : TendstoLocallyUniformlyOn (fun n => F (ν n)) f atTop U := by
    intro u hu x hx
    obtain ⟨s, hs, hsU, hC⟩ := hlocal x hx
    refine ⟨closedBall x s, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hs), ?_⟩
    exact (hC.tendstoUniformlyOn_of_tendsto fun y hy => hpointwise y (hsU hy)) u hu
  exact ⟨ν, f, hν, hloc, hloc.differentiableOn (Eventually.of_forall fun n => hd (ν n)) hU⟩

/-- If `g` is smaller at the centre than everywhere on the circle, it has a zero in the disk. -/
lemma exists_zero_of_norm_center_lt {g : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (ball c r)) (hs : ∀ z ∈ sphere c r, m ≤ ‖g z‖) (hc : ‖g c‖ < m) :
    ∃ z ∈ closedBall c r, g z = 0 := by
  by_contra h
  have hnz : ∀ z ∈ closedBall c r, g z ≠ 0 := fun z hz h0 => h ⟨z, hz, h0⟩
  have hm : 0 < m := lt_of_le_of_lt (norm_nonneg _) hc
  have hinv : DiffContOnCl ℂ g⁻¹ (ball c r) :=
    hg.inv fun z hz => hnz z (closure_ball c hr.ne' ▸ hz)
  have hmax : ‖g⁻¹ c‖ ≤ m⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv ?_
      (subset_closure (mem_ball_self hr))
    intro z hz
    rw [frontier_ball c hr.ne'] at hz
    rw [Pi.inv_apply, norm_inv]
    exact inv_anti₀ hm (hs z hz)
  rw [Pi.inv_apply, norm_inv] at hmax
  have hpos : 0 < ‖g c‖ := norm_pos_iff.mpr (hnz c (mem_closedBall_self hr.le))
  exact absurd ((inv_le_inv₀ hpos hm).mp hmax) (not_le.mpr hc)

/-- A non-constant holomorphic function on a connected open set stays away from its value at `x`
on a small circle about `x`. -/
lemma exists_circle_lower_bound {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hne : ¬ ∃ c, EqOn f (fun _ => c) U) {x : ℂ} (hx : x ∈ U)
    {R : ℝ} (hR : 0 < R) :
    ∃ r m : ℝ, 0 < r ∧ r < R ∧ 0 < m ∧ closedBall x r ⊆ U ∧
      ∀ z ∈ sphere x r, m ≤ ‖f z - f x‖ := by
  have hg : AnalyticOnNhd ℂ (fun z => f z - f x) U :=
    (hf.sub_const (f x)).analyticOnNhd hU
  have hiso : ∀ᶠ z in 𝓝[≠] x, f z - f x ≠ 0 := by
    refine (hg x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 => ?_
    have hzero := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h0
    exact hne ⟨f x, fun z hz => sub_eq_zero.mp (hzero hz)⟩
  obtain ⟨e, he, heq⟩ := Metric.mem_nhdsWithin_iff.mp hiso
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp hU x hx
  set r : ℝ := min (min e d) R / 2 with hr_def
  have hmin : 0 < min (min e d) R := lt_min (lt_min he hd) hR
  have hr : 0 < r := by positivity
  have hre : r < e := by
    have := (min_le_left (min e d) R).trans (min_le_left e d)
    rw [hr_def]; linarith
  have hrd : r < d := by
    have := (min_le_left (min e d) R).trans (min_le_right e d)
    rw [hr_def]; linarith
  have hrR : r < R := by
    have := min_le_right (min e d) R
    rw [hr_def]; linarith
  have hsub : closedBall x r ⊆ U := (closedBall_subset_ball hrd).trans hdU
  have hcont : ContinuousOn (fun z => ‖f z - f x‖) (sphere x r) :=
    ((hf.continuousOn.mono (sphere_subset_closedBall.trans hsub)).sub continuousOn_const).norm
  obtain ⟨z0, hz0, hz0min⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hcont
  have hz0ne : f z0 - f x ≠ 0 := by
    refine heq ⟨?_, ?_⟩
    · rw [mem_ball, mem_sphere.mp hz0]; exact hre
    · intro h
      have h' : z0 = x := h
      rw [h', mem_sphere, dist_self] at hz0
      exact hr.ne hz0
  exact ⟨r, ‖f z0 - f x‖, hr, hrR, norm_pos_iff.mpr hz0ne, hsub, fun z hz => hz0min hz⟩

/-- **Hurwitz**: a locally uniform limit of one-to-one holomorphic functions is one-to-one
unless it is constant. -/
theorem hurwitz_injOn {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U) (hi : ∀ n, InjOn (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) (hne : ¬ ∃ c, EqOn f (fun _ => c) U) :
    InjOn f U := by
  intro a ha b hb hab
  by_contra hab'
  have hf : DifferentiableOn ℂ f U := ht.differentiableOn (Eventually.of_forall hd) hU
  obtain ⟨r, m, hr, hrR, hm, hsub, hmin⟩ := exists_circle_lower_bound hU hc hf hne hb
    (norm_pos_iff.mpr (sub_ne_zero.mpr hab'))
  have hunif : TendstoUniformlyOn F f atTop (closedBall b r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht _ hsub (isCompact_closedBall _ _)
  have h1 := Metric.tendstoUniformlyOn_iff.mp hunif (m/4) (by positivity)
  have h2 := Metric.tendsto_nhds.mp (ht.tendsto_at ha) (m/4) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hG : DiffContOnCl ℂ (fun z => F n z - F n a) (ball b r) :=
    ((hd n).diffContOnCl_ball hsub).sub_const _
  have hcen : ‖F n b - F n a‖ < m/2 := by
    have hb1 := hn1 b (mem_closedBall_self hr.le)
    rw [← dist_eq_norm]
    rw [← hab, dist_comm] at hb1
    rw [dist_comm] at hn2
    linarith [dist_triangle (F n b) (f a) (F n a)]
  have hsph : ∀ z ∈ sphere b r, m/2 ≤ ‖F n z - F n a‖ := by
    intro z hz
    have hz1 := hn1 z (sphere_subset_closedBall hz)
    have hz2 := hmin z hz
    rw [← hab, ← dist_eq_norm] at hz2
    rw [← dist_eq_norm]
    have h4 := dist_triangle4 (f z) (F n z) (F n a) (f a)
    linarith
  obtain ⟨z, hz, hz0⟩ := exists_zero_of_norm_center_lt hr hG
    (m := m/2) hsph hcen
  have hza : z = a := hi n (hsub hz) ha (sub_eq_zero.mp hz0)
  rw [hza, mem_closedBall, dist_eq_norm] at hz
  exact absurd hz (not_le.mpr hrR)

end Springer
