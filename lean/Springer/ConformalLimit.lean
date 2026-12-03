module

public import Springer.ConformalFlow

set_option backward.proofsInPublic true
@[expose] public section

/-!
Evolution families ending at the dilations of a disk map have a limit ending at the map itself.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Springer

/-- A locally uniform limit of one-to-one holomorphic maps on `U` is one-to-one if not constant. -/
def HurwitzOn (U : Set ℂ) : Prop :=
  ∀ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), (∀ n, DifferentiableOn ℂ (F n) U) → (∀ n, InjOn (F n) U) →
    TendstoLocallyUniformlyOn F f atTop U → (¬ ∃ c, EqOn f (fun _ => c) U) → InjOn f U

private theorem bounded_of_mapsTo {F : ℕ → ℂ → ℂ} (h : ∀ n, MapsTo (F n) disc disc) :
    ∀ K ⊆ disc, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M :=
  fun _ hK _ => ⟨1, fun n _ hz => (mem_disc_iff.1 (h n (hK hz))).le⟩

/-- A pointwise limit of disk maps with a common derivative at `0` is such a disk map. -/
theorem DiskMap.of_tendsto (hM : MontelOn disc) (hH : HurwitzOn disc) {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} {a : ℝ} (ha : a ≠ 0) (h : ∀ n, DiskMap (F n) a)
    (hf : ∀ z ∈ disc, Tendsto (fun n => F n z) atTop (𝓝 (f z))) : DiskMap f a := by
  obtain ⟨ν, g, hν, hlu, hg⟩ := hM F (fun n => (h n).differentiableOn)
    (bounded_of_mapsTo fun n => (h n).maps)
  have heq : EqOn f g disc := fun z hz =>
    tendsto_nhds_unique ((hf z hz).comp hν.tendsto_atTop) (hlu.tendsto_at hz)
  have hnhds : disc ∈ 𝓝 (0:ℂ) := disc_isOpen.mem_nhds zero_mem_disk
  have hderiv : deriv g 0 = (a:ℂ) := by
    have h1 := (hlu.deriv (Eventually.of_forall fun n => (h (ν n)).differentiableOn)
      disc_isOpen).tendsto_at zero_mem_disk
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr fun n => ((h (ν n)).at_origin.deriv).symm)
  have hgd : HasDerivAt g (a:ℂ) 0 := by
    rw [← hderiv]; exact (hg.differentiableAt hnhds).hasDerivAt
  have h0 : f 0 = 0 := tendsto_nhds_unique (hf 0 zero_mem_disk)
    (tendsto_const_nhds.congr fun n => ((h n).fixed_zero).symm)
  have hnorm : ∀ z ∈ disc, ‖f z‖ ≤ ‖z‖ := fun z hz =>
    le_of_tendsto' (hf z hz).norm fun n => (h n).norm_le hz
  have hinj : InjOn g disc := by
    refine hH (fun n => F (ν n)) g (fun n => (h (ν n)).differentiableOn)
      (fun n => (h (ν n)).univalent) hlu ?_
    rintro ⟨c, hc⟩
    have hev : g =ᶠ[𝓝 0] fun _ => c := hc.eventuallyEq_of_mem hnhds
    have h2 : (a:ℂ) = 0 := hgd.unique ((hasDerivAt_const (0:ℂ) c).congr_of_eventuallyEq hev)
    exact ha (Complex.ofReal_eq_zero.1 h2)
  exact
    { analytic := (hg.analyticOnNhd disc_isOpen).congr disc_isOpen heq.symm
      maps := fun z hz => mem_disc_iff.2 ((hnorm z hz).trans_lt (mem_disc_iff.1 hz))
      univalent := hinj.congr heq.symm
      fixed_zero := h0
      at_origin := hgd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem hnhds) }

/-- Evolution families ending at the dilations `ψ(r ·)` have a limit ending at `ψ`. -/
theorem diskEvolution_limit_of (hM : MontelOn disc) (hH : HurwitzOn disc) {ρ : ℝ} {ψ : ℂ → ℂ}
    (hρ : 0<ρ) (hρ1 : ρ<1) (hψ : DiskMap ψ ρ)
    (h : ∀ r : ℝ, 0<r → r<1 → ∃ φ χ, DiskEvolution (Real.log (1/(r*ρ))) φ χ ∧
      EqOn (φ (Real.log (1/(r*ρ)))) (fun z => ψ ((r:ℂ)*z)) disc) :
    ∃ φ χ, DiskEvolution (Real.log (1/ρ)) φ χ ∧ EqOn (φ (Real.log (1/ρ))) ψ disc := by
  have hT0 : 0 < Real.log (1/ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)
  set T := Real.log (1/ρ) with hT
  let r : ℕ → ℝ := fun n => 1 - 1/((n:ℝ)+2)
  have hsmall : ∀ n : ℕ, 0 < 1/((n:ℝ)+2) ∧ 1/((n:ℝ)+2) < 1 := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hden : (0:ℝ) < (n:ℝ)+2 := by linarith
    refine ⟨div_pos one_pos hden, ?_⟩
    rw [div_lt_one hden]; linarith
  have hr0 : ∀ n, 0 < r n := fun n => sub_pos.2 (hsmall n).2
  have hr1 : ∀ n, r n < 1 := fun n => sub_lt_self _ (hsmall n).1
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    exact h2
  have hTn : ∀ n, Real.log (1/(r n * ρ)) = T - Real.log (r n) := by
    intro n
    rw [hT, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul (hr0 n).ne' hρ.ne']
    ring
  have hle : ∀ n, T ≤ Real.log (1/(r n * ρ)) := by
    intro n
    have := Real.log_nonpos (hr0 n).le (hr1 n).le
    rw [hTn]; linarith
  choose φs χs hev hend using fun n => h (r n) (hr0 n) (hr1 n)
  have hmem : ∀ n, ∀ l ∈ Icc 0 T, l ∈ Icc 0 (Real.log (1/(r n * ρ))) :=
    fun n l hl => ⟨hl.1, hl.2.trans (hle n)⟩
  have hmap : ∀ n, ∀ l ∈ Icc 0 T, DiskMap (φs n l) (Real.exp (-l)) :=
    fun n l hl => (hev n).map l (hmem n l hl)
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0, left_mem_Icc.2 hT0.le⟩⟩
  let d : ℕ → Icc (0:ℝ) T := TopologicalSpace.denseSeq _
  have hcompact : IsCompact (univ.pi fun _ : ℕ × ℕ => closedBall (0:ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hx : ∀ n, (fun q : ℕ × ℕ => φs n (d q.1) (diskProbe q.2)) ∈
      univ.pi fun _ : ℕ × ℕ => closedBall (0:ℂ) 1 := fun n q _ =>
    ball_subset_closedBall ((hmap n _ (d q.1).2).maps (diskProbe_mem q.2))
  obtain ⟨y, _, ν, hν, hy⟩ := hcompact.tendsto_subseq hx
  rw [tendsto_pi_nhds] at hy
  have hprobe : Tendsto diskProbe atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨diskProbe_tendsto, Eventually.of_forall diskProbe_ne⟩
  have hdense : ∀ i, ∀ z ∈ disc, ∃ w, Tendsto (fun n => φs (ν n) (d i) z) atTop (𝓝 w) := by
    intro i z hz
    have hS : range diskProbe ⊆ disc := by
      rintro _ ⟨k, rfl⟩; exact diskProbe_mem k
    have hv : ∀ s ∈ range diskProbe, ∃ a : ℕ → ℂ, (∀ n, a n ∈ disc) ∧ Tendsto a atTop (𝓝 s) ∧
        Tendsto (fun n => φs (ν n) (d i) (a n)) atTop
          (𝓝 (limUnder atTop (fun n => φs (ν n) (d i) s))) := by
      intro s hs
      refine ⟨fun _ => s, fun _ => hS hs, tendsto_const_nhds, tendsto_nhds_limUnder ?_⟩
      obtain ⟨k, rfl⟩ := hs
      exact ⟨y (i, k), hy (i, k)⟩
    obtain ⟨f, _, _, hlim⟩ := disk_vitali hM
      (fun n => (hmap (ν n) _ (d i).2).differentiableOn)
      (bounded_of_mapsTo fun n => (hmap (ν n) _ (d i).2).maps) hS
      (hprobe.frequently (Eventually.of_forall fun k => mem_range_self k).frequently) hv
    exact ⟨f z, hlim z hz⟩
  have hall : ∀ l ∈ Icc 0 T, ∀ z ∈ disc, ∃ w, Tendsto (fun n => φs (ν n) l z) atTop (𝓝 w) := by
    intro l hl z hz
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    have hz1 : ‖z‖ < 1 := mem_disc_iff.1 hz
    obtain ⟨C, hCdef⟩ : ∃ C : ℝ, ‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)) = C := ⟨_, rfl⟩
    have hC : 0 ≤ C := hCdef ▸ mul_nonneg (norm_nonneg _)
      (div_nonneg (by positivity) (by linarith))
    have hC1 : (0:ℝ) < 3 * (C+1) := by linarith
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Icc (0:ℝ) T)).exists_dist_lt
      ⟨l, hl⟩ (div_pos hε hC1)
    obtain ⟨w, hw⟩ := hdense i z hz
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hw.cauchySeq (ε/3) (by linarith)
    have hclose : ∀ n, dist (φs n l z) (φs n (d i) z) ≤ ε/3 := by
      intro n
      have h1 := ((hev n).lipschitzOnWith hz).dist_le_mul l (hmem n l hl) (d i)
        (hmem n _ (d i).2)
      rw [hCdef, Real.coe_toNNReal _ hC] at h1
      have h2 : dist l (d i : ℝ) ≤ ε / (3 * (C+1)) := hi.le
      have h3 : (C+1) * (ε / (3 * (C+1))) = ε/3 := by
        have : C + 1 ≠ 0 := ne_of_gt (by linarith)
        field_simp
      calc dist (φs n l z) (φs n (d i) z) ≤ C * dist l (d i : ℝ) := h1
        _ ≤ (C+1) * (ε / (3 * (C+1))) := mul_le_mul (by linarith) h2 dist_nonneg (by linarith)
        _ = ε/3 := h3
    refine ⟨N, fun m hm n hn => ?_⟩
    have h2 := hN m hm n hn
    have h3 := hclose (ν m)
    have h4 := hclose (ν n)
    rw [dist_comm] at h4
    have h5 := dist_triangle4 (φs (ν m) l z) (φs (ν m) (d i) z) (φs (ν n) (d i) z) (φs (ν n) l z)
    linarith
  let Φ : ℝ → ℂ → ℂ := fun l z => limUnder atTop (fun n => φs (ν n) l z)
  let X : ℝ → ℝ → ℂ → ℂ := fun l m z => limUnder atTop (fun n => χs (ν n) l m z)
  have hΦ : ∀ l ∈ Icc 0 T, ∀ z ∈ disc, Tendsto (fun n => φs (ν n) l z) atTop (𝓝 (Φ l z)) :=
    fun l hl z hz => tendsto_nhds_limUnder (hall l hl z hz)
  have hΦmap : ∀ l ∈ Icc 0 T, DiskMap (Φ l) (Real.exp (-l)) := fun l hl =>
    DiskMap.of_tendsto hM hH (Real.exp_ne_zero _) (fun n => hmap (ν n) l hl) (hΦ l hl)
  have htrans : ∀ l m, 0 ≤ l → l ≤ m → m ≤ T →
      DiskMap (X l m) (Real.exp (l-m)) ∧ EqOn (Φ m) (X l m ∘ Φ l) disc := by
    intro l m hl hlm hm
    have hlI : l ∈ Icc 0 T := ⟨hl, hlm.trans hm⟩
    have hmI : m ∈ Icc 0 T := ⟨hl.trans hlm, hm⟩
    have htr : ∀ n, DiskMap (χs (ν n) l m) (Real.exp (l-m)) := fun n =>
      (hev (ν n)).transition l m hl hlm (hm.trans (hle _))
    have hbase := hΦmap l hlI
    have hS : Φ l '' disc ⊆ disc := hbase.maps.image_subset
    have hv : ∀ s ∈ Φ l '' disc, ∃ a : ℕ → ℂ, (∀ n, a n ∈ disc) ∧ Tendsto a atTop (𝓝 s) ∧
        Tendsto (fun n => χs (ν n) l m (a n)) atTop (𝓝 (Φ m (Function.invFunOn (Φ l) disc s))) := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun n => φs (ν n) l u, fun n => (hmap (ν n) l hlI).maps hu, hΦ l hlI u hu, ?_⟩
      rw [hbase.univalent.leftInvOn_invFunOn hu]
      refine (hΦ m hmI u hu).congr fun n => ?_
      exact (hev (ν n)).comp l m hl hlm (hm.trans (hle _)) hu
    obtain ⟨f, _, hfv, hlim⟩ := disk_vitali hM (fun n => (htr n).differentiableOn)
      (bounded_of_mapsTo fun n => (htr n).maps) hS
      (hbase.frequently_mem fun k => mem_image_of_mem _ (diskProbe_mem k)) hv
    have hX : ∀ z ∈ disc, Tendsto (fun n => χs (ν n) l m z) atTop (𝓝 (X l m z)) :=
      fun z hz => tendsto_nhds_limUnder ⟨f z, hlim z hz⟩
    refine ⟨DiskMap.of_tendsto hM hH (Real.exp_ne_zero _) htr hX, fun u hu => ?_⟩
    have hw : Φ l u ∈ disc := hbase.maps hu
    have h1 : X l m (Φ l u) = f (Φ l u) := (hlim _ hw).limUnder_eq
    have h2 := hfv _ (mem_image_of_mem (Φ l) hu)
    simp only [hbase.univalent.leftInvOn_invFunOn hu] at h2
    exact (h1.trans h2).symm
  refine ⟨Φ, X, ⟨hΦmap, ?_, fun l m hl hlm hm => (htrans l m hl hlm hm).1,
    fun l m hl hlm hm => (htrans l m hl hlm hm).2⟩, ?_⟩
  · intro z hz
    have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT0.le
    exact tendsto_nhds_unique (hΦ 0 h0 z hz)
      (tendsto_const_nhds.congr fun n => ((hev (ν n)).initial hz).symm)
  · intro z hz
    have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT0.le
    refine tendsto_nhds_unique (hΦ T hTI z hz) ?_
    have hend' : Tendsto (fun n => φs (ν n) (Real.log (1/(r (ν n) * ρ))) z) atTop (𝓝 (ψ z)) := by
      have h1 : Tendsto (fun n => (r (ν n) : ℂ) * z) atTop (𝓝 z) := by
        have h2 := (Complex.continuous_ofReal.tendsto 1).comp (hrlim.comp hν.tendsto_atTop)
        simpa [Function.comp_def] using h2.mul_const z
      refine ((hψ.analytic z hz).continuousAt.tendsto.comp h1).congr fun n => ?_
      exact (hend (ν n) hz).symm
    have hgap : Tendsto (fun n => φs (ν n) (Real.log (1/(r (ν n) * ρ))) z - φs (ν n) T z)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (hev (ν n)).norm_sub_le hz hT0.le (hle _) le_rfl) ?_
      have h1 : Tendsto (fun n => Real.log (1/(r (ν n) * ρ)) - T) atTop (𝓝 0) := by
        have h2 := (hrlim.comp hν.tendsto_atTop).log one_ne_zero
        rw [Real.log_one] at h2
        have h3 := h2.neg
        rw [neg_zero] at h3
        refine h3.congr fun n => ?_
        rw [hTn, Function.comp_apply]; ring
      simpa using h1.const_mul (‖z‖ * ((1 + ‖z‖) / (1 - ‖z‖)))
    have := hend'.sub hgap
    rw [sub_zero] at this
    exact this.congr fun n => sub_sub_cancel _ _

theorem hurwitzOn_disc : HurwitzOn disc := fun _ _ hd hi ht hne =>
  hurwitz_injOn disc_isOpen disc_isPreconnected hd hi ht hne

/-- If every dilation `ψ(r ·)` is reached by a normalized evolution family, so is `ψ`. -/
theorem diskEvolution_limit {ρ : ℝ} {ψ : ℂ → ℂ} (hρ : 0<ρ) (hρ1 : ρ<1) (hψ : DiskMap ψ ρ)
    (h : ∀ r : ℝ, 0<r → r<1 → ∃ φ χ, DiskEvolution (Real.log (1/(r*ρ))) φ χ ∧
      EqOn (φ (Real.log (1/(r*ρ)))) (fun z => ψ ((r:ℂ)*z)) disc) :
    ∃ φ χ, DiskEvolution (Real.log (1/ρ)) φ χ ∧ EqOn (φ (Real.log (1/ρ))) ψ disc :=
  diskEvolution_limit_of montelOn_disc hurwitzOn_disc hρ hρ1 hψ h

end Springer
