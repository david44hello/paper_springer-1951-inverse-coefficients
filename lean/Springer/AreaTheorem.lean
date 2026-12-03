module

public import Springer.AreaRigidity
public import Springer.AreaEllipse
public import Springer.AreaLaurent
public import Springer.AreaLower

set_option backward.proofsInPublic true
@[expose] public section

/-!
The area theorem for the exterior class, from the lower bound for the image of an annulus
and the upper bound by an ellipse, after letting the outer radius grow and the inner radius tend to one.
-/

noncomputable section
open Set Filter Complex MeasureTheory Finset
open scoped Topology ENNReal
namespace Springer

/-- The area theorem, given the decay of the Laurent remainder and the lower area bound. -/
theorem areaBound_of_remainder_and_lower {g : ℂ → ℂ} (hg : Sigma g)
    (h2 : ∀ r : ℝ, 1 < r → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, r ≤ ‖z‖ →
      ‖g z - z - forwardCoeff g 1 / z‖ ≤ M / ‖z‖ ^ 2)
    (h3 : ∀ r R : ℝ, 1 < r → r < R → ∀ N : ℕ,
      ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ∑ k ∈ range (N + 1),
          (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * ((r⁻¹) ^ (2 * k) - (R⁻¹) ^ (2 * k)))
        ≤ volume (g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})) :
    AreaBound g := by
  have key : ∀ N : ℕ, ∑ k ∈ range (N + 1), (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 ≤ 1 := by
    intro N
    have hr_bound : ∀ r : ℝ, 1 < r →
        ∑ k ∈ range (N + 1), (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * (r⁻¹) ^ (2 * k) ≤ r ^ 2 := by
      intro r hr
      obtain ⟨C, hC0, hC⟩ := volume_image_annulus_le hg h2 hr
      have hev : ∀ᶠ R : ℝ in atTop,
          ∑ k ∈ range (N + 1), (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * ((r⁻¹) ^ (2 * k) - (R⁻¹) ^ (2 * k))
            ≤ r ^ 2 + C / Real.pi * R⁻¹ := by
        filter_upwards [hC, eventually_gt_atTop r] with R hup hR
        have hR0 : 0 < R := lt_trans (lt_trans one_pos hr) hR
        have h := (h3 r R hr hR N).trans hup
        rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
        refine le_of_mul_le_mul_left ?_ Real.pi_pos
        have e : Real.pi * (r ^ 2 + C / Real.pi * R⁻¹) = Real.pi * r ^ 2 + C / R := by
          field_simp
        rw [e]
        linarith
      have hl : Tendsto (fun R : ℝ => ∑ k ∈ range (N + 1),
            (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * ((r⁻¹) ^ (2 * k) - (R⁻¹) ^ (2 * k))) atTop
          (𝓝 (∑ k ∈ range (N + 1), (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * (r⁻¹) ^ (2 * k))) := by
        refine tendsto_finsetSum _ (fun k _ => ?_)
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp
        have h0 : Tendsto (fun R : ℝ => (R⁻¹) ^ (2 * k)) atTop (𝓝 0) := by
          have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (2 * k)
          rwa [zero_pow (by omega)] at h
        have h := (tendsto_const_nhds (x := (r⁻¹) ^ (2 * k))).sub h0
        rw [sub_zero] at h
        exact h.const_mul _
      have hu : Tendsto (fun R : ℝ => r ^ 2 + C / Real.pi * R⁻¹) atTop (𝓝 (r ^ 2)) := by
        have h := (tendsto_const_nhds (x := r ^ 2)).add
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (C / Real.pi))
        simpa using h
      exact le_of_tendsto_of_tendsto hl hu hev
    have hF : ContinuousAt (fun r : ℝ => ∑ k ∈ range (N + 1),
        (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 * (r⁻¹) ^ (2 * k)) 1 := by
      have hinv : ContinuousAt (fun r : ℝ => r⁻¹) 1 := continuousAt_inv₀ one_ne_zero
      exact tendsto_finsetSum _ (fun k _ => (hinv.pow (2 * k)).const_mul _)
    have hlim := le_of_tendsto_of_tendsto (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      (((continuous_pow 2).tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      (eventually_nhdsWithin_of_forall (fun r hr => hr_bound r hr))
    simpa using hlim
  have hbound : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) * ‖forwardCoeff g k‖ ^ 2 ≤ 1 := by
    intro n
    refine le_trans ?_ (key n)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n)) (fun _ _ _ => by positivity)
  have hs : Summable (fun k : ℕ => (k : ℝ) * ‖forwardCoeff g k‖ ^ 2) :=
    summable_of_sum_range_le (fun _ => by positivity) hbound
  exact ⟨_, Real.tsum_le_of_sum_range_le (fun _ => by positivity) hbound, hs.hasSum⟩

/-- **The area theorem** for every map of the exterior class. -/
theorem areaBound_of_sigma {g : ℂ → ℂ} (hg : Sigma g) : AreaBound g :=
  areaBound_of_remainder_and_lower hg (fun _ hr => exterior_tail_bound hg hr)
    (fun _ _ hr hrR N => area_annulus_lower hg hr hrR N)

end Springer
