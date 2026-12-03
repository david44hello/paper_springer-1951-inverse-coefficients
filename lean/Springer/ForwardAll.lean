/-
The analogue `|b_n| ≤ 2/(n+1)` of Springer's conjecture for the coefficients of the map itself fails at every order
`n ≥ 3`: at odd orders by the root transform of a composition of slit maps, at order four by Kubota's extremal map, and
at even orders from six on by an algebraic family of maps.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.ForwardCounterexample
public import Springer.KubotaMap
public import Springer.ForwardEven

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
namespace Springer

/-- For every `n ≥ 3` some map of the class has `|b_n| > 2/(n+1)`. -/
theorem forward_conjecture_fails {n : ℕ} (hn : 3 ≤ n) :
    ∃ g : ℂ → ℂ, Sigma g ∧ 2/((n:ℝ)+1) < ‖forwardCoeff g n‖ := by
  rcases Nat.even_or_odd n with he | ho
  · rcases eq_or_ne n 4 with rfl | h4
    · obtain ⟨g, hg, _, _, _, hre, _⟩ := kubota_extremal_exists
      refine ⟨g, hg, ?_⟩
      have h := Complex.re_le_norm (forwardCoeff g 4)
      rw [hre] at h
      norm_num at h ⊢
      linarith
    · obtain ⟨k, hk⟩ := he
      exact forward_conjecture_fails_even (by omega) ⟨k, hk⟩
  · exact forward_conjecture_fails_odd hn ho

end Springer
