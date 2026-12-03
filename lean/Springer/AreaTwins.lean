module

public import Springer.AreaTheorem
public import Springer.OddTheorems

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Complex
namespace Springer

/-! Twins, without the area hypothesis, of the statements that take it. -/

theorem Sigma.first_coeff_norm_le_one {g : ℂ → ℂ} (hg : Sigma g) : ‖forwardCoeff g 1‖ ≤ 1 :=
  (areaBound_of_sigma hg).first_le_one

theorem Sigma.higher_coeff_vanish {g : ℂ → ℂ} (hg : Sigma g) (hb : ‖forwardCoeff g 1‖=1)
    {k : ℕ} (hk : 2≤k) : forwardCoeff g k=0 :=
  (areaBound_of_sigma hg).higher_vanish hb hk

theorem Sigma.eqOn_rotated_slit {g : ℂ → ℂ} (hg : Sigma g) (hb : ‖forwardCoeff g 1‖=1) :
    ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior :=
  (areaBound_of_sigma hg).eqOn_rotated_slit hg hb

theorem odd_equality_slit_of_disk {g : ℂ → ℂ} (hg : Sigma g) {m : ℕ} (hd : DiskBound g m)
    (he : ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) :
    ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior :=
  odd_equality_slit_of_area_and_disk hg (areaBound_of_sigma hg) hd he

theorem odd_theorem_of_disk {g : ℂ → ℂ} (hg : Sigma g) (hd : ∀ m, DiskBound g m) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) :=
  odd_theorem_of_area_and_disk hg (areaBound_of_sigma hg) hd

/-- Theorem 1.2, inequality and equality statement, given the normalized Loewner
existence theorem. -/
theorem odd_theorem_of_loewner (hL : NormalizedLoewnerRepresentation)
    {g : ℂ → ℂ} (hg : Sigma g) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) :=
  odd_theorem_of_loewner_and_area hL hg (areaBound_of_sigma hg)

end Springer
