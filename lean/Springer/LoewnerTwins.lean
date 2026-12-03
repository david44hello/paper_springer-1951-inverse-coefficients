module

public import Springer.ConformalAssembly
public import Springer.FirstCoefficientFlow
public import Springer.AbstractClaims

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Complex
namespace Springer

/-! Twins, without the normalized Loewner hypothesis, of the statements that take it. -/

theorem Sigma.normalizedLoewner_of_omitted_disk
    {g : ℂ → ℂ} (hg : Sigma g) (w : ℂ) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (hom : ∀ z∈exterior, ρ<‖g z-w‖) :
    ∃ p φ, NormalizedLoewnerData (flowDiskMap g w ρ) ρ p φ :=
  _root_.Springer.normalizedLoewner_of_omitted_disk normalizedLoewnerRepresentation hg w hρ hρ1 hom

/-- Theorem 1.3: the disk bound and refined odd-coefficient bound. -/
theorem disk_theorem {g : ℂ → ℂ} (hg : Sigma g) (m : ℕ) :
    DiskBound g m ∧ ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ) -
      diskWeight m*(1-‖forwardCoeff g 1‖^(m+1)) :=
  disk_theorem_of_loewner normalizedLoewnerRepresentation hg m

theorem firstCoeff_norm_le {g : ℂ → ℂ} (hg : Sigma g) : ‖forwardCoeff g 1‖≤1 :=
  firstCoeff_norm_le_of_loewner normalizedLoewnerRepresentation hg

theorem odd_numerical {g : ℂ → ℂ} (hg : Sigma g) (m : ℕ) :
    ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ) ∧
      (‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ) → ‖forwardCoeff g 1‖=1) :=
  odd_numerical_of_loewner normalizedLoewnerRepresentation hg m

/-- Theorem 1.2 under the exterior area bound, without the Loewner hypothesis. -/
theorem odd_theorem_of_area {g : ℂ → ℂ} (hg : Sigma g) (ha : AreaBound g) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) :=
  odd_theorem_of_loewner_and_area normalizedLoewnerRepresentation hg ha

/-- Remark 7.1 for the specified omitted closed disk. -/
theorem omitted_disk_improvement {g : ℂ → ℂ} (hg : Sigma g) (w : ℂ) {ρ : ℝ}
    (hr : 0<ρ) (hr1 : ρ<1) (hom : ∀ z∈exterior, ρ<‖g z-w‖) (m : ℕ) :
    ‖inverseCoeff g (2*m+1)+(diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ ≤
      (1-(1/2:ℝ)^m)*(catalan m:ℝ) -
      ((∑ k∈Finset.range (m+1), ((2*m).choose (2*k):ℝ)*(catalan (m-k):ℝ)*
        ‖w‖^(2*k)*ρ^(2*(m-k+1))) - diskWeight m*ρ^(2*m+2)) :=
  omitted_disk_improvement_of_loewner normalizedLoewnerRepresentation hg w hr hr1 hom m

/-- Theorem 1.2, inequality and equality statement, without unproved hypotheses. -/
theorem odd_theorem {g : ℂ → ℂ} (hg : Sigma g) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) :=
  odd_theorem_of_loewner normalizedLoewnerRepresentation hg

/-- Springer's conjecture at every odd order, with its equality case, without unproved hypotheses. -/
theorem springer_odd {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : Odd n) :
    ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
    (‖inverseCoeff g n‖ = sigmaBound n ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) :=
  springer_odd_of_loewner normalizedLoewnerRepresentation hg hn

end Springer
