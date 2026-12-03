module

public import Challenge.OddTheorems

set_option backward.proofsInPublic true
@[expose] public section

/- Frozen input: Springer/AreaTheorem.lean, Springer/AreaTwins.lean and Springer/AbstractClaims.lean -/
noncomputable section
open Set Complex
namespace Springer

theorem areaBound_of_sigma {g : ℂ → ℂ} (hg : Sigma g) : AreaBound g := by sorry

theorem odd_theorem_of_loewner (hL : NormalizedLoewnerRepresentation)
    {g : ℂ → ℂ} (hg : Sigma g) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) := by sorry

theorem springer_odd_of_loewner (hL : NormalizedLoewnerRepresentation)
    {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : Odd n) :
    ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
    (‖inverseCoeff g n‖ = sigmaBound n ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) := by sorry

theorem sigmaBound_of_prime {n : ℕ} (hn : 1 ≤ n) (hp : (n+1).Prime) :
    sigmaBound n = 2/((n:ℝ)+1) := by sorry

theorem even_order_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 4 ≤ n →
      ∃ g : ℂ → ℂ, Sigma g ∧ c * 2^n * (n:ℝ)^(-(3:ℝ)/2) ≤ ‖inverseCoeff g n‖ := by sorry

end Springer
end
