-- Review of the main statements for Springer's inverse-coefficient conjecture.
-- Independent type checks for the three printed main theorems.
module

public import Springer.OddTheorems
public import Springer.EvenTheorem
public import Springer.AreaTwins
public import Springer.AbstractClaims
public import Springer.LoewnerTwins

open Springer Set Complex

namespace SpringerReview

noncomputable section

private abbrev agreesWithSlit (g : ℂ → ℂ) (θ : ℝ) :=
  EqOn g (fun z => z + Complex.exp ((θ : ℂ) * I) / z) {z : ℂ | 1 < ‖z‖}

-- 1.2. Equality at some odd order identifies the map on its domain.
-- Each rotated slit map attains equality at every odd order.
#check (@odd_theorem_of_loewner_and_area :
  NormalizedLoewnerRepresentation → ∀ {g : ℂ → ℂ}, Sigma g →
  (∃ A : ℝ, A ≤ 1 ∧ HasSum (fun k : ℕ => (k : ℝ) * ‖forwardCoeff g k‖ ^ 2) A) →
  (∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ)) ∧
  ((∃ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)) ↔
    ∃ θ : ℝ, agreesWithSlit g θ) ∧
  (∀ θ : ℝ, agreesWithSlit g θ → ∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)))
#check (catalan_factorial_real : ∀ m : ℕ,
  (catalan m : ℝ) = ((2*m).factorial : ℝ) / ((m.factorial : ℝ) * ((m+1).factorial : ℝ)))

-- The area theorem, for every map of the class, with the area sum written out.
#check (@areaBound_of_sigma : ∀ {g : ℂ → ℂ}, Sigma g →
  ∃ A : ℝ, A ≤ 1 ∧ HasSum (fun k : ℕ => (k : ℝ) * ‖forwardCoeff g k‖ ^ 2) A)

-- The normalized disk Loewner representation, with its full type written out.
#check (normalizedLoewnerRepresentation :
  ∀ (ψ : ℂ → ℂ) (ρ : ℝ), 0 < ρ → ρ < 1 → AnalyticOnNhd ℂ ψ disc → MapsTo ψ disc disc →
    InjOn ψ disc → ψ 0 = 0 → HasDerivAt ψ (ρ : ℂ) 0 →
    ∃ p φ, NormalizedLoewnerData ψ ρ p φ)

-- 1.2 again, without the area sum among its arguments.
#check (@odd_theorem_of_loewner :
  NormalizedLoewnerRepresentation → ∀ {g : ℂ → ℂ}, Sigma g →
  (∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ)) ∧
  ((∃ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)) ↔
    ∃ θ : ℝ, agreesWithSlit g θ) ∧
  (∀ θ : ℝ, agreesWithSlit g θ → ∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)))

-- 1.2 without the Loewner hypothesis, keeping the area sum among its arguments.
#check (@odd_theorem_of_area : ∀ {g : ℂ → ℂ}, Sigma g →
  (∃ A : ℝ, A ≤ 1 ∧ HasSum (fun k : ℕ => (k : ℝ) * ‖forwardCoeff g k‖ ^ 2) A) →
  (∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ)) ∧
  ((∃ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)) ↔
    ∃ θ : ℝ, agreesWithSlit g θ) ∧
  (∀ θ : ℝ, agreesWithSlit g θ → ∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)))

-- 1.2 unconditionally: neither Loewner existence nor the area bound is assumed.
#check (@odd_theorem : ∀ {g : ℂ → ℂ}, Sigma g →
  (∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ)) ∧
  ((∃ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)) ↔
    ∃ θ : ℝ, agreesWithSlit g θ) ∧
  (∀ θ : ℝ, agreesWithSlit g θ → ∀ m : ℕ, ‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ)))

-- The conjecture at every odd order, in its own terms: the conjectured bound is `sigmaBound`.
#check (@springer_odd_of_loewner :
  NormalizedLoewnerRepresentation → ∀ {g : ℂ → ℂ}, Sigma g → ∀ {n : ℕ}, Odd n →
  ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
  (‖inverseCoeff g n‖ = sigmaBound n ↔ ∃ θ : ℝ, agreesWithSlit g θ))

-- The conjecture at every odd order, unconditionally.
#check (@springer_odd : ∀ {g : ℂ → ℂ}, Sigma g → ∀ {n : ℕ}, Odd n →
  ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
  (‖inverseCoeff g n‖ = sigmaBound n ↔ ∃ θ : ℝ, agreesWithSlit g θ))

-- Even orders: the bound at a prime n + 1, and the growth that some maps reach.
#check (@sigmaBound_of_prime : ∀ {n : ℕ}, 1 ≤ n → (n+1).Prime → sigmaBound n = 2/((n:ℝ)+1))
#check (even_order_growth : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 4 ≤ n →
  ∃ g : ℂ → ℂ, Sigma g ∧ c * 2^n * (n:ℝ)^(-(3:ℝ)/2) ≤ ‖inverseCoeff g n‖)

-- 1.3. Expand the disk weight so that the sign, center and radius are checked.
private abbrev weight (m : ℕ) : ℝ := (1/2 : ℝ)^m * (catalan m : ℝ)
#check (@disk_theorem_of_loewner :
  NormalizedLoewnerRepresentation → ∀ {g : ℂ → ℂ}, Sigma g → ∀ m : ℕ,
  ‖inverseCoeff g (2*m+1) + (weight m : ℂ) * (forwardCoeff g 1)^(m+1)‖ ≤
      (1-(1/2 : ℝ)^m) * (catalan m : ℝ) ∧
  ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ) - weight m * (1-‖forwardCoeff g 1‖^(m+1)))

-- 1.3 unconditionally, with the disk weight expanded.
#check (@disk_theorem : ∀ {g : ℂ → ℂ}, Sigma g → ∀ m : ℕ,
  ‖inverseCoeff g (2*m+1) + (weight m : ℂ) * (forwardCoeff g 1)^(m+1)‖ ≤
      (1-(1/2 : ℝ)^m) * (catalan m : ℝ) ∧
  ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ) - weight m * (1-‖forwardCoeff g 1‖^(m+1)))

-- Numerical odd-order bound and first-coefficient equality criterion, unconditionally.
#check (@odd_numerical : ∀ {g : ℂ → ℂ}, Sigma g → ∀ m : ℕ,
  ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m : ℝ) ∧
    (‖inverseCoeff g (2*m+1)‖ = (catalan m : ℝ) → ‖forwardCoeff g 1‖ = 1))

-- Remark 7.1 for a specified omitted closed disk, unconditionally.
#check (@omitted_disk_improvement : ∀ {g : ℂ → ℂ}, Sigma g → ∀ (w : ℂ) {ρ : ℝ},
  0 < ρ → ρ < 1 → (∀ z ∈ {z : ℂ | 1 < ‖z‖}, ρ < ‖g z - w‖) → ∀ m : ℕ,
  ‖inverseCoeff g (2*m+1) + (weight m : ℂ) * (forwardCoeff g 1)^(m+1)‖ ≤
    (1-(1/2 : ℝ)^m) * (catalan m : ℝ) -
    ((∑ k ∈ Finset.range (m+1), ((2*m).choose (2*k) : ℝ) * (catalan (m-k) : ℝ) *
      ‖w‖^(2*k) * ρ^(2*(m-k+1))) - weight m * ρ^(2*m+2)))

-- 1.4. Check the existential conclusion and the stronger printed witness bounds.
#check (@even_order_counterexamples : ∀ {n : ℕ}, Even n → 4 ≤ n →
  ∃ g : ℂ → ℂ, Sigma g ∧ sigmaBound n < ‖inverseCoeff g n‖)
#check (even_four :
  Sigma (fun z : ℂ => z - 3/(4*z-2)) ∧
  arcMap '' exterior = {w : ℂ | ‖w-(3:ℂ)/2‖=2 ∧ w.re ≤ (1:ℝ)/2}ᶜ ∧
  ‖inverseCoeff arcMap 4‖ = (3:ℝ)/4 ∧ sigmaBound 4 = (2:ℝ)/5 ∧
  sigmaBound 4 < ‖inverseCoeff arcMap 4‖)
#check (@even_family : ∀ {m : ℕ}, 3 ≤ m →
  Sigma (fun z : ℂ => z+(1-1/(m:ℂ))/z+(1/(2*(m:ℂ)))/z^2) ∧
  ‖inverseCoeff (trinomialMap m) (2*m)‖ ≥
    (1/(4*(m:ℝ)))*((2*m).choose m:ℝ)*(1-1/(m:ℝ))^(m-1) ∧
  sigmaBound (2*m) < (1/(4*(m:ℝ)))*((2*m).choose m:ℝ)*(1-1/(m:ℝ))^(m-1))

#print axioms odd_theorem_of_loewner_and_area
#print axioms catalan_factorial_real
#print axioms disk_theorem_of_loewner
#print axioms actual_coefficient_flow
#print axioms even_order_counterexamples
#print axioms even_four
#print axioms even_family
#print axioms omitted_disk_improvement_of_loewner
#print axioms areaBound_of_sigma
#print axioms odd_theorem_of_loewner
#print axioms springer_odd_of_loewner
#print axioms sigmaBound_of_prime
#print axioms even_order_growth
#print axioms normalizedLoewnerRepresentation
#print axioms odd_theorem_of_area
#print axioms odd_theorem
#print axioms springer_odd
#print axioms disk_theorem
#print axioms odd_numerical
#print axioms omitted_disk_improvement

end

end SpringerReview
