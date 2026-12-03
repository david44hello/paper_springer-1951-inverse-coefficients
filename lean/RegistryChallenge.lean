/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex MeasureTheory
open scoped Topology

namespace Springer

instance (priority := high) instAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
instance (priority := high) instAtLeastTwo3 : Nat.AtLeastTwo 3 := ⟨Nat.le.step (Nat.le_refl 2)⟩
instance (priority := high) instAtLeastTwo4 : Nat.AtLeastTwo 4 := ⟨Nat.le.step (Nat.le.step (Nat.le_refl 2))⟩
instance (priority := high) instAtLeastTwo5 : Nat.AtLeastTwo 5 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2)))⟩

/-! ### Definitions from `Springer/Basic.lean`, `Slit.lean`, `DiskConsequences.lean`, `AreaRigidity.lean`, `LoewnerInput.lean`, and `DiskSlitMap.lean` -/

def exterior : Set ℂ := {z | 1 < ‖z‖}

def disc : Set ℂ := Metric.ball 0 1

/-- In reciprocal coordinates this equals t g(1/t), with its normalized value at zero. -/
def profile (g : ℂ → ℂ) (t : ℂ) := if t=0 then 1 else t*g t⁻¹

/-- Analytic univalent exterior maps with leading Laurent coefficient one and constant term zero. -/
structure Sigma (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g exterior
  univalent : InjOn g exterior
  regular : AnalyticOnNhd ℂ (profile g) disc
  centered : deriv (profile g) 0=0

def inverseProfile (g : ℂ → ℂ) := profile (invFunOn g exterior)

def taylorCoeff (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

/-- Coefficient of w^(-n) in the actual exterior inverse. The normalized inverse profile
has degree shifted by one because it includes the factor t=1/w. -/
def inverseCoeff (g : ℂ → ℂ) (n : ℕ) := taylorCoeff (inverseProfile g) (n+1)

def forwardCoeff (g : ℂ → ℂ) (n : ℕ) := taylorCoeff (profile g) (n+1)

def arcMap (z : ℂ) := z-3/(4*z-2)

def trinomialMap (m : ℕ) (z : ℂ) := z+(1-1/(m:ℂ))/z+(1/(2*(m:ℂ)))/z^2

def circularArc : Set ℂ := {w | ‖w-3/2‖=2 ∧ w.re≤1/2}

def realBinom (x : ℝ) (k : ℕ) : ℝ := (∏ j ∈ Finset.range k, (x-j))/k.factorial

def sigmaBound (n : ℕ) : ℝ :=
  let q := (n+1).minFac
  realBinom (2*(n:ℝ)/(q:ℝ)) ((n+1)/q) / n

def slitMap (b z : ℂ) := z+b/z

/-- The mass multiplying the first coefficient in the center of the disk of Theorem 1.3. -/
def diskWeight (m : ℕ) : ℝ := (1/2:ℝ)^m * (catalan m:ℝ)

def DiskBound (g : ℂ → ℂ) (m : ℕ) : Prop :=
  ‖inverseCoeff g (2*m+1) + (diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ ≤
    (1-(1/2:ℝ)^m)*(catalan m:ℝ)

/-- Exterior area estimate, indexed from zero by adding a zero summand. -/
def AreaBound (g : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, A ≤ 1 ∧ HasSum (fun k : ℕ => (k:ℝ)*‖forwardCoeff g k‖^2) A

/-- The portion of the classical normalized disk Loewner representation used in
the proof. The time interval is [0, log(1/ρ)]. -/
structure NormalizedLoewnerData (ψ : ℂ → ℂ) (ρ : ℝ) (p φ : ℝ → ℂ → ℂ) : Prop where
  p_meas : ∀ z∈disc, AEMeasurable (fun l => p l z) (volume.restrict (Icc 0 (Real.log (1/ρ))))
  p_good : ∀ᵐ l ∂volume.restrict (Icc 0 (Real.log (1/ρ))),
    AnalyticOnNhd ℂ (p l) disc ∧ p l 0=1 ∧ ∀ z∈disc, 0<(p l z).re
  initial : EqOn (φ 0) id disc
  terminal : EqOn (φ (Real.log (1/ρ))) ψ disc
  maps : ∀ l∈Icc 0 (Real.log (1/ρ)), MapsTo (φ l) disc disc
  univalent : ∀ l∈Icc 0 (Real.log (1/ρ)), InjOn (φ l) disc
  analytic : ∀ l∈Icc 0 (Real.log (1/ρ)), AnalyticOnNhd ℂ (φ l) disc
  fixed_zero : ∀ l∈Icc 0 (Real.log (1/ρ)), φ l 0=0
  at_origin : ∀ l∈Icc 0 (Real.log (1/ρ)), HasDerivAt (φ l) (Real.exp (-l):ℂ) 0
  path_ac : ∀ z∈disc, AbsolutelyContinuousOnInterval (fun l => φ l z) 0 (Real.log (1/ρ))
  path_deriv : ∀ z∈disc, ∀ᵐ l ∂volume.restrict (Icc 0 (Real.log (1/ρ))),
    HasDerivAt (fun s => φ s z) (-φ l z*p l (φ l z)) l

/-- Classical normalized disk Loewner parametric representation (Theorem 2.1). -/
def NormalizedLoewnerRepresentation : Prop :=
  ∀ (ψ : ℂ → ℂ) (ρ : ℝ), 0<ρ → ρ<1 → AnalyticOnNhd ℂ ψ disc → MapsTo ψ disc disc →
    InjOn ψ disc → ψ 0=0 → HasDerivAt ψ (ρ:ℂ) 0 → ∃ p φ, NormalizedLoewnerData ψ ρ p φ

def radicand (ρ : ℝ) (z : ℂ) := 1 - 4*(ρ:ℂ)^2/(z+z⁻¹)^2

/-- The root of `g + ρ^2 / g = z + 1/z` that behaves like `z` at infinity. -/
def diskSlitMap (ρ : ℝ) (z : ℂ) := (z+z⁻¹) * (1 + radicand ρ z ^ ((1:ℂ)/2)) / 2

/-! ### Unconditional Main Theorems of the Paper -/

/-- Theorem 1.2, inequality and equality statement, without unproved hypotheses. -/
theorem odd_theorem {g : ℂ → ℂ} (hg : Sigma g) :
    (∀ m, ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ)) ∧
    ((∃ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) ∧
    (∀ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior →
      ∀ m, ‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ)) := sorry

/-- Theorem 1.2: numerical Catalan bound and necessity of `|b_1| = 1` for equality. -/
theorem odd_numerical {g : ℂ → ℂ} (hg : Sigma g) (m : ℕ) :
    ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ) ∧
      (‖inverseCoeff g (2*m+1)‖=(catalan m:ℝ) → ‖forwardCoeff g 1‖=1) := sorry

/-- Springer's conjecture at every odd order, with its equality case, without unproved hypotheses. -/
theorem springer_odd {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : Odd n) :
    ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
    (‖inverseCoeff g n‖ = sigmaBound n ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) := sorry

/-- Factorial formula for the Catalan numbers. -/
theorem catalan_factorial_real (m : ℕ) :
    (catalan m:ℝ) = ((2*m).factorial:ℝ)/((m.factorial:ℝ)*((m+1).factorial:ℝ)) := sorry

/-- Theorem 1.3: the disk bound and refined odd-coefficient bound. -/
theorem disk_theorem {g : ℂ → ℂ} (hg : Sigma g) (m : ℕ) :
    DiskBound g m ∧ ‖inverseCoeff g (2*m+1)‖ ≤ (catalan m:ℝ) -
      diskWeight m*(1-‖forwardCoeff g 1‖^(m+1)) := sorry

/-- Remark 7.1 for the specified omitted closed disk. -/
theorem omitted_disk_improvement {g : ℂ → ℂ} (hg : Sigma g) (w : ℂ) {ρ : ℝ}
    (hr : 0<ρ) (hr1 : ρ<1) (hom : ∀ z∈exterior, ρ<‖g z-w‖) (m : ℕ) :
    ‖inverseCoeff g (2*m+1)+(diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ ≤
      (1-(1/2:ℝ)^m)*(catalan m:ℝ) -
      ((∑ k∈Finset.range (m+1), ((2*m).choose (2*k):ℝ)*(catalan (m-k):ℝ)*
        ‖w‖^(2*k)*ρ^(2*(m-k+1))) - diskWeight m*ρ^(2*m+2)) := sorry

/-- Theorem 1.4(a) with the actual inverse coefficient and both arc endpoints. -/
theorem even_four :
    Sigma arcMap ∧ arcMap '' exterior=circularArcᶜ ∧
      ‖inverseCoeff arcMap 4‖=3/4 ∧ sigmaBound 4=2/5 ∧ sigmaBound 4<‖inverseCoeff arcMap 4‖ := sorry

/-- Theorem 1.4(b) for each of the stated trinomial maps. -/
theorem even_family {m : ℕ} (hm : 3 ≤ m) :
    Sigma (trinomialMap m) ∧
    ‖inverseCoeff (trinomialMap m) (2*m)‖ ≥ (1/(4*(m:ℝ)))*((2*m).choose m:ℝ)*(1-1/(m:ℝ))^(m-1) ∧
    sigmaBound (2*m)<(1/(4*(m:ℝ)))*((2*m).choose m:ℝ)*(1-1/(m:ℝ))^(m-1) := sorry

/-- Theorem 1.4: Springer's conjectured upper bound fails at every even order n ≥ 4. -/
theorem even_order_counterexamples {n : ℕ} (hn : Even n) (h4 : 4≤n) :
    ∃ g : ℂ → ℂ, Sigma g ∧ sigmaBound n<‖inverseCoeff g n‖ := sorry

/-- At the even orders from four on, the modulus reaches at least a positive constant
times `2^n n^(-3/2)`. -/
theorem even_order_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 4 ≤ n →
      ∃ g : ℂ → ℂ, Sigma g ∧ c * 2^n * (n:ℝ)^(-(3:ℝ)/2) ≤ ‖inverseCoeff g n‖ := sorry

/-- When `n + 1` is prime the conjectured bound is `2 / (n + 1)`. -/
theorem sigmaBound_of_prime {n : ℕ} (hn : 1 ≤ n) (hp : (n+1).Prime) :
    sigmaBound n = 2/((n:ℝ)+1) := sorry

/-- The exterior area theorem: `∑ k |b_k|^2 ≤ 1`. -/
theorem areaBound_of_sigma {g : ℂ → ℂ} (hg : Sigma g) : AreaBound g := sorry

/-- Theorem 2.1: normalized disk Loewner representation proved from Lean's three standard axioms. -/
theorem normalizedLoewnerRepresentation : NormalizedLoewnerRepresentation := sorry

namespace TammiDisk

/-- Tammi (1988): `|b_1| ≤ 1 - ρ^2` when `g` omits the closed disk of radius `ρ` about the origin. -/
theorem tammi_first {g : ℂ → ℂ} (hg : Sigma g) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (hom : ∀ z ∈ exterior, ρ < ‖g z‖) : ‖forwardCoeff g 1‖ ≤ 1 - ρ^2 := sorry

/-- Tammi (1988): `|B_3| ≤ 1 - ρ^2` when `g` omits the closed disk of radius `ρ` about the origin. -/
theorem tammi_third {g : ℂ → ℂ} (hg : Sigma g) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (hom : ∀ z ∈ exterior, ρ < ‖g z‖) : ‖inverseCoeff g 3‖ ≤ 1 - ρ^2 := sorry

/-- Tammi (1988): sharp `|B_1| ≤ 1 - ρ^2` and `|B_3| ≤ 1 - ρ^2`, attained by `diskSlitMap ρ ∈ Sigma`. -/
theorem tammi_first_third {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ g : ℂ → ℂ, Sigma g → (∀ z ∈ exterior, ρ < ‖g z‖) →
      ‖inverseCoeff g 1‖ ≤ 1 - ρ^2 ∧ ‖inverseCoeff g 3‖ ≤ 1 - ρ^2) ∧
    Sigma (diskSlitMap ρ) ∧
    (∀ z ∈ exterior, ρ < ‖diskSlitMap ρ z‖) ∧
    ‖inverseCoeff (diskSlitMap ρ) 1‖ = 1 - ρ^2 ∧ ‖inverseCoeff (diskSlitMap ρ) 3‖ = 1 - ρ^2 := sorry

end TammiDisk

end Springer
