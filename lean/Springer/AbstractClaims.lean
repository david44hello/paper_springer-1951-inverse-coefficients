module

public import Springer.AreaTwins
public import Springer.EvenTheorem

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Complex Finset
namespace Springer

/-! The links from the main theorems to the form of the conjecture, and the growth at even orders. -/

/-- At an odd order the conjectured bound is a Catalan number. -/
theorem sigmaBound_odd (m : ℕ) : sigmaBound (2*m+1) = (catalan m:ℝ) := by
  have hq : (2*m+1+1).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr ⟨m+1, by ring⟩
  have h1 : ∏ j ∈ range (m+1), ((2*(m:ℝ)+1) - j) = ((2*m+1).descFactorial (m+1) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl (fun j hj => ?_)
    rw [Nat.cast_sub (by have := mem_range.mp hj; omega)]
    push_cast
    ring
  have h2 : (m.factorial:ℝ) * ((2*m+1).descFactorial (m+1) : ℝ) = ((2*m+1).factorial : ℝ) := by
    have H := Nat.factorial_mul_descFactorial (n := 2*m+1) (k := m+1) (by omega)
    rw [show 2*m+1-(m+1) = m by omega] at H
    exact_mod_cast H
  have h3 : ((2*m+1).factorial : ℝ) = (2*(m:ℝ)+1) * ((2*m).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hm : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ((m+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  have hn : 2*(m:ℝ)+1 ≠ 0 := by positivity
  have hD : ((2*m+1).descFactorial (m+1) : ℝ) =
      (2*(m:ℝ)+1) * ((2*m).factorial : ℝ) / (m.factorial:ℝ) := by
    rw [eq_div_iff hm]
    linear_combination h2 + h3
  have hv : 2 * ((2*m+1 : ℕ):ℝ) / ((2 : ℕ):ℝ) = 2*(m:ℝ)+1 := by push_cast; ring
  have hc : ((2*m+1 : ℕ):ℝ) = 2*(m:ℝ)+1 := by push_cast; ring
  rw [catalan_factorial_real]
  unfold sigmaBound realBinom
  simp only [hq]
  rw [show (2*m+1+1)/2 = m+1 by omega, hv, hc, h1, hD]
  field_simp

/-- Springer's conjecture at every odd order, with its equality case, given the
normalized Loewner existence theorem. -/
theorem springer_odd_of_loewner (hL : NormalizedLoewnerRepresentation)
    {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : Odd n) :
    ‖inverseCoeff g n‖ ≤ sigmaBound n ∧
    (‖inverseCoeff g n‖ = sigmaBound n ↔
      ∃ θ : ℝ, EqOn g (slitMap (Complex.exp ((θ:ℂ)*I))) exterior) := by
  obtain ⟨m, rfl⟩ := hn
  rw [sigmaBound_odd]
  obtain ⟨h1, h2, h3⟩ := odd_theorem_of_loewner hL hg
  exact ⟨h1 m, fun he => h2.mp ⟨m, he⟩, fun ⟨θ, hθ⟩ => h3 θ hθ m⟩

/-- When `n + 1` is prime the conjectured bound is `2 / (n + 1)`. -/
theorem sigmaBound_of_prime {n : ℕ} (hn : 1 ≤ n) (hp : (n+1).Prime) :
    sigmaBound n = 2/((n:ℝ)+1) := by
  have hq : (n+1).minFac = n+1 := hp.minFac_eq
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  unfold sigmaBound realBinom
  simp only [hq]
  rw [Nat.div_self (Nat.succ_pos n)]
  simp only [prod_range_one, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, sub_zero, div_one,
    Nat.cast_add]
  field_simp

private theorem sixteen_pow_le_centralBinom_sq {m : ℕ} (hm : 1 ≤ m) :
    16^m ≤ 4*m*(Nat.centralBinom m)^2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    have hsq : 4*m*(m+1) ≤ (2*m+1)^2 := by nlinarith
    calc (m+1) * 16^(m+1) = 16*(m+1) * 16^m := by ring
      _ ≤ 16*(m+1) * (4*m*(Nat.centralBinom m)^2) := Nat.mul_le_mul_left _ ih
      _ = 16 * (4*m*(m+1)) * (Nat.centralBinom m)^2 := by ring
      _ ≤ 16 * (2*m+1)^2 * (Nat.centralBinom m)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
      _ = 4 * (2*(2*m+1)*Nat.centralBinom m)^2 := by ring
      _ = 4 * ((m+1) * Nat.centralBinom (m+1))^2 := by rw [h]
      _ = (m+1) * (4*(m+1)*(Nat.centralBinom (m+1))^2) := by ring

private theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3:ℝ)/2) = (x * Real.sqrt x)⁻¹ := by
  rw [show -(3:ℝ)/2 = -(1 + 1/2) by norm_num, Real.rpow_neg hx.le, Real.rpow_add hx,
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- At the even orders from four on, the modulus reaches at least a positive constant
times `2^n n^(-3/2)`. -/
theorem even_order_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 4 ≤ n →
      ∃ g : ℂ → ℂ, Sigma g ∧ c * 2^n * (n:ℝ)^(-(3:ℝ)/2) ≤ ‖inverseCoeff g n‖ := by
  refine ⟨1/(2*Real.sqrt 2*Real.exp 1), by positivity, fun n hn h4 => ?_⟩
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul] at h4 ⊢
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hm : m = 2
  · subst m
    refine ⟨arcMap, even_four.1, ?_⟩
    rw [show 2*2 = 4 by norm_num, even_four.2.2.1, rpow_neg_three_halves (by norm_num)]
    have h4s : Real.sqrt ((4:ℕ):ℝ) = 2 := by
      rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4s]
    have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h1s : 1 ≤ Real.sqrt 2 := by nlinarith
    have hb : 2 ≤ Real.sqrt 2 * Real.exp 1 := by nlinarith
    have hv : 1/(2*Real.sqrt 2*Real.exp 1) * 2^4 * (((4:ℕ):ℝ) * 2)⁻¹ =
        (Real.sqrt 2 * Real.exp 1)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [hv]
    exact le_trans (inv_anti₀ two_pos hb) (by norm_num)
  · have hm3 : 3 ≤ m := by omega
    obtain ⟨hS, hlo, _⟩ := even_family hm3
    refine ⟨trinomialMap m, hS, le_trans ?_ hlo⟩
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    have hsm2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
    have hC : (4:ℝ)^m ≤ 2*Real.sqrt m*((2*m).choose m:ℝ) := by
      have H : (16:ℝ)^m ≤ 4*m*((2*m).choose m:ℝ)^2 := by
        have H' := sixteen_pow_le_centralBinom_sq (m := m) (by omega)
        rw [Nat.centralBinom] at H'
        exact_mod_cast H'
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      calc ((4:ℝ)^m)^2 = 16^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ 4*m*((2*m).choose m:ℝ)^2 := H
        _ = (2*Real.sqrt m*((2*m).choose m:ℝ))^2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm0.le]; ring
    have hP : (Real.exp 1)⁻¹ ≤ (1-1/(m:ℝ))^(m-1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
      have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hbase : 1-1/((k+1 : ℕ):ℝ) = (1+1/(k:ℝ))⁻¹ := by
        have hk1 : (k:ℝ)+1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      have hle : (1+1/(k:ℝ))^k ≤ Real.exp 1 := by
        have h1 : 1+1/(k:ℝ) ≤ Real.exp (1/(k:ℝ)) := by
          rw [add_comm]; exact Real.add_one_le_exp _
        refine le_trans (pow_le_pow_left₀ (by positivity) h1 k) (le_of_eq ?_)
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [Nat.add_sub_cancel, hbase, inv_pow]
      exact inv_anti₀ (by positivity) hle
    have hn2 : (0:ℝ) < ((2*m : ℕ):ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
    have hv : 1/(2*Real.sqrt 2*Real.exp 1) * 2^(2*m) * (((2*m : ℕ):ℝ))^(-(3:ℝ)/2) =
        1/(4*(m:ℝ)) * ((4:ℝ)^m/(2*Real.sqrt m)) * (Real.exp 1)⁻¹ := by
      have hsplit : Real.sqrt ((2*m : ℕ):ℝ) = Real.sqrt 2 * Real.sqrt m := by
        push_cast
        exact Real.sqrt_mul (by norm_num) _
      rw [rpow_neg_three_halves hn2, hsplit, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
      push_cast
      field_simp
      linear_combination (-2 : ℝ) * hs2
    rw [hv]
    have hC' : (4:ℝ)^m/(2*Real.sqrt m) ≤ ((2*m).choose m:ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_comm ((2*m).choose m:ℝ)]
      exact hC
    exact mul_le_mul (mul_le_mul_of_nonneg_left hC' (by positivity)) hP (by positivity)
      (by positivity)

end Springer
