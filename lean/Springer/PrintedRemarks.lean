/-
Further printed statements of the paper: the polynomial form of the inverse coefficients, arithmetic facts on the
conjectured bound, the moduli of the slit maps against it, the closed forms with square roots, the scaled Joukowski
map and the comparisons with other bounds.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.SlitFamily
public import Springer.Growth
public import Springer.Consequences
public import Springer.ResidueRemarks

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Complex Finset
open scoped Topology Real Nat
namespace Springer

/-! ### The inverse coefficients are polynomials in the coefficients of the map -/

private theorem taylorCoeff_pow_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n m : ℕ) :
    taylorCoeff (fun t => f t^n) m = ((PowerSeries.mk (taylorCoeff f))^n).coeff m := by
  induction n generalizing m with
  | zero =>
    have h : (fun t : ℂ => f t^0) = fun t : ℂ => t^0 := by funext t; simp
    rw [h, taylorCoeff_pow, pow_zero, PowerSeries.coeff_one]
  | succ n ih =>
    have hsplit : (fun t => f t^(n+1)) = fun t => f t^n * f t := by funext t; rw [pow_succ]
    have hpow : AnalyticAt ℂ (fun t => f t^n) 0 := hf.pow n
    rw [hsplit, taylorCoeff_mul hpow hf, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun i _ => by rw [ih, PowerSeries.coeff_mk]

/-- The inverse coefficient `B_n` is a polynomial with rational coefficients in `b_1, ..., b_n`, the same polynomial
for every map of the class. -/
theorem inverseCoeff_polynomial {n : ℕ} (hn : n ≠ 0) :
    ∃ P : MvPolynomial (Fin n) ℚ, ∀ g : ℂ → ℂ, Sigma g →
      inverseCoeff g n = MvPolynomial.aeval (fun i : Fin n => forwardCoeff g (i.1+1)) P := by
  let A : PowerSeries (MvPolynomial (Fin n) ℚ) := PowerSeries.mk fun k =>
    if k = 0 then 1 else if h : 2 ≤ k ∧ k ≤ n+1 then MvPolynomial.X ⟨k-2, by omega⟩ else 0
  refine ⟨MvPolynomial.C (-(1/(n:ℚ))) * (A^n).coeff (n+1), fun g hg => ?_⟩
  let ev : MvPolynomial (Fin n) ℚ →+* ℂ :=
    (MvPolynomial.aeval fun i : Fin n => forwardCoeff g (i.1+1)).toRingHom
  have hP : AnalyticAt ℂ (profile g) 0 := hg.regular _ (by simp [disc])
  have hagree : ∀ k ≤ n+1,
      (PowerSeries.map ev A).coeff k = (PowerSeries.mk (taylorCoeff (profile g))).coeff k := by
    intro k hk
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_mk]
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp [taylorCoeff, hg.centered]
    | j+2, hj =>
      have hcond : 2 ≤ j+2 ∧ j+2 ≤ n+1 := ⟨by omega, hj⟩
      rw [ite_eq_right (by omega : j+2 ≠ 0)]
      simp [ev, forwardCoeff, hj]
  have H := inverse_residue hg hn
  rw [taylorCoeff_pow_series hP, ← coeff_pow_agree hagree n (n+1) le_rfl, ← map_pow, PowerSeries.coeff_map] at H
  have hev : MvPolynomial.aeval (fun i : Fin n => forwardCoeff g (i.1+1)) ((A^n).coeff (n+1))
      = ev ((A^n).coeff (n+1)) := rfl
  rw [map_mul, MvPolynomial.aeval_C, hev]
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply mul_left_cancel₀ hne
  rw [H]
  simp only [one_div, map_neg, map_inv₀, map_natCast]
  field_simp

/-- `B_1 = -b_1`. -/
theorem inverseCoeff_first {g : ℂ → ℂ} (hg : Sigma g) : inverseCoeff g 1 = -forwardCoeff g 1 := by
  have H := inverse_residue hg (one_ne_zero)
  simpa [pow_one, forwardCoeff] using H

/-! ### Arithmetic facts -/

/-- The first values of the Catalan numbers. -/
theorem catalan_first_values :
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [catalan_eq_centralBinom_div] <;> rfl

/-- At an even order the least prime divisor of `n + 1` is at least `5` exactly when `3` does not divide `n + 1`. -/
theorem five_le_minFac_iff {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) : 5 ≤ (n+1).minFac ↔ ¬ 3 ∣ n+1 := by
  have hp : (n+1).minFac.Prime := Nat.minFac_prime (by omega)
  have hodd : ¬ 2 ∣ n+1 := by obtain ⟨k, hk⟩ := hn; omega
  constructor
  · intro h h3
    have := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 3) h3
    omega
  · intro h3
    have h2' : (n+1).minFac ≠ 2 := fun h => hodd (h ▸ Nat.minFac_dvd _)
    have h3' : (n+1).minFac ≠ 3 := fun h => h3 (h ▸ Nat.minFac_dvd _)
    have h4' : (n+1).minFac ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    have := hp.two_le
    omega

/-! ### The slit maps against the conjectured bound -/

private theorem realBinom_eq_prod (x : ℝ) (k : ℕ) :
    realBinom x k = ∏ i ∈ range k, (x - k + 1 + i)/(i+1) := by
  rw [prod_div_distrib]
  unfold realBinom
  congr 1
  · rw [← prod_range_reflect (fun i : ℕ => x - k + 1 + (i:ℝ)) k]
    refine prod_congr rfl fun j hj => ?_
    have hjk := mem_range.mp hj
    have h : ((k-1-j : ℕ) : ℝ) = k - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [h]
    ring
  · rw [← prod_range_add_one_eq_factorial]
    push_cast
    rfl

private def slitProduct (α : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (1 + α*k/(i+1))

private theorem slitProduct_monotone {α : ℝ} (hα : 0 ≤ α) : Monotone (slitProduct α) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold slitProduct
  rw [prod_range_succ]
  have hstep : ∏ i ∈ range k, (1 + α*(k:ℝ)/(i+1)) ≤ ∏ i ∈ range k, (1 + α*((k+1 : ℕ):ℝ)/(i+1)) := by
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have h : α*(k:ℝ) ≤ α*((k+1 : ℕ):ℝ) := mul_le_mul_of_nonneg_left (by simp) hα
    gcongr
  refine hstep.trans (le_mul_of_one_le_right (prod_nonneg fun i _ => by positivity) ?_)
  have : (0:ℝ) ≤ α*((k+1 : ℕ):ℝ)/((k:ℝ)+1) := by positivity
  linarith

private theorem slit_binom {n d : ℕ} (hd : d ≠ 0) (hdvd : d ∣ n+1) :
    realBinom (2*(n:ℝ)/(d:ℝ)) ((n+1)/d) = slitProduct (1 - 2/((n:ℝ)+1)) ((n+1)/d) := by
  rw [realBinom_eq_prod]
  unfold slitProduct
  refine prod_congr rfl fun i _ => ?_
  have hk : (((n+1)/d : ℕ) : ℝ) = ((n:ℝ)+1)/d := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hd)]
    push_cast
    rfl
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  have hi : (i:ℝ)+1 ≠ 0 := by positivity
  rw [hk]
  field_simp
  ring

/-- No inverse coefficient of a slit map `g_p` exceeds the conjectured bound. -/
theorem slitFamily_le_sigmaBound {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : n ≠ 0) :
    ‖inverseCoeff (slitFamily p) n‖ ≤ sigmaBound n := by
  have hs := (slitFamily_attains_sigmaBound hn).2
  rw [slitFamily_inverseCoeff hp hn]
  split_ifs with hdvd
  · have hq : (n+1).minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : (n+1).minFac ≤ p := Nat.minFac_le_of_dvd hp hdvd
    have hα : (0:ℝ) ≤ 1 - 2/((n:ℝ)+1) := by
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    have hbinp := slit_binom (n := n) (d := p) (by omega) hdvd
    have hbinq := slit_binom (n := n) (d := (n+1).minFac) hq.pos.ne' (Nat.minFac_dvd _)
    have hnonneg : 0 ≤ slitProduct (1 - 2/((n:ℝ)+1)) ((n+1)/p) :=
      prod_nonneg fun i _ => by
        have := div_nonneg (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) ((n+1)/p))) (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
        linarith
    rw [norm_neg, norm_real, Real.norm_eq_abs, hbinp, abs_of_nonneg (div_nonneg hnonneg (Nat.cast_nonneg n))]
    unfold sigmaBound
    simp only []
    rw [hbinq]
    exact div_le_div_of_nonneg_right
      (slitProduct_monotone hα (Nat.div_le_div_left hqp hq.pos)) (Nat.cast_nonneg n)
  · rw [norm_zero, ← hs]
    exact norm_nonneg _

/-- A map whose `n`th inverse coefficient exceeds the conjectured bound has no `p`-fold symmetry. The theorem of
Bazilevich and Netanyahu, that among the maps with `p`-fold symmetry the slit map `g_p` maximizes every inverse
coefficient, is the hypothesis `hBN`. -/
theorem no_symmetry_of_excess {p : ℕ} (hp : 2 ≤ p)
    (hBN : ∀ g : ℂ → ℂ, Sigma g →
      (∀ z ∈ exterior, g (exp (2*π*I/p) * z) = exp (2*π*I/p) * g z) →
      ∀ n, n ≠ 0 → ‖inverseCoeff g n‖ ≤ ‖inverseCoeff (slitFamily p) n‖)
    {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : n ≠ 0) (h : sigmaBound n < ‖inverseCoeff g n‖) :
    ¬ ∀ z ∈ exterior, g (exp (2*π*I/p) * z) = exp (2*π*I/p) * g z :=
  fun hs => (not_le.mpr h) ((hBN g hg hs n hn).trans (slitFamily_le_sigmaBound hp hn))

/-- The lower bound with the factor `e` quoted in Problem 6.6 fails for all large `N = m + 1`. -/
theorem no_lower_bound_with_e :
    ∀ᶠ m : ℕ in atTop, ∀ g : ℂ → ℂ, Sigma g →
      ‖inverseCoeff g (2*m+1)‖ < (1 - 1/4) * (Real.exp 1 * (4^m / √(π*((m:ℝ)+1)^3))) := by
  refine (odd_inverseCoeff_growth (ε := 1) one_pos).mono fun m h g hg => lt_of_lt_of_le (h.2 g hg) ?_
  have hA : (0:ℝ) ≤ 4^m / √(π*((m:ℝ)+1)^3) := by positivity
  have he : (2:ℝ) ≤ (3/4) * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_right he hA]

/-! ### The closed forms with square roots -/

/-- The generating function of the Catalan numbers inside its disk of convergence, with the principal square root. -/
theorem hasSum_catalan_closed {x : ℂ} (hx : ‖x‖ < 1/4) :
    HasSum (fun m : ℕ => (catalan m : ℂ) * x^(m+1)) ((1 - (1-4*x)^((1:ℂ)/2))/2) := by
  set f : ℕ → ℂ := fun m => (catalan m : ℂ) * x^(m+1) with hfdef
  set r : ℝ := ‖x‖ with hr
  set t : ℕ → ℝ := fun m => (catalan m : ℝ) * r^(m+1) with htdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hfn : ∀ m, ‖f m‖ = t m := fun m => by simp [hfdef, htdef, hr]
  have ht0 : ∀ m, 0 ≤ t m := fun m => by rw [← hfn]; exact norm_nonneg _
  have hcat : ∀ m, catalan m ≤ 4^m := fun m => by
    rw [catalan_eq_centralBinom_div]
    refine (Nat.div_le_self _ _).trans ?_
    rw [Nat.centralBinom_eq_two_mul_choose, show (4:ℕ)^m = 2^(2*m) by rw [pow_mul]; norm_num]
    exact Nat.choose_le_two_pow _ _
  have hsum : Summable t := by
    refine Summable.of_nonneg_of_le ht0 (fun m => ?_)
      ((summable_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 4*r) (by linarith)).mul_left r)
    have h : (catalan m : ℝ) ≤ 4^m := by exact_mod_cast hcat m
    calc t m ≤ 4^m * r^(m+1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = r * (4*r)^m := by rw [mul_pow, pow_succ]; ring
  have hfnorm : Summable fun m => ‖f m‖ := by simpa only [hfn] using hsum
  have hf : Summable f := hfnorm.of_norm
  have hrec : ∀ n, ∑ k ∈ range (n+1), catalan k * catalan (n-k) = catalan (n+1) := fun n => by
    rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) n]
  have hconv : ∀ (y : ℂ) (n : ℕ), ∑ k ∈ range (n+1), ((catalan k : ℂ) * y^(k+1)) * ((catalan (n-k) : ℂ) * y^(n-k+1))
      = (catalan (n+1) : ℂ) * y^(n+2) := by
    intro y n
    rw [← hrec n, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [show n+2 = (k+1) + (n-k+1) by omega, pow_add y (k+1)]
    push_cast
    ring
  have hconvr : ∀ n, ∑ k ∈ range (n+1), t k * t (n-k) = t (n+1) := by
    intro n
    have h := hconv (r:ℂ) n
    simp only [htdef]
    exact_mod_cast h
  have hpart : ∀ N, ∑ m ∈ range N, t m ≤ 1/2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h0 : 0 ≤ ∑ m ∈ range N, t m := sum_nonneg fun m _ => ht0 m
      have hsq : ∑ m ∈ range N, t (m+1) ≤ (∑ m ∈ range N, t m) * (∑ m ∈ range N, t m) := by
        simp only [← hconvr]
        rw [sum_range_diag_flip N fun i j => t i * t j, sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
          fun j _ _ => mul_nonneg (ht0 i) (ht0 j)
      have hfirst : t 0 = r := by simp [htdef]
      rw [sum_range_succ', hfirst]
      nlinarith
  have htsum : ∑' m, t m ≤ 1/2 := Real.tsum_le_of_sum_range_le ht0 hpart
  set c : ℂ := ∑' m, f m with hc
  have hcnorm : ‖c‖ ≤ 1/2 := by
    refine (norm_tsum_le_tsum_norm hfnorm).trans ?_
    simpa only [hfn] using htsum
  have hquad : c * c = c - x := by
    have h := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfnorm hfnorm
    rw [← hc] at h
    have hstep : (fun n => ∑ k ∈ range (n+1), f k * f (n-k)) = fun n => f (n+1) := by
      funext n
      simpa only [hfdef] using hconv x n
    rw [hstep] at h
    have hsplit := hf.tsum_eq_zero_add
    rw [← hc] at hsplit
    have h0 : f 0 = x := by simp [hfdef]
    rw [h, hsplit, h0]
    ring
  have hsq : (1-2*c)^2 = 1-4*x := by linear_combination 4*hquad
  have hre : 0 < (1-2*c).re := by
    have h1 : (2*c).re ≤ 1 := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul]
      norm_num
      linarith
    have h2 : 0 ≤ (1-2*c).re := by
      rw [sub_re, one_re]
      linarith
    refine lt_of_le_of_ne h2 fun h0 => ?_
    have h3 : ((1-2*c)^2).re = -((1-2*c).im^2) := by
      rw [pow_two, mul_re, ← h0]
      ring
    have h4 : (1-4*x).re = 1 - 4*x.re := by simp
    rw [hsq, h4] at h3
    have h5 : x.re ≤ r := re_le_norm x
    nlinarith [sq_nonneg (1-2*c).im]
  have hroot : (1-4*x)^((1:ℂ)/2) = 1-2*c := by
    rw [← hsq, one_div]
    exact sq_cpow_two_inv hre
  have hval : (1 - (1-4*x)^((1:ℂ)/2))/2 = c := by rw [hroot]; ring
  rw [hval]
  exact hf.hasSum

/-- `S_τ(w) = (w - sqrt(w² - 4τ))/2 = Σ C_m τ^(m+1) w^(-(2m+1))`, with the branch of the square root that behaves
like `w`, written `w * sqrt(1 - 4τ/w²)`. -/
theorem hasSum_slitProfile_closed {τ w : ℂ} (h : 4*‖τ‖ < ‖w‖^2) :
    HasSum (fun m : ℕ => (catalan m : ℂ) * τ^(m+1) * (w⁻¹)^(2*m+1))
      ((w - w*(1-4*τ/w^2)^((1:ℂ)/2))/2) := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
    linarith [norm_nonneg τ]
  have hx : ‖τ/w^2‖ < 1/4 := by
    rw [norm_div, norm_pow, div_lt_iff₀ (by positivity)]
    linarith
  have H := (hasSum_catalan_closed hx).mul_left w
  have hterm : (fun m : ℕ => w * ((catalan m : ℂ) * (τ/w^2)^(m+1)))
      = fun m : ℕ => (catalan m : ℂ) * τ^(m+1) * (w⁻¹)^(2*m+1) := by
    funext m
    rw [div_pow, ← pow_mul, show 2*(m+1) = (2*m+1)+1 by omega, pow_succ w, inv_pow]
    field_simp
  have hval : w * ((1 - (1-4*(τ/w^2))^((1:ℂ)/2))/2) = (w - w*(1-4*τ/w^2)^((1:ℂ)/2))/2 := by
    rw [← mul_div_assoc 4 τ]
    ring
  rwa [hterm, hval] at H

/-- `F_τ(w) = w - sqrt(w² - 2τ) = Σ 2^(-m) C_m τ^(m+1) w^(-(2m+1))`. -/
theorem hasSum_modelF_closed {τ w : ℂ} (h : 2*‖τ‖ < ‖w‖^2) :
    HasSum (fun m : ℕ => (diskWeight m : ℂ) * τ^(m+1) * (w⁻¹)^(2*m+1))
      (w - w*(1-2*τ/w^2)^((1:ℂ)/2)) := by
  have h' : 4*‖τ/2‖ < ‖w‖^2 := by
    rw [norm_div]
    norm_num
    linarith
  have H := (hasSum_slitProfile_closed h').mul_left 2
  have hterm : (fun m : ℕ => 2 * ((catalan m : ℂ) * (τ/2)^(m+1) * (w⁻¹)^(2*m+1)))
      = fun m : ℕ => (diskWeight m : ℂ) * τ^(m+1) * (w⁻¹)^(2*m+1) := by
    funext m
    unfold diskWeight
    push_cast
    rw [div_pow, div_pow, one_pow, pow_succ (2:ℂ)]
    field_simp
  have hval : 2 * ((w - w*(1-4*(τ/2)/w^2)^((1:ℂ)/2))/2) = w - w*(1-2*τ/w^2)^((1:ℂ)/2) := by
    rw [show 4*(τ/2) = 2*τ by ring]
    ring
  rwa [hterm, hval] at H

/-! ### The map `z + t/z` -/

/-- For `t > 0` the map `z + t/z` takes `|z| > √t` one-to-one onto the complement of the segment
`[-2√t, 2√t]`. -/
theorem joukowski_radius {t : ℝ} (ht : 0 < t) :
    InjOn (fun z : ℂ => z + (t:ℂ)/z) {z | √t < ‖z‖} ∧
    (fun z : ℂ => z + (t:ℂ)/z) '' {z | √t < ‖z‖}
      = {w : ℂ | ¬∃ s ∈ Icc (-(2*√t)) (2*√t), w = (s:ℂ)} := by
  set r : ℝ := √t with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht' : (t:ℂ) = (r:ℂ)^2 := by
    rw [← ofReal_pow, hrdef, Real.sq_sqrt ht.le]
  have hnorm : ∀ z : ℂ, ‖z/r‖ = ‖z‖/r := fun z => by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hext : ∀ z : ℂ, r < ‖z‖ → 1 < ‖z/r‖ := fun z hz => by
    rw [hnorm, one_lt_div hr]
    exact hz
  have hform : ∀ z : ℂ, z ≠ 0 → z + (t:ℂ)/z = r * (z/r + (z/r)⁻¹) := fun z hz => by
    rw [ht', inv_div]
    field_simp
  have hne : ∀ z : ℂ, r < ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.mp (hr.trans hz)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only at hab
    rw [hform a (hne a ha), hform b (hne b hb)] at hab
    have h := joukowski_injective (hext a ha) (hext b hb) (mul_left_cancel₀ hr' hab)
    exact (div_left_inj' hr').mp h
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨s, hs, heq⟩
      simp only at heq
      rw [hform z (hne z hz)] at heq
      have hu : z/r ≠ 0 := div_ne_zero (hne z hz) hr'
      have hs' : s/r ∈ Icc (-2:ℝ) 2 := by
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hr]; linarith [hs.1]
        · rw [div_le_iff₀ hr]; linarith [hs.2]
      have h2 : z/r + (z/r)⁻¹ = ((s/r : ℝ) : ℂ) := by
        rw [ofReal_div, eq_div_iff hr', mul_comm]
        exact heq
      have h1 := norm_eq_one_of_add_inv hu hs' h2
      exact (ne_of_gt (hext z hz)) h1
    · intro hw
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((w/r)^2 - 4) (by norm_num : 0 < 2)
      set u : ℂ := (w/r + a)/2 with hudef
      have hprod : u * (w/r - u) = 1 := by
        rw [hudef]
        linear_combination (-(1:ℂ)/4)*ha
      have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one hprod
      have hsum : u + u⁻¹ = w/r := by
        rw [inv_eq_of_mul_eq_one_right hprod]
        ring
      have key : ∀ v : ℂ, v ≠ 0 → v + v⁻¹ = w/r → 1 < ‖v‖ →
          w ∈ (fun z : ℂ => z + (t:ℂ)/z) '' {z | r < ‖z‖} := by
        intro v hv hvs hv1
        have hmem : r < ‖(r:ℂ)*v‖ := by
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
          exact lt_mul_of_one_lt_right hr hv1
        refine ⟨(r:ℂ)*v, hmem, ?_⟩
        simp only
        rw [hform _ (hne _ hmem), mul_div_cancel_left₀ v hr', hvs]
        field_simp
      rcases lt_trichotomy ‖u‖ 1 with h | h | h
      · refine key u⁻¹ (inv_ne_zero hu) (by rw [inv_inv, add_comm]; exact hsum) ?_
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hu)).mpr h
      · exfalso
        apply hw
        have hconj : u⁻¹ = (starRingEnd ℂ) u := by
          rw [inv_def, normSq_eq_norm_sq, h]
          simp
        rw [hconj, add_conj] at hsum
        have hre : |u.re| ≤ 1 := h ▸ abs_re_le_norm u
        rw [abs_le] at hre
        refine ⟨r*(2*u.re), ⟨by nlinarith [hre.1], by nlinarith [hre.2]⟩, ?_⟩
        rw [ofReal_mul, hsum]
        field_simp
      · exact key u hu hsum h

/-! ### The comparisons at the orders 23, 25 and 31 -/

private theorem geom_lower {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (n : ℕ) :
    ∑ i ∈ range n, a^i ≤ ∑ i ∈ range n, x^i :=
  sum_le_sum fun i _ => pow_le_pow_left₀ ha hax i

/-- The comparisons at the orders 23, 31 and 25 with the bounds `58785 + |b_1|²`, `9694844 + |b_1|²` and
`(2494877 + 1267 |b_1|²)/12`. The formulas at the orders 23 and 31 are those of the cited notes; the one at the
order 25 follows from the estimate printed for that order with the area theorem. Here they are only compared with the
bound that follows from the disk inequality. -/
theorem later_bounds_comparison {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    (catalan 11 : ℝ) - diskWeight 11 * (1-x^12) < 58785 + x^2 ∧
    (catalan 15 : ℝ) - diskWeight 15 * (1-x^16) < 9694844 + x^2 ∧
    (x ≤ 72/100 → (2494877 + 1267*x^2)/12 < (catalan 12 : ℝ) - diskWeight 12 * (1-x^13)) ∧
    (73/100 ≤ x → (catalan 12 : ℝ) - diskWeight 12 * (1-x^13) < (2494877 + 1267*x^2)/12) := by
  have c11 : catalan 11 = 58786 := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial
      (by norm_num)]
    norm_num [Nat.factorial]
  have c12 : catalan 12 = 208012 := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial
      (by norm_num)]
    norm_num [Nat.factorial]
  have c15 : catalan 15 = 9694845 := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial
      (by norm_num)]
    norm_num [Nat.factorial]
  have hx1 : 0 < 1 - x := by linarith
  have two : ∀ n : ℕ, 2 ≤ n → 1 + x ≤ ∑ i ∈ range n, x^i := fun n hn => by
    have h := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => pow_nonneg h0 i)
      (f := fun i => x^i)
    simpa [sum_range_succ] using h
  have geom : ∀ n : ℕ, 1 - x^n = (1-x) * ∑ i ∈ range n, x^i := fun n => by
    rw [mul_comm, geom_sum_mul_neg]
  have simple : ∀ (n : ℕ) (w : ℝ), 2 ≤ n → 2 ≤ w → 1 - x^2 < w * (1-x^n) := by
    intro n w hn hw
    have h := two n hn
    rw [geom n, show 1 - x^2 = (1-x) * (1+x) by ring, mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ hx1
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := simple 12 (diskWeight 11) (by norm_num) (by simp only [diskWeight, c11]; norm_num)
    rw [c11]
    push_cast
    linarith
  · have h := simple 16 (diskWeight 15) (by norm_num) (by simp only [diskWeight, c15]; norm_num)
    rw [c15]
    push_cast
    linarith
  · intro hx
    have hsq : x^2 ≤ (72/100:ℝ)^2 := pow_le_pow_left₀ h0 hx 2
    have h13 : 0 ≤ x^13 := pow_nonneg h0 13
    simp only [diskWeight, c12]
    norm_num at hsq ⊢
    linarith
  · intro hx
    have key : (1267/12:ℝ) * (1-x^2) < (208012/4096) * (1-x^13) := by
      rw [geom 13, show (1267/12:ℝ) * (1-x^2) = (1-x) * ((1267/12) * (1+x)) by ring,
        show ∀ S : ℝ, (208012/4096) * ((1-x) * S) = (1-x) * ((208012/4096) * S) from fun S => by ring]
      refine mul_lt_mul_of_pos_left ?_ hx1
      have piece : ∀ a b : ℝ, 0 ≤ a → a ≤ x → x ≤ b →
          (1267/12) * (1+b) < (208012/4096) * ∑ i ∈ range 13, a^i →
          (1267/12) * (1+x) < (208012/4096) * ∑ i ∈ range 13, x^i := by
        intro a b ha hax hxb h
        have hg := geom_lower ha hax 13
        nlinarith
      rcases le_total x (75/100) with h | h
      · exact piece (73/100) (75/100) (by norm_num) hx h (by norm_num [sum_range_succ])
      rcases le_total x (85/100) with h' | h'
      · exact piece (75/100) (85/100) (by norm_num) h h' (by norm_num [sum_range_succ])
      · exact piece (85/100) 1 (by norm_num) h' h1.le (by norm_num [sum_range_succ])
    simp only [diskWeight, c12]
    norm_num at key ⊢
    linarith

/-! ### The earlier bounds imply the disk for small `|b_1|` -/

/-- Each of the printed earlier bounds at the orders 7, 9 and 15 implies the disk inequality when `|b_1| ≤ 1/2`. -/
theorem earlier_bounds_imply_disk (B b : ℂ) (hb : ‖b‖ ≤ 1/2) :
    (‖B‖ ≤ 3/2 + 7/2*‖b‖^2 →
      ‖B + (diskWeight 3 : ℂ)*b^4‖ ≤ (1-(1/2:ℝ)^3)*(catalan 3 : ℝ)) ∧
    (‖B‖ ≤ 7 + 7*‖b‖^2 →
      ‖B + (diskWeight 4 : ℂ)*b^5‖ ≤ (1-(1/2:ℝ)^4)*(catalan 4 : ℝ)) ∧
    (‖B‖ ≤ 4 + 9*‖b‖^2 + ‖b‖^4 →
      ‖B + (diskWeight 4 : ℂ)*b^5‖ ≤ (1-(1/2:ℝ)^4)*(catalan 4 : ℝ)) ∧
    (‖B‖ ≤ 2467/6 + 107/6*‖b‖^2 →
      ‖B + (diskWeight 7 : ℂ)*b^8‖ ≤ (1-(1/2:ℝ)^7)*(catalan 7 : ℝ)) ∧
    (‖B‖ ≤ 415 + 14*‖b‖^2 →
      ‖B + (diskWeight 7 : ℂ)*b^8‖ ≤ (1-(1/2:ℝ)^7)*(catalan 7 : ℝ)) := by
  have hx : 0 ≤ ‖b‖ := norm_nonneg _
  have hpow : ∀ k : ℕ, ‖b‖^k ≤ (1/2:ℝ)^k := fun k => pow_le_pow_left₀ hx hb k
  have tri : ∀ (m k : ℕ), ‖B + (diskWeight m : ℂ)*b^k‖ ≤ ‖B‖ + diskWeight m * (1/2:ℝ)^k := by
    intro m k
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (diskWeight_pos m), norm_pow]
    exact mul_le_mul_of_nonneg_left (hpow k) (diskWeight_pos m).le
  have c3 : catalan 3 = 5 := catalan_three
  have c4 : catalan 4 = 14 := catalan_first_values.2.2.2.2.1
  have c7 : catalan 7 = 429 := by rw [catalan_eq_centralBinom_div]; rfl
  have h2 := hpow 2
  have h4 := hpow 4
  refine ⟨fun h => (tri 3 4).trans ?_, fun h => (tri 4 5).trans ?_, fun h => (tri 4 5).trans ?_,
    fun h => (tri 7 8).trans ?_, fun h => (tri 7 8).trans ?_⟩ <;>
  · simp only [diskWeight, c3, c4, c7]
    norm_num at h2 h4 ⊢
    linarith

end Springer
