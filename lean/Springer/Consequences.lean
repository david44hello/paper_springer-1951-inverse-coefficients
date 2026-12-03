/-
Statements around the main theorems: the forms of the disk bound at order three, the position of the disk, the
range of `B_5` when `b_1 = 0`, and the comparison with bounds of earlier proofs.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.SlitFamily
public import Springer.Dilation
public import Springer.LoewnerTwins

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function Complex Metric
open scoped Topology
namespace Springer

/-- Springer's inequality `|B_3 + B_1^2 / 2| ≤ 1/2`, its form `|b_3 + b_1^2 / 2| ≤ 1/2`, and the consequence
`|B_3| ≤ 1/2 + |b_1|^2 / 2`. -/
theorem third_disk_forms {g : ℂ → ℂ} (hg : Sigma g) :
    ‖inverseCoeff g 3 + (1/2) * inverseCoeff g 1^2‖ ≤ 1/2 ∧
    ‖forwardCoeff g 3 + (1/2) * forwardCoeff g 1^2‖ ≤ 1/2 ∧
    ‖inverseCoeff g 3‖ ≤ 1/2 + ‖forwardCoeff g 1‖^2/2 := by
  have h := (disk_theorem hg 1).1
  unfold DiskBound diskWeight at h
  norm_num [catalan_one] at h
  have h1 := inverse_first_eq_neg_forward hg
  have h3 := inverseCoeff_three hg
  have a : ‖inverseCoeff g 3 + (1/2) * inverseCoeff g 1^2‖ ≤ 1/2 := by
    rw [h1, neg_sq]; exact h
  have b : ‖forwardCoeff g 3 + (1/2) * forwardCoeff g 1^2‖ ≤ 1/2 := by
    have e : forwardCoeff g 3 + (1/2) * forwardCoeff g 1^2
        = -(inverseCoeff g 3 + (1/2) * forwardCoeff g 1^2) := by rw [h3]; ring
    rw [e, norm_neg]; exact h
  refine ⟨a, b, ?_⟩
  have e : inverseCoeff g 3 = (inverseCoeff g 3 + (1/2) * forwardCoeff g 1^2) - (1/2) * forwardCoeff g 1^2 := by ring
  have t := norm_sub_le (inverseCoeff g 3 + (1/2) * forwardCoeff g 1^2) ((1/2) * forwardCoeff g 1^2)
  rw [← e, norm_mul, norm_pow] at t
  norm_num at t h
  linarith

/-- The disk of Theorem 1.3 lies in the disk of radius `C_m`, and it reaches the circle of that radius exactly when
`|b_1| = 1`. -/
theorem disk_position {g : ℂ → ℂ} (hg : Sigma g) (hb : ‖forwardCoeff g 1‖ ≤ 1) (m : ℕ) :
    ‖(diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ + (1-(1/2:ℝ)^m)*(catalan m:ℝ) ≤ (catalan m:ℝ) ∧
    (‖(diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ + (1-(1/2:ℝ)^m)*(catalan m:ℝ) = (catalan m:ℝ) ↔
      ‖forwardCoeff g 1‖ = 1) := by
  have hn : ‖(diskWeight m:ℂ)*(forwardCoeff g 1)^(m+1)‖ = diskWeight m * ‖forwardCoeff g 1‖^(m+1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (diskWeight_pos m).le]
  have hw := diskWeight_pos m
  have e : diskWeight m * ‖forwardCoeff g 1‖^(m+1) + (1-(1/2:ℝ)^m)*(catalan m:ℝ)
      = (catalan m:ℝ) - diskWeight m * (1 - ‖forwardCoeff g 1‖^(m+1)) := by
    unfold diskWeight; ring
  have hp : ‖forwardCoeff g 1‖^(m+1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  rw [hn, e]
  refine ⟨sub_le_self _ (mul_nonneg hw.le (by linarith)), ?_⟩
  constructor
  · intro h
    have h0 : diskWeight m * (1 - ‖forwardCoeff g 1‖^(m+1)) = 0 := by linarith
    have h1 := (mul_eq_zero.mp h0).resolve_left hw.ne'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (show m+1≠0 by omega)).mp (by linarith)
  · intro h; rw [h, one_pow, sub_self, mul_zero, sub_zero]

/-- For `|c| ≥ 1` the map `g (c z) / c` belongs to the class with `g`. -/
theorem Sigma.scale {g : ℂ → ℂ} (hg : Sigma g) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    Sigma (fun z => g (c*z)/c) ∧
    (∀ n, forwardCoeff (fun z => g (c*z)/c) n = forwardCoeff g n / c^(n+1)) ∧
    (∀ n, n≠0 → inverseCoeff (fun z => g (c*z)/c) n = inverseCoeff g n / c^(n+1)) := by
  have hc0 : c≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hc)
  have hmem : ∀ z∈exterior, c*z∈exterior := by
    intro z hz
    have hz1 : 1<‖z‖ := hz
    show 1<‖c*z‖
    rw [norm_mul]; nlinarith
  have hprof : profile (fun z => g (c*z)/c) = fun t => profile g (t/c) := by
    funext t
    by_cases h : t=0
    · simp [h]
    have h' : t/c≠0 := div_ne_zero h hc0
    simp only [profile, if_neg h, if_neg h']
    rw [show c*t⁻¹ = (t/c)⁻¹ by rw [inv_div, div_eq_mul_inv]]
    field_simp
  have hdisc : ∀ t∈disc, t/c∈disc := by
    intro t ht
    have ht1 : ‖t‖<1 := by simpa [disc] using ht
    have : ‖t/c‖<1 := by
      rw [norm_div, div_lt_one (lt_of_lt_of_le zero_lt_one hc)]
      exact lt_of_lt_of_le ht1 hc
    simpa [disc] using this
  have hsig : Sigma (fun z => g (c*z)/c) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have h1 : AnalyticAt ℂ (fun z => g (c*z)) z :=
        (hg.analytic _ (hmem z hz)).comp (f := fun z => c*z) (analyticAt_const.mul analyticAt_id)
      exact h1.div analyticAt_const hc0
    · intro a ha b hb h
      have h1 : g (c*a) = g (c*b) := by
        have := congrArg (fun w => w*c) h
        simpa only [div_mul_cancel₀ _ hc0] using this
      exact mul_left_cancel₀ hc0 (hg.univalent (hmem a ha) (hmem b hb) h1)
    · intro t ht
      rw [hprof]
      exact (hg.regular _ (hdisc t ht)).comp (f := fun t => t/c) (analyticAt_id.div analyticAt_const hc0)
    · rw [hprof]
      have h0 : HasDerivAt (profile g) 0 (0/c) := by
        have h := (hg.regular 0 (by simp [disc])).differentiableAt.hasDerivAt
        rw [hg.centered] at h
        rwa [zero_div]
      have h1 := h0.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).div_const c)
      simpa [Function.comp_def] using h1.deriv
  have hfwd : ∀ n, forwardCoeff (fun z => g (c*z)/c) n = forwardCoeff g n / c^(n+1) := by
    intro n
    unfold forwardCoeff
    rw [hprof, taylorCoeff_div_arg]
  refine ⟨hsig, hfwd, fun n hn => ?_⟩
  have H1 := inverse_residue hsig hn
  have H2 := inverse_residue hg hn
  have e : (fun t => profile (fun z => g (c*z)/c) t^n) = fun t => (fun s => profile g s^n) (t/c) := by
    funext t; rw [hprof]
  rw [e, taylorCoeff_div_arg (fun s => profile g s^n)] at H1
  have hnc : (n:ℂ)≠0 := by exact_mod_cast hn
  apply mul_left_cancel₀ hnc
  rw [H1, mul_div_assoc', H2, neg_div]

/-- The classical Grunsky inequality `|b_5 + b_2^2| ≤ 1/3` and the bound `|b_2| ≤ 2/3`, both taken here as
arguments, give `|B_5| ≤ 7/9` when `b_1 = 0`. -/
theorem fifth_bound_of_classical {g : ℂ → ℂ} (hg : Sigma g) (h1 : forwardCoeff g 1 = 0)
    (hgr : ‖forwardCoeff g 5 + forwardCoeff g 2^2‖ ≤ 1/3) (h2 : ‖forwardCoeff g 2‖ ≤ 2/3) :
    ‖inverseCoeff g 5‖ ≤ 7/9 := by
  rw [inverseCoeff_five_of_first_zero hg h1, norm_neg]
  have e : forwardCoeff g 5 + 2 * forwardCoeff g 2^2
      = (forwardCoeff g 5 + forwardCoeff g 2^2) + forwardCoeff g 2^2 := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow]
  nlinarith [norm_nonneg (forwardCoeff g 2)]

private theorem three_slit_facts :
    Sigma (slitFamily 3) ∧ forwardCoeff (slitFamily 3) 1 = 0 ∧ inverseCoeff (slitFamily 3) 5 = -(7/9) := by
  have hs := slitFamily_sigma (q := 3) (by omega)
  have h5 : inverseCoeff (slitFamily 3) 5 = -(7/9) := by
    rw [slitFamily_inverseCoeff (by omega : 2≤3) (by decide : 5≠0), if_pos (by decide : 3 ∣ 5+1)]
    norm_num [realBinom, Finset.prod_range_succ, Nat.factorial]
  have h1 : forwardCoeff (slitFamily 3) 1 = 0 := by
    have h := slitFamily_inverseCoeff (q := 3) (by omega) (by decide : 1≠0)
    rw [if_neg (by decide : ¬3 ∣ 1+1), inverse_first_eq_neg_forward hs] at h
    exact neg_eq_zero.mp h
  exact ⟨hs, h1, h5⟩

/-- Every point of the closed disk of radius `7/9` is the value of `B_5` for a map of the class with `b_1 = 0`. -/
theorem fifth_range_attained {w : ℂ} (hw : ‖w‖ ≤ 7/9) :
    ∃ g : ℂ → ℂ, Sigma g ∧ forwardCoeff g 1 = 0 ∧ inverseCoeff g 5 = w := by
  obtain ⟨hs, h1, h5⟩ := three_slit_facts
  by_cases h0 : w=0
  · have hb : ‖(0:ℂ)‖ ≤ 1 := by simp
    have hid := slit_sigma hb
    refine ⟨slitMap 0, hid, ?_, ?_⟩
    · have h := slit_inverse_odd hb 0
      rw [show 2*0+1 = 1 by omega, inverse_first_eq_neg_forward hid] at h
      simpa using h
    · have h := slit_inverse_odd hb 2
      rw [show 2*2+1 = 5 by omega] at h
      simpa [h0] using h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(7/9)/w) (n:=6) (by omega)
  have hcn : 1 ≤ ‖c‖ := by
    have h6 : 1 ≤ ‖c‖^6 := by
      rw [← norm_pow, hc, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr h0), one_mul]
      norm_num
      exact hw
    by_contra h
    have : ‖c‖^6 < 1 := pow_lt_one₀ (norm_nonneg c) (not_le.mp h) (by omega)
    linarith
  obtain ⟨hsig, hfwd, hinv⟩ := Sigma.scale hs hcn
  refine ⟨_, hsig, by rw [hfwd, h1, zero_div], ?_⟩
  rw [hinv 5 (by omega), h5, show 5+1 = 6 by omega, hc]
  field_simp

/-- With the two classical bounds taken as arguments for every map of the class with `b_1 = 0`, the range of `B_5`
over these maps is exactly the closed disk of radius `7/9`. -/
theorem fifth_range (hgr : ∀ g : ℂ → ℂ, Sigma g → forwardCoeff g 1 = 0 →
      ‖forwardCoeff g 5 + forwardCoeff g 2^2‖ ≤ 1/3 ∧ ‖forwardCoeff g 2‖ ≤ 2/3) :
    {w : ℂ | ∃ g : ℂ → ℂ, Sigma g ∧ forwardCoeff g 1 = 0 ∧ inverseCoeff g 5 = w} = closedBall 0 (7/9) := by
  ext w
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    exact fifth_bound_of_classical hg h1 (hgr g hg h1).1 (hgr g hg h1).2
  · exact fifth_range_attained

/-- Bounds of earlier proofs, as printed for the orders 5, 7, 9 and 15, are smaller than the bound
`C_m - 2^(-m) C_m (1 - |b_1|^(m+1))` for every `x = |b_1| < 1`. -/
theorem earlier_bounds_smaller {x : ℝ} (h0 : 0≤x) (h1 : x<1) :
    1 + x^2 < (catalan 2 : ℝ) - diskWeight 2 * (1-x^3) ∧
    3/2 + 7/2*x^2 < (catalan 3 : ℝ) - diskWeight 3 * (1-x^4) ∧
    7 + 7*x^2 < (catalan 4 : ℝ) - diskWeight 4 * (1-x^5) ∧
    4 + 9*x^2 + x^4 < (catalan 4 : ℝ) - diskWeight 4 * (1-x^5) ∧
    2467/6 + 107/6*x^2 < (catalan 7 : ℝ) - diskWeight 7 * (1-x^8) ∧
    415 + 14*x^2 < (catalan 7 : ℝ) - diskWeight 7 * (1-x^8) ∧
    2467/6 + 107/6*x^2 < 415 + 14*x^2 := by
  have c2 : catalan 2 = 2 := catalan_two
  have c3 : catalan 3 = 5 := catalan_three
  have c4 : catalan 4 = 14 := by
    have h := succ_mul_catalan_eq_centralBinom 4
    have : Nat.centralBinom 4 = 70 := by decide
    omega
  have c7 : catalan 7 = 429 := by
    have h := succ_mul_catalan_eq_centralBinom 7
    have : Nat.centralBinom 7 = 3432 := by decide
    omega
  have y1 : 0 < 1-x := by linarith
  have x2 : x^2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have hx2 : 0 ≤ x^2 := sq_nonneg x
  have hx3 : x^3 ≤ 1 := pow_le_one₀ h0 h1.le
  have hx4 : x^4 ≤ 1 := pow_le_one₀ h0 h1.le
  have hx6 : x^6 ≤ 1 := pow_le_one₀ h0 h1.le
  unfold diskWeight
  rw [c2, c3, c4, c7]
  push_cast
  have ren : 415 + 14*x^2 < 429 - (1/2)^7*429*(1-x^8) := by
    have e : 429 - (1/2)^7*429*(1-x^8) - (415 + 14*x^2) = (1-x^2)*(14 - (429/128)*(1+x^2+x^4+x^6)) := by ring
    have : 0 < (1-x^2)*(14 - (429/128)*(1+x^2+x^4+x^6)) := mul_pos (by linarith) (by linarith)
    linarith
  have sch : 2467/6 + 107/6*x^2 < 415 + 14*x^2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, lt_trans sch ren, ren, sch⟩
  · have : 0 < (1-x)*(1+x-x^2) := mul_pos y1 (by nlinarith)
    nlinarith
  · have e : 5 - (1/2)^3*5*(1-x^4) - (3/2 + 7/2*x^2) = (1-x^2)*(7/2 - (5/8)*(1+x^2)) := by ring
    have : 0 < (1-x^2)*(7/2 - (5/8)*(1+x^2)) := mul_pos (by linarith) (by linarith)
    linarith
  · have e : 14 - (1/2)^4*14*(1-x^5) - (7 + 7*x^2) = (1-x)*(49/8 + 49/8*x - (7/8)*(x^2+x^3+x^4)) := by ring
    have : 0 < (1-x)*(49/8 + 49/8*x - (7/8)*(x^2+x^3+x^4)) := by
      apply mul_pos y1
      have hx4' : x^4 ≤ x^2 := pow_le_pow_of_le_one h0 h1.le (by omega)
      have hx3' : x^3 ≤ x^2 := pow_le_pow_of_le_one h0 h1.le (by omega)
      nlinarith
    linarith
  · have e : 14 - (1/2)^4*14*(1-x^5) - (4 + 9*x^2 + x^4)
        = (1-x)*(73/8 + 73/8*x + (-(7/8))*x^2 + (-(7/8))*x^3 + (-(7/8))*x^4) + (x^2 - x^4) := by ring
    have hx4' : x^4 ≤ x^2 := pow_le_pow_of_le_one h0 h1.le (by omega)
    have hx3' : x^3 ≤ x^2 := pow_le_pow_of_le_one h0 h1.le (by omega)
    have : 0 < (1-x)*(73/8 + 73/8*x + (-(7/8))*x^2 + (-(7/8))*x^3 + (-(7/8))*x^4) :=
      mul_pos y1 (by nlinarith)
    linarith

/-- At order five the earlier bound `1 + |b_1|^2` implies the disk bound when `|b_1| ≤ (√5 - 1) / 2`. -/
theorem fifth_disk_of_earlier {B b : ℂ} (hB : ‖B‖ ≤ 1 + ‖b‖^2) (hb : ‖b‖ ≤ (Real.sqrt 5 - 1)/2) :
    ‖B + (diskWeight 2 : ℂ)*b^3‖ ≤ (1-(1/2:ℝ)^2)*(catalan 2 : ℝ) := by
  have hw : diskWeight 2 = 1/2 := by unfold diskWeight; rw [catalan_two]; norm_num
  rw [hw, catalan_two]
  have s5 : Real.sqrt 5^2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hn := norm_nonneg b
  have hq : ‖b‖^2 + ‖b‖ - 1 ≤ 0 := by
    have h2 : 2*‖b‖ + 1 ≤ Real.sqrt 5 := by linarith
    nlinarith [mul_le_mul h2 h2 (by linarith : 0 ≤ 2*‖b‖+1) s0]
  have t := norm_add_le B (((1/2 : ℝ) : ℂ)*b^3)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at t
  have : (‖b‖+1)*(‖b‖^2+‖b‖-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hq
  push_cast at t ⊢
  nlinarith

end Springer
