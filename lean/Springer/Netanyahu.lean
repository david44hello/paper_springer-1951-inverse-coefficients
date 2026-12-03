/-
The theorem of Bazilevich and Netanyahu: among the maps of the class with p-fold symmetry, the map
`z (1 + z^(-p))^(2/p)` maximizes the modulus of every inverse coefficient. The proof applies the Loewner
representation to the p-th power transform and compares coefficients with an explicit chain.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.PowerFlow
public import Springer.ConformalAssembly
public import Springer.SlitFamily
public import Springer.Dilation
public import Springer.FlowDiskBounds
public import Springer.PrintedRemarks

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory Complex Metric Finset
open scoped Real NNReal Topology
namespace Springer

/-! ### Two facts about powers -/

private theorem inv_pow_cpow (p : ℕ) :
    ∀ᶠ w in 𝓝 (1:ℂ), ∀ b : ℂ, ((w^p)⁻¹)^b = w^(-(p:ℂ)*b) := by
  have harg : ContinuousAt (fun w : ℂ => -((p:ℝ) * arg w)) 1 :=
    (continuousAt_const.mul (continuousAt_arg (by simp))).neg
  have h0 : (fun w : ℂ => -((p:ℝ) * arg w)) 1 = 0 := by simp
  have hlow : ∀ᶠ w in 𝓝 (1:ℂ), -π < -((p:ℝ) * arg w) :=
    harg.eventually (lt_mem_nhds (by rw [h0]; linarith [Real.pi_pos]))
  have hhigh : ∀ᶠ w in 𝓝 (1:ℂ), -((p:ℝ) * arg w) < π :=
    harg.eventually (gt_mem_nhds (by rw [h0]; exact Real.pi_pos))
  filter_upwards [hlow, hhigh, eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with w h1 h2 hw b
  have e : (w^p)⁻¹ = exp (-(p:ℂ) * log w) := by
    rw [neg_mul, exp_neg, exp_nat_mul, exp_log hw]
  have him : (-(p:ℂ) * log w).im = -((p:ℝ) * arg w) := by simp [log_im]
  have hl : log ((w^p)⁻¹) = -(p:ℂ) * log w := by
    rw [e, log_exp (by rw [him]; exact h1) (by rw [him]; exact h2.le)]
  have hne : (w^p)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  rw [cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hw, hl]
  congr 1
  ring

/-- Coefficients of `F(t^p)`. -/
theorem taylorCoeff_comp_pow {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {p : ℕ} (hp : p ≠ 0) (N : ℕ) :
    taylorCoeff (fun t => F (t^p)) N = if p ∣ N then taylorCoeff F (N/p) else 0 := by
  have hE : AnalyticAt ℂ (fun x : ℂ => x^(p-1)) 0 := analyticAt_id.pow (p-1)
  have h := taylorCoeff_mul_comp hE N (F := F) (H := fun _ => 1) hF analyticAt_const
  have e : (fun x : ℂ => (1:ℂ) * F (x * x^(p-1))) = fun t => F (t^p) := by
    funext x
    rw [one_mul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
  rw [e] at h
  rw [h]
  have term (k : ℕ) (hk : k ∈ range (N+1)) :
      taylorCoeff F k * taylorCoeff (fun x : ℂ => (1:ℂ) * (x^(p-1))^k) (N-k) =
        if N = p*k then taylorCoeff F k else 0 := by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e' : (fun x : ℂ => (1:ℂ) * (x^(p-1))^k) = fun x => x^((p-1)*k) := by
      funext x; rw [one_mul, pow_mul]
    have hpk : (p-1)*k + k = p*k := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    rw [e', taylorCoeff_pow]
    by_cases hc : N = p*k
    · rw [if_pos hc, if_pos (by omega), mul_one]
    · rw [if_neg hc, if_neg (by omega), mul_zero]
  rw [sum_congr rfl term]
  by_cases hd : p ∣ N
  · rw [if_pos hd]
    have hpos : 0 < p := Nat.pos_of_ne_zero hp
    have hN : N = p*(N/p) := (Nat.mul_div_cancel' hd).symm
    rw [sum_eq_single (N/p)]
    · rw [if_pos hN]
    · intro k _ hk
      rw [if_neg]
      intro hc
      exact hk (by rw [hc, Nat.mul_div_cancel_left k hpos])
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self N p))) hmem
  · rw [if_neg hd]
    exact sum_eq_zero fun k _ => if_neg fun hc => hd ⟨k, hc⟩

/-! ### The explicit chain -/

private def slitRoot (q : ℝ) (x : ℂ) : ℂ := (1 - 4*(q:ℂ)*x/(1+x)^2) ^ ((1:ℂ)/2)

private def slitQuot (q : ℝ) (x : ℂ) : ℂ := (2/((1 + slitRoot q x)*(1+x)))^2

private structure SlitFacts (q : ℝ) (x : ℂ) : Prop where
  one_add : 1 + x ≠ 0
  radicand : 1 - 4*(q:ℂ)*x/(1+x)^2 ∈ slitPlane
  square : slitRoot q x ^ 2 = 1 - 4*(q:ℂ)*x/(1+x)^2
  re_nonneg : 0 ≤ (slitRoot q x).re
  near_one : ‖slitRoot q x - 1‖ ≤ 1/14
  one_add_root : 1 + slitRoot q x ≠ 0
  quot_near : ‖slitQuot q x - 1‖ ≤ 1/4

private theorem slit_facts {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {x : ℂ} (hx : ‖x‖ ≤ 1/64) : SlitFacts q x := by
  have h1x : 63/64 ≤ ‖1+x‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-x)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have h1 : 1 + x ≠ 0 := norm_pos_iff.mp (by linarith)
  set y : ℂ := 4*(q:ℂ)*x/(1+x)^2 with hy
  have hyn : ‖y‖ ≤ 1/14 := by
    have hq' : ‖(q:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq.1]; exact hq.2
    have hnum : ‖4*(q:ℂ)*x‖ ≤ 1/16 := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat]
      calc 4 * ‖(q:ℂ)‖ * ‖x‖ ≤ 4 * 1 * (1/64) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num)) hx (norm_nonneg _) (by norm_num)
        _ = 1/16 := by norm_num
    have hden : (63/64:ℝ)^2 ≤ ‖(1+x)^2‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (by norm_num) h1x 2
    rw [hy, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
    nlinarith
  have hrad : 1 - y ∈ slitPlane := by
    have h : 1 + (-y) ∈ slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith)
    rwa [← sub_eq_add_neg] at h
  set s := slitRoot q x with hs
  have hsq : s^2 = 1 - y := by
    rw [hs, slitRoot, ← hy, show (1:ℂ)/2 = ((2:ℕ):ℂ)⁻¹ by norm_num, Complex.cpow_nat_inv_pow _ two_ne_zero]
  have hre : 0 ≤ s.re := by
    have hne : 1 - y ≠ 0 := slitPlane_ne_zero hrad
    rw [hs, slitRoot, ← hy, cpow_def_of_ne_zero hne, exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have e : (log (1-y) * (1/2)).im = arg (1-y) / 2 := by
      rw [show (1:ℂ)/2 = (((1:ℝ)/2 : ℝ) : ℂ) by push_cast; ring, mul_comm, im_ofReal_mul, log_im]
      ring
    rw [e]
    constructor
    · linarith [neg_pi_lt_arg (1-y)]
    · linarith [arg_le_pi (1-y)]
  have hs1 : 1 ≤ ‖1+s‖ := by
    have h := Complex.re_le_norm (1+s)
    rw [add_re, one_re] at h
    linarith
  have hnear : ‖s - 1‖ ≤ 1/14 := by
    have e : (s-1)*(1+s) = -y := by linear_combination hsq
    have h := congrArg norm e
    rw [norm_mul, norm_neg] at h
    calc ‖s-1‖ = ‖s-1‖*1 := (mul_one _).symm
      _ ≤ ‖s-1‖*‖1+s‖ := mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)
      _ = ‖y‖ := h
      _ ≤ 1/14 := hyn
  have h1s : 1 + s ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h1, hrad, hsq, hre, hnear, h1s, ?_⟩
  set w : ℂ := (1+s)*(1+x)/2 with hw
  have hw1 : ‖w - 1‖ ≤ 1/18 := by
    have e : w - 1 = (s-1)/2 + x + (s-1)/2*x := by rw [hw]; ring
    have ha : ‖(s-1)/2‖ ≤ 1/28 := by
      rw [norm_div, RCLike.norm_ofNat]; linarith
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul]
    have := mul_le_mul ha hx (norm_nonneg _) (by norm_num)
    linarith
  have hwl : 17/18 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1:ℂ) w
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hwu : ‖1 + w‖ ≤ 37/18 := by
    have e : 1 + w = 2 + (w-1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_ofNat]
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq' : slitQuot q x = (w⁻¹)^2 := by
    rw [slitQuot, ← hs, hw, inv_div]
  have e : (w⁻¹)^2 - 1 = (1-w)*(1+w)/w^2 := by
    field_simp
    ring
  rw [hq', e, norm_div, norm_mul, norm_pow, norm_sub_rev, div_le_iff₀ (pow_pos (by linarith) 2)]
  have hp := mul_le_mul hw1 hwu (norm_nonneg _) (by norm_num)
  have hs2 : (17/18:ℝ)^2 ≤ ‖w‖^2 := pow_le_pow_left₀ (by norm_num) hwl 2
  nlinarith

private theorem slitRoot_zero_arg (q : ℝ) : slitRoot q 0 = 1 := by simp [slitRoot]

private theorem slitQuot_zero_arg (q : ℝ) : slitQuot q 0 = 1 := by
  rw [slitQuot, slitRoot_zero_arg]; norm_num

private theorem slitQuot_zero_time (x : ℂ) : slitQuot 0 x = ((1+x)^2)⁻¹ := by
  have h : slitRoot 0 x = 1 := by simp [slitRoot]
  rw [slitQuot, h, show (1:ℂ)+1 = 2 by norm_num, div_mul_cancel_left₀ two_ne_zero, inv_pow]

private theorem slitQuot_one_time {x : ℂ} (hx : ‖x‖ ≤ 1/64) : slitQuot 1 x = 1 := by
  have F := slit_facts (q := 1) ⟨zero_le_one, le_rfl⟩ hx
  have h1 := F.one_add
  set t : ℂ := (1-x)/(1+x) with ht
  have htsq : t^2 = slitRoot 1 x ^ 2 := by
    rw [F.square, ht]
    push_cast
    field_simp
    ring
  have htre : 0 < t.re := by
    have hden : 63/64 ≤ ‖1+x‖ := by
      have h := norm_sub_norm_le (1:ℂ) (-x)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      linarith
    have e : t - 1 = -(2*x)/(1+x) := by rw [ht]; field_simp; ring
    have hn : ‖t - 1‖ < 1 := by
      rw [e, norm_div, norm_neg, norm_mul, RCLike.norm_ofNat, div_lt_one (by linarith)]
      linarith
    have h := Complex.abs_re_le_norm (t-1)
    rw [sub_re, one_re] at h
    have := (abs_le.mp h).1
    linarith
  have hst : slitRoot 1 x = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq.symm with h | h
    · exact h
    · have hre := F.re_nonneg
      rw [h, neg_re] at hre
      linarith
  rw [slitQuot, hst, ht]
  have e : (1 + (1-x)/(1+x))*(1+x) = 2 := by field_simp; ring
  rw [e, div_self two_ne_zero, one_pow]

private theorem slitRoot_analytic {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {x : ℂ} (hx : ‖x‖ ≤ 1/64) :
    AnalyticAt ℂ (slitRoot q) x := by
  have F := slit_facts hq hx
  have h1 : AnalyticAt ℂ (fun y : ℂ => 1+y) x := analyticAt_const.add analyticAt_id
  have h2 : AnalyticAt ℂ (fun y : ℂ => 1 - 4*(q:ℂ)*y/(1+y)^2) x :=
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div (h1.pow 2) (pow_ne_zero _ F.one_add))
  exact h2.cpow analyticAt_const F.radicand

private theorem slitQuot_analytic {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {x : ℂ} (hx : ‖x‖ ≤ 1/64) :
    AnalyticAt ℂ (slitQuot q) x := by
  have F := slit_facts hq hx
  have h1 : AnalyticAt ℂ (fun y : ℂ => 1+y) x := analyticAt_const.add analyticAt_id
  have h2 : AnalyticAt ℂ (fun y => (1 + slitRoot q y)*(1+y)) x :=
    (analyticAt_const.add (slitRoot_analytic hq hx)).mul h1
  exact (analyticAt_const.div h2 (mul_ne_zero F.one_add_root F.one_add)).pow 2

private theorem exp_neg_mem {l : ℝ} (hl : 0 ≤ l) : Real.exp (-l) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private theorem slit_deriv {l : ℝ} (hl : 0 ≤ l) {x : ℂ} (hx : ‖x‖ ≤ 1/64) :
    HasDerivAt (fun s => slitQuot (Real.exp (-s)) x)
      (-(slitQuot (Real.exp (-l)) x * ((1 - slitRoot (Real.exp (-l)) x) / slitRoot (Real.exp (-l)) x))) l := by
  have F := slit_facts (exp_neg_mem hl) hx
  set q := Real.exp (-l) with hq
  set s := slitRoot q x with hs
  set y : ℂ := 4*(q:ℂ)*x/(1+x)^2 with hy
  have hs0 : s ≠ 0 := by
    intro h
    have := F.near_one
    rw [← hs, h] at this
    norm_num at this
  have hqd : HasDerivAt (fun u : ℝ => (Real.exp (-u) : ℂ)) (-(q:ℂ)) l := by
    have h := ((hasDerivAt_id l).neg.exp).ofReal_comp
    simpa [hq] using h
  have hrd : HasDerivAt (fun u : ℝ => 1 - 4*(Real.exp (-u) : ℂ)*x/(1+x)^2) y l := by
    have h := (((hqd.const_mul (4:ℂ)).mul_const x).div_const ((1+x)^2)).const_sub 1
    refine h.congr_deriv ?_
    rw [hy]; ring
  have hsd : HasDerivAt (fun u : ℝ => slitRoot (Real.exp (-u)) x) (y/(2*s)) l := by
    have hp : HasDerivAt (fun w : ℂ => w^((1:ℂ)/2)) ((1/2) * (1-y)^((1:ℂ)/2 - 1)) (1-y) := by
      have h := (hasDerivAt_id (1-y)).cpow_const (c := (1:ℂ)/2) F.radicand
      simpa using h
    have h := hp.comp_of_eq l hrd (by rw [hy, hq])
    refine h.congr_deriv ?_
    have hne : 1 - y ≠ 0 := slitPlane_ne_zero F.radicand
    have e : (1-y)^((1:ℂ)/2 - 1) = s⁻¹ := by
      have hsy : (1-y)^((1:ℂ)/2) = s := by rw [hs, slitRoot, hy]
      rw [cpow_sub _ _ hne, cpow_one, hsy, ← F.square, ← hs]
      field_simp
    rw [e]
    field_simp
  have h1s : 1 + s ≠ 0 := F.one_add_root
  have h1x : 1 + x ≠ 0 := F.one_add
  have hden : HasDerivAt (fun u : ℝ => (1 + slitRoot (Real.exp (-u)) x)*(1+x)) (y/(2*s)*(1+x)) l :=
    (hsd.const_add 1).mul_const (1+x)
  have hd0 : (1 + slitRoot (Real.exp (-l)) x)*(1+x) ≠ 0 := mul_ne_zero h1s h1x
  have h := ((hasDerivAt_const l (2:ℂ)).div hden hd0).pow 2
  refine h.congr_deriv ?_
  have hys : y = (1-s)*(1+s) := by
    have := F.square
    rw [← hs, ← hy] at this
    linear_combination this
  simp only [Pi.div_apply, slitQuot, ← hq, ← hs, hys]
  push_cast
  field_simp
  ring

/-- The explicit chain: all its representing measures are concentrated at `1`. -/
private theorem slit_powerFlow {L : ℝ} (hL : 0 ≤ L) :
    PowerFlow L (1/64) (fun l => slitQuot (Real.exp (-l))) (fun _ => Measure.dirac 1) := by
  have hball {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (1/64)) : ‖x‖ ≤ 1/64 := mem_closedBall_zero_iff.mp hx
  have hsph {x : ℂ} (hx : x ∈ sphere (0:ℂ) (1/64)) : ‖x‖ ≤ 1/64 := (mem_sphere_zero_iff_norm.mp hx).le
  have hlip (x : ℂ) (hx : x ∈ sphere (0:ℂ) (1/64)) :
      LipschitzOnWith 1 (fun l => slitQuot (Real.exp (-l)) x) (Icc 0 L) := by
    apply (convex_Icc (0:ℝ) L).lipschitzOnWith_of_nnnorm_deriv_le
      (fun l hl => (slit_deriv hl.1 (hsph hx)).differentiableAt)
    intro l hl
    have F := slit_facts (exp_neg_mem hl.1) (hsph hx)
    rw [(slit_deriv hl.1 (hsph hx)).deriv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, norm_neg,
      norm_mul, norm_div]
    set s := slitRoot (Real.exp (-l)) x
    have h1 : ‖slitQuot (Real.exp (-l)) x‖ ≤ 5/4 := by
      have h := norm_sub_norm_le (slitQuot (Real.exp (-l)) x) 1
      rw [norm_one] at h
      linarith [F.quot_near]
    have h2 : ‖1 - s‖ ≤ 1/14 := by rw [norm_sub_rev]; exact F.near_one
    have h3 : 13/14 ≤ ‖s‖ := by
      have h := norm_sub_norm_le (1:ℂ) s
      rw [norm_one] at h
      linarith
    have h4 : ‖1-s‖/‖s‖ ≤ 1/13 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc _ ≤ (5/4:ℝ) * (1/13) := mul_le_mul h1 h4 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  refine
    { radius_pos := by norm_num
      radius_le := by norm_num
      length := hL
      prob := fun _ => inferInstance
      weak := fun _ => measurable_const
      analytic := fun l hl x hx => slitQuot_analytic (exp_neg_mem hl.1) (hball hx)
      near := fun l hl x hx => (slit_facts (exp_neg_mem hl.1) (hball hx)).quot_near
      center := fun _ _ => slitQuot_zero_arg _
      initial := fun x hx => by
        simp only [neg_zero, Real.exp_zero]; exact slitQuot_one_time (hball hx)
      cont := ?_
      path_ac := fun x hx => LipschitzOnWith.absolutelyContinuousOnInterval
        (by rw [uIcc_of_le hL]; exact hlip x hx)
      path_deriv := ?_ }
  · apply continuousOn_prod_of_continuousOn_lipschitzOnWith (fun y : ℝ × ℂ => slitQuot (Real.exp (-y.1)) y.2) 1
    · intro l hl x hx
      exact (slitQuot_analytic (exp_neg_mem hl.1) (hsph hx)).continuousAt.continuousWithinAt
    · exact hlip
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    refine (slit_deriv hl.1 (hsph hx)).congr_deriv ?_
    have F := slit_facts (exp_neg_mem hl.1) (hsph hx)
    set q := Real.exp (-l)
    set s := slitRoot q x with hs
    have h1s : 1 + s ≠ 0 := F.one_add_root
    have h1x : 1 + x ≠ 0 := F.one_add
    have hs0 : s ≠ 0 := by
      intro h
      have := F.near_one
      rw [← hs, h] at this
      norm_num at this
    have hv : (q:ℂ) * x * slitQuot q x = (1-s)/(1+s) := by
      have e : 4*(q:ℂ)*x/(1+x)^2 = (1-s)*(1+s) := by
        have := F.square
        rw [← hs] at this
        linear_combination this
      have e' : 4*(q:ℂ)*x = (1-s)*(1+s)*(1+x)^2 := by
        rw [← e, div_mul_cancel₀ _ (pow_ne_zero _ h1x)]
      rw [slitQuot, ← hs]
      field_simp
      linear_combination e'
    have hvel : velocityTransform (Measure.dirac (1:Circle)) ((1-s)/(1+s)) = (1+s)/(2*s) := by
      rw [velocityTransform, integral_dirac, Circle.coe_one]
      have e : 1 - 1*((1-s)/(1+s)) = 2*s/(1+s) := by
        field_simp
        ring
      rw [e, one_div_div]
    rw [hv, hvel]
    field_simp

/-- At every time the coefficients of the explicit chain are at most those of `(1 + x)^(2 (n - a))`. -/
private theorem slit_coeff_le {a : ℝ} (ha : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ‖powerCoeff (fun l => slitQuot (Real.exp (-l))) a n L‖ ≤
      ‖taylorCoeff (fun x => slitQuot 0 x ^ ((a:ℂ) - n)) n‖ := by
  set c : ℂ := (a:ℂ) - n with hc
  set clip : ℝ → ℝ := fun q => max 0 (min q 1) with hclip
  have hclip_mem (q : ℝ) : clip q ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclip_eq (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : clip q = q := by
    simp only [hclip]; rw [min_eq_left hq.2, max_eq_right hq.1]
  set Φ : ℝ → ℂ := fun q => ∫ θ, contourWeight (1/64) n θ * slitQuot (clip q) (circleMap 0 (1/64) θ) ^ c
    ∂angleMeasure with hΦ
  have hr : (0:ℝ) < 1/64 := by norm_num
  have hsph (θ : ℝ) : ‖circleMap 0 (1/64) θ‖ ≤ 1/64 :=
    (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hr.le θ)).le
  have hslit {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {x : ℂ} (hx : ‖x‖ ≤ 1/64) : slitQuot q x ∈ slitPlane := by
    have h : 1 + (slitQuot q x - 1) ∈ slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one ((slit_facts hq hx).quot_near.trans_lt (by norm_num))
    simpa using h
  have hcont : Continuous Φ := by
    have hq : Continuous (fun y : ℝ × ℝ => slitQuot (clip y.1) (circleMap 0 (1/64) y.2)) := by
      have hx : Continuous (fun y : ℝ × ℝ => circleMap 0 (1/64) y.2) :=
        (continuous_circleMap _ _).comp continuous_snd
      have hcq : Continuous (fun y : ℝ × ℝ => ((clip y.1 : ℝ) : ℂ)) := by simp only [hclip]; fun_prop
      have h1x : Continuous (fun y : ℝ × ℝ => 1 + circleMap 0 (1/64) y.2) := continuous_const.add hx
      have hrad : Continuous (fun y : ℝ × ℝ => 1 - 4*((clip y.1 : ℝ) : ℂ)*circleMap 0 (1/64) y.2 /
          (1 + circleMap 0 (1/64) y.2)^2) :=
        continuous_const.sub (((continuous_const.mul hcq).mul hx).div (h1x.pow 2)
          fun y => pow_ne_zero _ (slit_facts (hclip_mem y.1) (hsph y.2)).one_add)
      have hroot : Continuous (fun y : ℝ × ℝ => slitRoot (clip y.1) (circleMap 0 (1/64) y.2)) :=
        hrad.cpow continuous_const fun y => (slit_facts (hclip_mem y.1) (hsph y.2)).radicand
      exact (continuous_const.div ((continuous_const.add hroot).mul h1x) fun y =>
        mul_ne_zero (slit_facts (hclip_mem y.1) (hsph y.2)).one_add_root
          (slit_facts (hclip_mem y.1) (hsph y.2)).one_add).pow 2
    simp only [hΦ]
    unfold angleMeasure
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.mul
    · exact (contourWeight_continuous hr n).comp continuous_snd
    · exact hq.cpow continuous_const fun y => hslit (hclip_mem y.1) (hsph y.2)
  have hval (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : taylorCoeff (fun x => slitQuot q x ^ c) n = Φ q := by
    have han : AnalyticOnNhd ℂ (fun x => slitQuot q x ^ c) (closedBall 0 (1/64)) := fun x hx =>
      (slitQuot_analytic hq (mem_closedBall_zero_iff.mp hx)).cpow analyticAt_const
        (hslit hq (mem_closedBall_zero_iff.mp hx))
    rw [taylorCoeff_contour hr (han.differentiableOn.diffContOnCl_ball Subset.rfl) n]
    simp only [hΦ, hclip_eq q hq]
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlim : Tendsto (fun T : ℝ => ‖Φ (Real.exp (-T))‖) atTop (𝓝 ‖Φ 0‖) :=
    (hcont.tendsto 0).norm.comp Real.tendsto_exp_neg_atTop_nhds_zero
  rw [hval 0 h0]
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop L] with T hT
  have hT0 : 0 ≤ T := hL.trans hT
  have h := (slit_powerFlow hT0).dirac_mono ha hn hL hT le_rfl
  refine h.trans_eq ?_
  rw [powerCoeff, ← hc, hval _ (exp_neg_mem hT0)]

/-! ### From a Loewner chain to the normalized quotients -/

private theorem powerFlow_of_loewner {ψ : ℂ → ℂ} {ρ : ℝ} {p φ : ℝ → ℂ → ℂ}
    (h : NormalizedLoewnerData ψ ρ p φ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ ν : ℝ → Measure Circle,
      PowerFlow (Real.log (1/ρ)) (ρ/8) (fun l x => (Real.exp l : ℂ) * dslope (φ l) 0 x) ν := by
  set L := Real.log (1/ρ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  obtain ⟨μ, N, _, hnull, hprob, _, hrep, hweak⟩ :=
    herglotz_measurable_probabilities (volume.restrict (Icc 0 L)) h.p_meas h.p_good
  letI : ∀ l, IsProbabilityMeasure (μ l) := hprob
  set f : ℝ → ℂ → ℂ := fun l x => (Real.exp l : ℂ) * dslope (φ l) 0 x with hf
  have hr8 : ρ/8 ≤ 1/8 := by linarith
  have hdisc {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (ρ/8)) : x ∈ disc := by
    rw [disc, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)
  have h0disc : (0:ℂ) ∈ disc := by simp [disc]
  have hdsl (l : ℝ) (hl : l ∈ Icc 0 L) : AnalyticOnNhd ℂ (dslope (φ l) 0) disc :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0disc)).mpr
      (h.analytic l hl).differentiableOn).analyticOnNhd isOpen_ball
  have hd0 (l : ℝ) (hl : l ∈ Icc 0 L) : dslope (φ l) 0 0 = (Real.exp (-l) : ℂ) := by
    rw [dslope_same, (h.at_origin l hl).deriv]
  have hexp (l : ℝ) : (Real.exp l : ℂ) * (Real.exp (-l) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hexple (l : ℝ) (hl : l ∈ Icc 0 L) : Real.exp l ≤ 1/ρ := by
    have h1 := Real.exp_le_exp.mpr hl.2
    rwa [hL, Real.exp_log (by positivity)] at h1
  have hnear (l : ℝ) (hl : l ∈ Icc 0 L) (x : ℂ) (hx : x ∈ closedBall (0:ℂ) (ρ/8)) :
      ‖f l x - 1‖ ≤ 1/4 := by
    have hmaps : MapsTo (φ l) (ball 0 1) (closedBall (φ l 0) 1) := by
      rw [h.fixed_zero l hl]
      exact (h.maps l hl).mono_right ball_subset_closedBall
    have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ‖dslope (φ l) 0 z‖ ≤ 1 := by
      simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (h.analytic l hl).differentiableOn hmaps hz
    set G : ℂ → ℂ := fun z => dslope (φ l) 0 z - (Real.exp (-l) : ℂ) with hG
    have hG0 : G 0 = 0 := by simp only [hG]; rw [hd0 l hl, sub_self]
    have hGd : DifferentiableOn ℂ G (ball 0 1) :=
      (hdsl l hl).differentiableOn.sub (differentiableOn_const _)
    have he : ‖(Real.exp (-l) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (exp_neg_mem hl.1).2
    have hGm : MapsTo G (ball 0 1) (closedBall (G 0) 2) := by
      intro z hz
      rw [hG0, mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (by linarith [hb z hz])
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hGd hGm (hdisc hx)
    rw [hG0, dist_zero_right, dist_zero_right, div_one] at hs
    have e : f l x - 1 = (Real.exp l : ℂ) * G x := by
      simp only [hf, hG]
      rw [mul_sub, hexp]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hxn := mem_closedBall_zero_iff.mp hx
    calc Real.exp l * ‖G x‖ ≤ (1/ρ) * (2*(ρ/8)) :=
          mul_le_mul (hexple l hl) (hs.trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = 1/4 := by field_simp; ring
  have hsne (x : ℂ) (hx : x ∈ sphere (0:ℂ) (ρ/8)) : x ≠ 0 := by
    intro e
    have h1 := mem_sphere_zero_iff_norm.mp hx
    rw [e, norm_zero] at h1
    linarith
  have heq (l : ℝ) (hl : l ∈ Icc 0 L) (x : ℂ) (hx : x ≠ 0) : f l x = (Real.exp l : ℂ) / x * φ l x := by
    simp only [hf]
    rw [dslope_of_ne _ hx, slope_def_field, h.fixed_zero l hl, sub_zero, sub_zero]
    ring
  -- the derivative along each point of the circle
  have hg (x : ℂ) (hx : x ∈ sphere (0:ℂ) (ρ/8)) :
      LipschitzOnWith 1 (fun l => f l x) (Icc 0 L) ∧
      ∀ᵐ l ∂volume.restrict (Icc 0 L), HasDerivAt (fun s => f s x)
        (f l x * (-2 * (((Real.exp (-l):ℂ) * x * f l x) *
          velocityTransform (μ l) ((Real.exp (-l):ℂ) * x * f l x)))) l := by
    have hx0 := hsne x hx
    have hxc : x ∈ closedBall (0:ℂ) (ρ/8) := sphere_subset_closedBall hx
    have hxd := hdisc hxc
    set g : ℝ → ℂ := fun l => (Real.exp l : ℂ) / x * φ l x with hgdef
    have hvf (l : ℝ) (hl : l ∈ Icc 0 L) : (Real.exp (-l):ℂ) * x * f l x = φ l x := by
      rw [heq l hl x hx0]
      calc _ = ((Real.exp l : ℂ) * (Real.exp (-l) : ℂ)) * (x * x⁻¹) * φ l x := by ring
        _ = _ := by rw [hexp, mul_inv_cancel₀ hx0, one_mul, one_mul]
    have hac : AbsolutelyContinuousOnInterval g 0 L := by
      have h1 : AbsolutelyContinuousOnInterval (fun l : ℝ => (Real.exp l : ℂ) / x) 0 L := by
        have hcd : ContDiff ℝ 1 (fun l : ℝ => (Real.exp l : ℂ) / x) :=
          (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).div_const x
        exact hcd.contDiffOn.absolutelyContinuousOnInterval
      exact h1.smul (h.path_ac x hxd)
    have hder : ∀ᵐ l ∂volume.restrict (Icc 0 L), HasDerivAt g
        (f l x * (-2 * (((Real.exp (-l):ℂ) * x * f l x) *
          velocityTransform (μ l) ((Real.exp (-l):ℂ) * x * f l x)))) l ∧
        ‖f l x * (-2 * (((Real.exp (-l):ℂ) * x * f l x) *
          velocityTransform (μ l) ((Real.exp (-l):ℂ) * x * f l x)))‖ ≤ ((1:ℝ≥0):ℝ) := by
      have hout : ∀ᵐ l ∂volume.restrict (Icc 0 L), l ∉ N :=
        ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using hnull)
      filter_upwards [h.path_deriv x hxd, hout, ae_restrict_mem measurableSet_Icc] with l hd hN hl
      have hφd : φ l x ∈ disc := h.maps l hl hxd
      have hφn : ‖φ l x‖ ≤ 1/8 := by
        have hmaps : MapsTo (φ l) disc (closedBall 0 1) := (h.maps l hl).mono_right ball_subset_closedBall
        have hle := Complex.norm_le_norm_of_mapsTo_ball (h.analytic l hl).differentiableOn hmaps
          (h.fixed_zero l hl) (by simpa [disc] using hxd)
        exact hle.trans ((mem_closedBall_zero_iff.mp hxc).trans hr8)
      have hP : p l (φ l x) = 1 + 2 * (φ l x * velocityTransform (μ l) (φ l x)) := by
        rw [hrep l hN hφd, herglotz_eq_resolvent (μ l) hφd, mul_velocityTransform (μ l) hφd]
        ring
      rw [hvf l hl]
      constructor
      · have h1 : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ) / x) ((Real.exp l : ℂ)/x) l :=
          ((Real.hasDerivAt_exp l).ofReal_comp).div_const x
        refine (h1.mul hd).congr_deriv ?_
        rw [heq l hl x hx0, hP]
        ring
      · have h1 : ‖f l x‖ ≤ 5/4 := by
          have h' := norm_sub_norm_le (f l x) 1
          rw [norm_one] at h'
          linarith [hnear l hl x hxc]
        have h2 : ‖φ l x * velocityTransform (μ l) (φ l x)‖ ≤ 1/4 := by
          have hV := norm_velocityTransform (r := 1/8) (by norm_num) (μ l) hφn
          rw [norm_mul]
          calc _ ≤ (1/8:ℝ) * (1/(1-1/8)) := mul_le_mul hφn hV (norm_nonneg _) (by norm_num)
            _ ≤ 1/4 := by norm_num
        rw [norm_mul (f l x), norm_mul (-2:ℂ), norm_neg, RCLike.norm_ofNat, NNReal.coe_one]
        calc _ ≤ (5/4:ℝ) * (2 * (1/4)) := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
              (by positivity) (by norm_num)
          _ ≤ 1 := by norm_num
    have hlipg : LipschitzOnWith 1 g (Icc 0 L) := lipschitz_of_ac_velocity hL0 1 hac hder
    refine ⟨LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_, ?_⟩
    · rw [heq s hs x hx0, heq t ht x hx0]
      exact hlipg.dist_le_mul s hs t ht
    · have hends : ∀ᵐ l ∂volume.restrict (Icc 0 L), l ∈ Ioo 0 L := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ)),
          ae_restrict_of_ae (Measure.ae_ne volume L)] with l hl h0 h1
        exact ⟨lt_of_le_of_ne hl.1 (Ne.symm h0), lt_of_le_of_ne hl.2 h1⟩
      filter_upwards [hder, hends] with l hd hl
      refine hd.1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hl.1 hl.2] with s hs
      exact heq s (Ioo_subset_Icc_self hs) x hx0
  refine ⟨μ,
    { radius_pos := by linarith
      radius_le := hr8
      length := hL0
      prob := hprob
      weak := hweak
      analytic := fun l hl x hx => analyticAt_const.mul (hdsl l hl x (hdisc hx))
      near := hnear
      center := fun l hl => by simp only [hf]; rw [hd0 l hl, hexp]
      initial := ?_
      cont := ?_
      path_ac := fun x hx => LipschitzOnWith.absolutelyContinuousOnInterval
        (by rw [uIcc_of_le hL0]; exact (hg x hx).1)
      path_deriv := fun x hx => (hg x hx).2 }⟩
  · intro x hx
    have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0⟩
    by_cases hx0 : x = 0
    · simp only [hf]
      rw [hx0, hd0 0 h0, hexp]
    · have hid : φ 0 x = x := h.initial (hdisc hx)
      simp only [hf]
      rw [Real.exp_zero, Complex.ofReal_one, one_mul, dslope_of_ne _ hx0, slope_def_field,
        h.fixed_zero 0 h0, sub_zero, sub_zero, hid, div_self hx0]
  · apply continuousOn_prod_of_continuousOn_lipschitzOnWith (fun y : ℝ × ℂ => f y.1 y.2) 1
    · intro l hl x hx
      have hxd := hdisc (sphere_subset_closedBall hx)
      exact (analyticAt_const.mul (hdsl l hl x hxd)).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x hx).1

/-! ### The p-th power transform -/

private theorem profile_invariant {G : ℂ → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1)
    (hs : ∀ z ∈ exterior, G (ω*z) = ω * G z) {t : ℂ} (ht : t ∈ disc) : profile G (ω*t) = profile G t := by
  by_cases h0 : t = 0
  · rw [h0, mul_zero]
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by rw [hω]; exact one_pos)
  have hz : (ω*t)⁻¹ ∈ exterior := by
    change 1 < ‖(ω*t)⁻¹‖
    rw [norm_inv, norm_mul, hω, one_mul, one_lt_inv₀ (norm_pos_iff.mpr h0)]
    simpa [disc] using ht
  have h := hs _ hz
  have e : ω * (ω*t)⁻¹ = t⁻¹ := by field_simp
  rw [e] at h
  rw [profile, profile, ite_eq_right (mul_ne_zero hω0 h0), ite_eq_right h0, h]
  ring

private theorem symmetric_bound_of_omitted {p : ℕ} (hp : 2 ≤ p) {G : ℂ → ℂ} (hG : Sigma G)
    (hs : ∀ z ∈ exterior, G (exp (2*π*I/p) * z) = exp (2*π*I/p) * G z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hom : ∀ z ∈ exterior, ρ < ‖G z‖) {n : ℕ} (hn : n ≠ 0) :
    ‖inverseCoeff G n‖ ≤ ‖inverseCoeff (slitFamily p) n‖ := by
  have hp0 : p ≠ 0 := by omega
  have hpc : (p:ℂ) ≠ 0 := by exact_mod_cast hp0
  haveI : NeZero p := ⟨hp0⟩
  have hprim := Complex.isPrimitiveRoot_exp p hp0
  set ω : ℂ := exp (2*π*I/p) with hω
  have h0disc : (0:ℂ) ∈ disc := by simp [disc]
  set A := profile G with hA
  have hAa : AnalyticOnNhd ℂ A disc := hG.regular
  have hA0 : A 0 = 1 := profile_zero G
  have hnorm1 {ζ : ℂ} (hζ : ζ^p = 1) : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hp0
  have hdmul {ζ t : ℂ} (hζ : ‖ζ‖ = 1) (ht : t ∈ disc) : ζ*t ∈ disc := by
    simpa [disc, norm_mul, hζ] using ht
  -- invariance under every p-th root of unity
  have hinv (ζ : ℂ) (hζ : ζ^p = 1) (t : ℂ) (ht : t ∈ disc) : A (ζ*t) = A t := by
    obtain ⟨j, _, hj⟩ := hprim.eq_pow_of_pow_eq_one hζ
    have hω1 : ‖ω‖ = 1 := hnorm1 hprim.pow_eq_one
    have key : ∀ k : ℕ, ∀ t ∈ disc, A (ω^k*t) = A t := by
      intro k
      induction k with
      | zero => intro t _; rw [pow_zero, one_mul]
      | succ k ih =>
        intro t ht
        rw [pow_succ, mul_assoc, ih _ (hdmul hω1 ht)]
        exact profile_invariant hω1 hs ht
    rw [← hj]
    exact key j t ht
  have hroots (x y : ℂ) (hy : y ≠ 0) (hxy : x^p = y^p) (hyd : y ∈ disc) : A x = A y := by
    have hζ : (x/y)^p = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have h := hinv _ hζ y hyd
    rwa [div_mul_cancel₀ x hy] at h
  set root : ℂ → ℂ := fun x => x ^ ((p:ℂ)⁻¹) with hroot
  have hrootpow (x : ℂ) : root x ^ p = x := Complex.cpow_nat_inv_pow x hp0
  have hroot0 : root 0 = 0 := Complex.zero_cpow (inv_ne_zero hpc)
  have hrootd {x : ℂ} (hx : x ∈ disc) : root x ∈ disc := by
    rw [disc, mem_ball_zero_iff]
    have h : ‖root x‖^p < 1 := by
      rw [← norm_pow, hrootpow]; simpa [disc] using hx
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp0).mp h
  set a : ℂ → ℂ := fun x => A (root x) with hadef
  have ha_pow (t : ℂ) (ht : t ∈ disc) : a (t^p) = A t := by
    by_cases h0 : t = 0
    · simp only [hadef, h0, zero_pow hp0, hroot0]
    · exact hroots _ _ h0 (hrootpow _) ht
  have ha0 : a 0 = 1 := by simp only [hadef, hroot0, hA0]
  have haa : AnalyticOnNhd ℂ a disc := by
    have hoff (x : ℂ) (hx : x ∈ disc) (hx0 : x ≠ 0) : AnalyticAt ℂ a x := by
      set r0 := root x with hr0
      have hr00 : r0 ≠ 0 := by
        intro e
        apply hx0
        rw [← hrootpow x, ← hr0, e, zero_pow hp0]
      set R : ℂ → ℂ := fun y => r0 * root (y/x) with hR
      have h1 : root 1 = 1 := Complex.one_cpow _
      have hRx : R x = r0 := by simp only [hR, div_self hx0, h1, mul_one]
      have hRa : AnalyticAt ℂ R x := by
        have hdiv : AnalyticAt ℂ (fun y : ℂ => y/x) x := analyticAt_id.div_const
        exact analyticAt_const.mul (hdiv.cpow analyticAt_const (by rw [div_self hx0]; exact one_mem_slitPlane))
      have hRd : ∀ᶠ y in 𝓝 x, R y ∈ disc := by
        apply hRa.continuousAt.preimage_mem_nhds
        rw [hRx]
        exact isOpen_ball.mem_nhds (hrootd hx)
      have e : a =ᶠ[𝓝 x] fun y => A (R y) := by
        filter_upwards [hRd, eventually_ne_nhds hx0] with y hy hy0
        have hRp : R y ^ p = y := by
          simp only [hR]
          rw [mul_pow, hr0, hrootpow, hrootpow, mul_div_cancel₀ y hx0]
        have hRy : R y ≠ 0 := by
          intro e
          apply hy0
          rw [← hRp, e, zero_pow hp0]
        exact hroots _ _ hRy (by rw [hrootpow, hRp]) hy
      have hcomp : AnalyticAt ℂ (fun y => A (R y)) x :=
        (hAa r0 (hrootd hx)).comp_of_eq hRa hRx
      exact hcomp.congr e.symm
    intro x hx
    by_cases hx0 : x = 0
    swap
    · exact hoff x hx hx0
    rw [hx0]
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_ball.mem_nhds h0disc] with y hy hy0
      exact (hoff y hy hy0).differentiableAt
    · have hrc : ContinuousAt root 0 :=
        continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          positivity)
      exact (hAa 0 h0disc).continuousAt.comp_of_eq hrc hroot0
  -- the profile does not vanish, and the transform is a normalized self-map
  have hAne (t : ℂ) (ht : t ∈ disc) : A t ≠ 0 ∧ (t ≠ 0 → ‖(ρ:ℂ)*t/A t‖ < 1) := by
    by_cases h0 : t = 0
    · exact ⟨by rw [h0, hA0]; exact one_ne_zero, fun h => absurd h0 h⟩
    have hz : t⁻¹ ∈ exterior := by
      change 1 < ‖t⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
      simpa [disc] using ht
    have hb := hom _ hz
    have hGne : G t⁻¹ ≠ 0 := norm_pos_iff.mp (hρ.trans hb)
    have e : A t = t * G t⁻¹ := by rw [hA, profile, ite_eq_right h0]
    refine ⟨by rw [e]; exact mul_ne_zero h0 hGne, fun _ => ?_⟩
    have e' : (ρ:ℂ)*t/A t = (ρ:ℂ)/G t⁻¹ := by rw [e]; field_simp
    rw [e', norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one (norm_pos_iff.mpr hGne)]
    exact hb
  have haane (x : ℂ) (hx : x ∈ disc) : a x ≠ 0 := (hAne _ (hrootd hx)).1
  set Ψ : ℂ → ℂ := fun x => ((ρ^p : ℝ) : ℂ) * x / a x ^ p with hΨ
  have hΨa : AnalyticOnNhd ℂ Ψ disc := fun x hx =>
    (analyticAt_const.mul analyticAt_id).div ((haa x hx).pow p) (pow_ne_zero _ (haane x hx))
  set ψ : ℂ → ℂ := flowDiskMap G 0 ρ with hψdef
  have hψ (t : ℂ) : ψ t = (ρ:ℂ)*t/A t := by simp [hψdef, flowDiskMap, hA]
  have hψp := flowDiskMap_properties (w := 0) hG hρ (by simpa using hom)
  have hΨψ (t : ℂ) (ht : t ∈ disc) : Ψ (t^p) = ψ t ^ p := by
    simp only [hΨ]
    rw [ha_pow t ht, hψ, div_pow, mul_pow, Complex.ofReal_pow]
  have hrp (x : ℂ) : root x ^ p = x := hrootpow x
  have hΨx (x : ℂ) (hx : x ∈ disc) : Ψ x = ψ (root x) ^ p := by
    rw [← hΨψ _ (hrootd hx), hrp]
  have hΨm : MapsTo Ψ disc disc := by
    intro x hx
    have h := hψp.2.1 (hrootd hx)
    rw [disc, mem_ball_zero_iff] at h ⊢
    rw [hΨx x hx, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h hp0
  have hψrot (ζ : ℂ) (hζ : ζ^p = 1) (t : ℂ) (ht : t ∈ disc) : ψ (ζ*t) = ζ * ψ t := by
    rw [hψ, hψ, hinv ζ hζ t ht]
    ring
  have hψ0 : ψ 0 = 0 := flowDiskMap_zero G 0 ρ
  have hΨi : InjOn Ψ disc := by
    intro x hx y hy hxy
    rw [hΨx x hx, hΨx y hy] at hxy
    set u := root x with hu
    set v := root y with hv
    have hud : u ∈ disc := hrootd hx
    have hvd : v ∈ disc := hrootd hy
    have huv : x = y := by
      by_cases hv0 : ψ v = 0
      · have hu0 : ψ u = 0 := by
          rw [hv0, zero_pow hp0] at hxy
          exact pow_eq_zero_iff hp0 |>.mp hxy
        have e : u = v := hψp.2.2.1 hud hvd (hu0.trans hv0.symm)
        rw [← hrp x, ← hrp y, ← hu, ← hv, e]
      · have hζ : (ψ u / ψ v)^p = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hv0)]
        have hrot : ψ (ψ u / ψ v * v) = ψ u := by
          rw [hψrot _ hζ v hvd, div_mul_cancel₀ _ hv0]
        have e : ψ u / ψ v * v = u := hψp.2.2.1 (hdmul (hnorm1 hζ) hvd) hud hrot
        rw [← hrp x, ← hrp y, ← hu, ← hv, ← e, mul_pow, hζ, one_mul]
    exact huv
  have hΨ0 : Ψ 0 = 0 := by simp [hΨ]
  have hΨd : HasDerivAt Ψ ((ρ^p : ℝ) : ℂ) 0 := by
    have h1 := (hasDerivAt_id (0:ℂ)).const_mul ((ρ^p : ℝ) : ℂ)
    have h2 := ((haa 0 h0disc).differentiableAt.hasDerivAt).pow p
    have h := h1.div h2 (by simp [ha0])
    refine h.congr_deriv ?_
    simp [ha0]
  have hρp : 0 < ρ^p := pow_pos hρ p
  have hρp1 : ρ^p < 1 := pow_lt_one₀ hρ.le hρ1 hp0
  -- coefficients of the inverse, and divisibility
  have hres := inverse_residue hG hn
  have hApow : (fun t => profile G t^n) =ᶠ[𝓝 0] fun t => (fun x => a x ^ n) (t^p) := by
    filter_upwards [isOpen_ball.mem_nhds h0disc] with t ht
    show A t^n = a (t^p)^n
    rw [ha_pow t ht]
  have han : AnalyticAt ℂ (fun x => a x ^ n) 0 := (haa 0 h0disc).pow n
  rw [taylorCoeff_congr hApow, taylorCoeff_comp_pow han hp0] at hres
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  by_cases hdvd : p ∣ n+1
  swap
  · rw [if_neg hdvd, neg_zero] at hres
    rw [(mul_eq_zero.mp hres).resolve_left hnc, norm_zero]
    exact norm_nonneg _
  rw [if_pos hdvd] at hres
  set m := (n+1)/p with hm
  have hpm : p*m = n+1 := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hpm; omega
    · exact h
  set α : ℝ := 1/(p:ℝ) with hα
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ p)
  have hexpn : -(p:ℂ) * ((α:ℂ) - m) = (n:ℂ) := by
    have hc : (p:ℂ) * m = (n:ℂ) + 1 := by exact_mod_cast hpm
    rw [hα]
    push_cast
    field_simp
    linear_combination hc
  -- the chain of the transform
  obtain ⟨P, φ, hdata⟩ := normalizedLoewnerRepresentation Ψ (ρ^p) hρp hρp1 hΨa hΨm hΨi hΨ0 hΨd
  obtain ⟨ν, hflow⟩ := powerFlow_of_loewner hdata hρp hρp1
  set L := Real.log (1/ρ^p) with hL
  have hL0 : 0 ≤ L := hflow.length
  have hLm : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hfinal : (fun x => ((Real.exp L : ℂ) * dslope (φ L) 0 x) ^ ((α:ℂ) - m)) =ᶠ[𝓝 0]
      fun x => a x ^ n := by
    have hexpL : Real.exp L = 1/ρ^p := by rw [hL, Real.exp_log (by positivity)]
    have hq : ∀ᶠ x in 𝓝 (0:ℂ), (Real.exp L : ℂ) * dslope (φ L) 0 x = (a x ^ p)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds h0disc] with x hx
      have hds : dslope (φ L) 0 x = dslope Ψ 0 x := by
        have e : φ L =ᶠ[𝓝 x] Ψ := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact hdata.terminal hy
        by_cases hx0 : x = 0
        · rw [hx0] at e ⊢
          rw [dslope_same, dslope_same, e.deriv_eq]
        · rw [dslope_of_ne _ hx0, dslope_of_ne _ hx0, slope_def_field, slope_def_field,
            hdata.terminal hx, hdata.terminal h0disc]
      have hval : dslope Ψ 0 x = ((ρ^p : ℝ) : ℂ) / a x ^ p := by
        by_cases hx0 : x = 0
        · rw [hx0, dslope_same, hΨd.deriv, ha0, one_pow, div_one]
        · rw [dslope_of_ne _ hx0, slope_def_field, hΨ0, sub_zero, sub_zero]
          simp only [hΨ]
          field_simp
      have hρc : ((ρ^p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρp.ne'
      rw [hds, hval, hexpL, one_div, Complex.ofReal_inv, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ hρc, one_mul]
    have hat : Tendsto a (𝓝 0) (𝓝 1) := by
      have h := (haa 0 h0disc).continuousAt.tendsto
      rwa [ha0] at h
    filter_upwards [hq, hat.eventually (inv_pow_cpow p)] with x h1 h2
    rw [h1, h2, hexpn, cpow_natCast]
  have hW : powerCoeff (fun l x => (Real.exp l : ℂ) * dslope (φ l) 0 x) α m L =
      taylorCoeff (fun x => a x ^ n) m := taylorCoeff_congr hfinal m
  -- the comparison
  have h1 := hflow.norm_powerCoeff_le (slit_powerFlow hL0) hα1 m L hLm
  have h2 := slit_coeff_le hα1 hm1 hL0
  -- the extremal map
  have hq2 : 2 ≤ p := hp
  have hres' := inverse_residue (slitFamily_sigma hq2) hn
  set F : ℂ → ℂ := fun x => (1 + x) ^ ((2:ℂ)/p * n) with hF
  have hFa : AnalyticAt ℂ F 0 :=
    (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simp [one_mem_slitPlane])
  have hprof (t : ℂ) : profile (slitFamily p) t = (1 + t^p) ^ ((2:ℂ)/p) := by
    by_cases ht : t = 0
    · simp [ht, zero_pow hp0]
    rw [profile, ite_eq_right ht, slitFamily, inv_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hgpow : (fun t => profile (slitFamily p) t^n) =ᶠ[𝓝 0] fun t => F (t^p) := by
    refine Eventually.of_forall fun t => ?_
    simp only [hprof, hF]
    rw [← Complex.cpow_nat_mul, mul_comm]
  rw [taylorCoeff_congr hgpow, taylorCoeff_comp_pow hFa hp0, if_pos hdvd, ← hm] at hres'
  have hlim : (fun x => slitQuot 0 x ^ ((α:ℂ) - m)) =ᶠ[𝓝 0] F := by
    have hadd : Tendsto (fun x : ℂ => 1 + x) (𝓝 0) (𝓝 1) := by
      have h : Continuous (fun x : ℂ => 1 + x) := by fun_prop
      simpa using h.tendsto 0
    filter_upwards [hadd.eventually (inv_pow_cpow 2)] with x hx
    rw [slitQuot_zero_time, hx]
    simp only [hF]
    congr 1
    have hc : (p:ℂ) * m = (n:ℂ) + 1 := by exact_mod_cast hpm
    rw [hα]
    push_cast
    field_simp
    linear_combination hc
  rw [taylorCoeff_congr hlim] at h2
  have key : ‖(n:ℂ) * inverseCoeff G n‖ ≤ ‖(n:ℂ) * inverseCoeff (slitFamily p) n‖ := by
    rw [hres, hres', norm_neg, norm_neg, ← hW]
    exact h1.trans h2
  rw [norm_mul, norm_mul] at key
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr hnc)

/-- **Bazilevich, Netanyahu.** Among the maps of the class with `p`-fold symmetry, `p ≥ 2`, the map
`z (1 + z^(-p))^(2/p)` has the largest modulus of every inverse coefficient. -/
theorem bazilevich_netanyahu {p : ℕ} (hp : 2 ≤ p) {g : ℂ → ℂ} (hg : Sigma g)
    (hs : ∀ z ∈ exterior, g (exp (2*π*I/p) * z) = exp (2*π*I/p) * g z) {n : ℕ} (hn : n ≠ 0) :
    ‖inverseCoeff g n‖ ≤ ‖inverseCoeff (slitFamily p) n‖ := by
  have hp0 : p ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp p hp0
  set ω : ℂ := exp (2*π*I/p) with hω
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one hp0
  have hωne : ω ≠ 1 := hprim.ne_one (by omega)
  have hrot {z : ℂ} (hz : z ∈ exterior) : ω*z ∈ exterior := by
    change 1 < ‖ω*z‖
    rw [norm_mul, hω1, one_mul]; exact hz
  -- a symmetric map of the class has no zero
  have hg0 (z : ℂ) (hz : z ∈ exterior) : g z ≠ 0 := by
    intro h0
    have h1 : g (ω*z) = g z := by rw [hs z hz, h0, mul_zero]
    have h2 := hg.univalent (hrot hz) hz h1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
    exact hωne (mul_right_cancel₀ hz0 (h2.trans (one_mul z).symm))
  have bound (R : ℝ) (hR : 1 < R) :
      ‖inverseCoeff g n‖ / R^(n+1) ≤ ‖inverseCoeff (slitFamily p) n‖ := by
    have hR0 : 0 < R := lt_trans zero_lt_one hR
    have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have hscale {z : ℂ} (hz : z ∈ exterior) : (R:ℂ)*z ∈ exterior := by
      change 1 < ‖(R:ℂ)*z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact one_lt_mul_of_lt_of_le hR (le_of_lt hz)
    have hKd : closedBall (0:ℂ) R⁻¹ ⊆ disc :=
      closedBall_subset_ball (inv_lt_one_of_one_lt₀ hR)
    have hAne (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R⁻¹) : profile g t ≠ 0 := by
      by_cases h0 : t = 0
      · simp [h0]
      have hz : t⁻¹ ∈ exterior := by
        change 1 < ‖t⁻¹‖
        rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]
        simpa [disc] using hKd ht
      rw [profile, ite_eq_right h0]
      exact mul_ne_zero h0 (hg0 _ hz)
    have hcont : ContinuousOn (fun t => ‖profile g t‖) (closedBall (0:ℂ) R⁻¹) :=
      (hg.regular.continuousOn.mono hKd).norm
    obtain ⟨t0, ht0, hmin⟩ := (isCompact_closedBall (0:ℂ) R⁻¹).exists_isMinOn
      ⟨0, mem_closedBall_self (inv_nonneg.mpr hR0.le)⟩ hcont
    set δ := ‖profile g t0‖ with hδ
    have hδ0 : 0 < δ := norm_pos_iff.mpr (hAne t0 ht0)
    set ρ := min (δ/2) (1/2) with hρ
    have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
    have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hom (z : ℂ) (hz : z ∈ exterior) : ρ < ‖dilateMap g R z‖ := by
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
      set t : ℂ := ((R:ℂ)*z)⁻¹ with ht
      have htn : t ≠ 0 := inv_ne_zero (mul_ne_zero hRc hz0)
      have htK : t ∈ closedBall (0:ℂ) R⁻¹ := by
        rw [mem_closedBall_zero_iff, ht, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
        apply inv_anti₀ hR0
        exact le_mul_of_one_le_right hR0.le (le_of_lt hz)
      have e : dilateMap g R z = z * profile g t := by
        rw [profile, ite_eq_right htn, ht, inv_inv, dilateMap]
        field_simp
      have hle : δ ≤ ‖profile g t‖ := hmin htK
      rw [e, norm_mul]
      calc ρ ≤ δ/2 := min_le_left _ _
        _ < δ := by linarith
        _ ≤ 1 * ‖profile g t‖ := by rw [one_mul]; exact hle
        _ ≤ ‖z‖ * ‖profile g t‖ := mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)
    have hsym (z : ℂ) (hz : z ∈ exterior) : dilateMap g R (ω*z) = ω * dilateMap g R z := by
      unfold dilateMap
      rw [show (R:ℂ)*(ω*z) = ω*((R:ℂ)*z) by ring, hs _ (hscale hz), mul_div_assoc]
    have h := symmetric_bound_of_omitted hp (hg.dilateMap hR) (by rw [← hω]; exact hsym) hρ0 hρ1 hom hn
    rwa [inverseCoeff_dilateMap hg hR, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR0.le] at h
  have ht : Tendsto (fun R : ℝ => ‖inverseCoeff g n‖ / R^(n+1)) (𝓝[>] 1) (𝓝 ‖inverseCoeff g n‖) := by
    have hc : ContinuousAt (fun R : ℝ => ‖inverseCoeff g n‖ / R^(n+1)) 1 :=
      continuousAt_const.div (continuousAt_id.pow _) (by norm_num)
    have h := hc.tendsto
    rw [one_pow, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact bound R hR

/-- A map whose `n`th inverse coefficient exceeds the conjectured bound has no `p`-fold symmetry, `p ≥ 2`. -/
theorem no_symmetry_of_sigmaBound_lt {p : ℕ} (hp : 2 ≤ p) {g : ℂ → ℂ} (hg : Sigma g) {n : ℕ} (hn : n ≠ 0)
    (h : sigmaBound n < ‖inverseCoeff g n‖) :
    ¬ ∀ z ∈ exterior, g (exp (2*π*I/p) * z) = exp (2*π*I/p) * g z :=
  no_symmetry_of_excess hp (fun _ hg' hs _ hn' => bazilevich_netanyahu hp hg' hs hn') hg hn h

end Springer
