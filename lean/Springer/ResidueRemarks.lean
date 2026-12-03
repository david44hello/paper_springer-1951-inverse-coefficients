/-
The polynomial form of the coefficients of the reciprocal `1/(w-H-a)` and of the residues `res (w^j H^(l+1))`, with
non-negative integer coefficients; the first three coefficients of `K_u (H)`; and the example `a = 0`, `H = h/w`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Springer.ReciprocalResidue
public import Springer.ResidueFunctional

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section
open PowerSeries Finset
namespace Springer

/-- Powers of two series that agree up to the degree `m` agree up to the degree `m`. -/
theorem coeff_pow_agree {R : Type*} [CommSemiring R] {A B : PowerSeries R} {m : ℕ}
    (h : ∀ k ≤ m, A.coeff k = B.coeff k) (n : ℕ) : ∀ k ≤ m, (A^n).coeff k = (B^n).coeff k := by
  induction n with
  | zero => intro k _; simp
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun a ha => ?_
    have hab := HasAntidiagonal.mem_antidiagonal.mp ha
    rw [ih a.1 (by omega), h a.2 (by omega)]

private theorem reciprocal_geometric (H : PowerSeries ℂ) (a : ℂ) (n : ℕ) :
    (reciprocalDirection H a).coeff n = ∑ k ∈ range (n+1), ((C a*X + X^2*H)^k).coeff n := by
  set Y : PowerSeries ℂ := C a*X + X^2*H with hY
  set r := reciprocalDirection H a with hr
  have hden : reciprocalDenom H a = 1 - Y := by
    rw [hY, reciprocalDenom]
    ring
  have hcancel : (1-Y) * r = 1 := by
    rw [← hden]
    exact reciprocal_cancel H a
  have hsplit : r = (∑ k ∈ range (n+1), Y^k) + Y^(n+1)*r := by
    have h := geom_sum_mul_neg Y (n+1)
    linear_combination (∑ k ∈ range (n+1), Y^k) * hcancel - r * h
  have hX : X ∣ Y := by
    rw [hY]
    exact dvd_add (dvd_mul_left _ _) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)
  have htail : (Y^(n+1)*r).coeff n = 0 :=
    PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hX (n+1)).mul_right r) n (Nat.lt_succ_self n)
  conv_lhs => rw [hsplit]
  rw [map_add, htail, add_zero, map_sum]

/-- The coefficient of `w^(-(n+1))` of `1/(w-H-a)` is one polynomial, with non-negative integer coefficients, in `a`
and the first `n` coefficients of `H`. -/
theorem reciprocal_coeff_polynomial (n : ℕ) :
    ∃ P : MvPolynomial (Option (Fin n)) ℕ, ∀ (H : PowerSeries ℂ) (a : ℂ),
      (reciprocalDirection H a).coeff n
        = MvPolynomial.aeval (fun i : Option (Fin n) => i.elim a fun k => H.coeff k) P := by
  let G : PowerSeries (MvPolynomial (Option (Fin n)) ℕ) :=
    PowerSeries.mk fun k => if h : k < n then MvPolynomial.X (some ⟨k, h⟩) else 0
  let Z : PowerSeries (MvPolynomial (Option (Fin n)) ℕ) := C (MvPolynomial.X none)*X + X^2*G
  refine ⟨∑ k ∈ range (n+1), (Z^k).coeff n, fun H a => ?_⟩
  let ev : MvPolynomial (Option (Fin n)) ℕ →+* ℂ :=
    (MvPolynomial.aeval fun i : Option (Fin n) => i.elim a fun k => H.coeff k).toRingHom
  have hagree : ∀ d ≤ n, (PowerSeries.map ev Z).coeff d = (C a*X + X^2*H).coeff d := by
    intro d hd
    have hZ : PowerSeries.map ev Z = C a*X + X^2*PowerSeries.map ev G := by
      simp only [Z, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
      simp [ev]
    rw [hZ, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
    congr 1
    split_ifs with h2
    · have hlt : d-2 < n := by omega
      rw [PowerSeries.coeff_map]
      simp [G, ev, hlt]
    · rfl
  have hev : MvPolynomial.aeval (fun i : Option (Fin n) => i.elim a fun k => H.coeff k)
      (∑ k ∈ range (n+1), (Z^k).coeff n) = ev (∑ k ∈ range (n+1), (Z^k).coeff n) := rfl
  rw [reciprocal_geometric, hev, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← coeff_pow_agree hagree k n le_rfl, ← map_pow, PowerSeries.coeff_map]

/-- The coefficient of `w^(-1)` of the reciprocal is `1`. -/
theorem reciprocal_coeff_first (H : PowerSeries ℂ) (a : ℂ) : (reciprocalDirection H a).coeff 0 = 1 := by
  simp [reciprocal_geometric]

/-- The residue `res (w^j H^(l+1))` is one polynomial, with non-negative integer coefficients, in the first `j+1`
coefficients of `H`. -/
theorem shiftedResidue_polynomial (j l : ℕ) :
    ∃ P : MvPolynomial (Fin (j+1)) ℕ, ∀ H : PowerSeries ℂ,
      shiftedResidue H j l = MvPolynomial.aeval (fun k : Fin (j+1) => H.coeff k) P := by
  let G : PowerSeries (MvPolynomial (Fin (j+1)) ℕ) :=
    PowerSeries.mk fun k => if h : k < j+1 then MvPolynomial.X ⟨k, h⟩ else 0
  by_cases hl : l ≤ j
  swap
  · exact ⟨0, fun H => by rw [shiftedResidue, ite_eq_right hl, map_zero]⟩
  refine ⟨(G^(l+1)).coeff (j-l), fun H => ?_⟩
  let ev : MvPolynomial (Fin (j+1)) ℕ →+* ℂ :=
    (MvPolynomial.aeval fun k : Fin (j+1) => H.coeff k).toRingHom
  have hagree : ∀ d ≤ j, (PowerSeries.map ev G).coeff d = H.coeff d := by
    intro d hd
    rw [PowerSeries.coeff_map]
    simp [G, ev, hd]
  have hev : MvPolynomial.aeval (fun k : Fin (j+1) => H.coeff k) ((G^(l+1)).coeff (j-l))
      = ev ((G^(l+1)).coeff (j-l)) := rfl
  rw [shiftedResidue, ite_eq_left hl, hev, ← PowerSeries.coeff_map, map_pow (PowerSeries.map ev)]
  exact (coeff_pow_agree hagree (l+1) (j-l) (Nat.sub_le _ _)).symm

/-- `[x^1] K_u (H) = u h_2`. -/
theorem functional_first (H : PowerSeries ℂ) (u : ℂ) : functionalCoeff H u 1 = u * H.coeff 1 := by
  simp [functionalCoeff, sum_range_succ, shiftedResidue]

/-- `[x^2] K_u (H) = u² h_3 / 2 + u (1-u) h_1² / 2`. -/
theorem functional_second (H : PowerSeries ℂ) (u : ℂ) :
    functionalCoeff H u 2 = u^2/2 * H.coeff 2 + u*(1-u)/2 * (H.coeff 0)^2 := by
  simp [functionalCoeff, sum_range_succ, shiftedResidue, pow_two]
  ring

/-- For `a = 0` and `H = h/w` the coefficients of the reciprocal are `h^k` at the even places and zero at the odd
places, so that the residue of `e^(xw)/(w-H)` is `Σ h^k x^(2k)/(2k)!`. -/
theorem reciprocal_example (h : ℂ) (k : ℕ) :
    (reciprocalDirection (C h) 0).coeff (2*k) = h^k ∧ (reciprocalDirection (C h) 0).coeff (2*k+1) = 0 := by
  set s : PowerSeries ℂ := PowerSeries.mk fun n => if Even n then h^(n/2) else 0 with hs
  have hden : reciprocalDenom (C h) 0 = 1 - X^2 * C h := by simp [reciprocalDenom]
  have hmul : reciprocalDenom (C h) 0 * s = 1 := by
    rw [hden, sub_mul, one_mul, mul_assoc]
    ext n
    rw [map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_one]
    match n with
    | 0 => simp [hs]
    | 1 => simp [hs]
    | m+2 =>
      have heven : Even (m+2) ↔ Even m := by simp [Nat.even_add]
      have hdiv : (m+2)/2 = m/2+1 := by omega
      simp only [hs, coeff_mk, show 2 ≤ m+2 by omega, ↓reduceIte, Nat.add_sub_cancel, heven, hdiv,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
      split_ifs <;> ring
  have heq : reciprocalDirection (C h) 0 = s := by
    have hc := reciprocal_cancel (C h) 0
    calc reciprocalDirection (C h) 0
        = reciprocalDirection (C h) 0 * (reciprocalDenom (C h) 0 * s) := by rw [hmul, mul_one]
      _ = (reciprocalDenom (C h) 0 * reciprocalDirection (C h) 0) * s := by ring
      _ = s := by rw [hc, one_mul]
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [hs, coeff_mk, ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k two_pos]
  · rw [hs, coeff_mk, ite_eq_right (Nat.not_even_two_mul_add_one k)]

end Springer
