# Lean proofs for Springer’s inverse-coefficient conjecture

The formalization defines the inverse coefficients using the analytic inverse of each univalent function on the exterior of the unit disk. The results verified in this folder have the following scope. None of the statements in the table takes a mathematical result as given.

| Result | Lean declaration |
|---|---|
| Theorem 1.2. The Catalan bound at every odd order, with equality precisely for the rotated slit maps | `Springer.odd_theorem` |
| Theorem 1.2. The numerical inequality and the necessity of a first coefficient of modulus one for equality | `Springer.odd_numerical` |
| Theorem 1.3. The disk bound and its consequence for the modulus, for every odd order | `Springer.disk_theorem` |
| Theorem 1.4. Explicit counterexamples at every even order from four onward | `Springer.even_four`, `Springer.even_family`, `Springer.even_order_counterexamples` |
| The conjecture at every odd order: the modulus is at most the conjectured bound `Springer.sigmaBound`, with equality exactly for the rotated slit maps | `Springer.springer_odd`, `Springer.sigmaBound_odd` |
| At the even orders from four on, some map reaches a positive constant times 2^n n^(-3/2); when n+1 is prime the conjectured bound is 2/(n+1) | `Springer.even_order_growth`, `Springer.sigmaBound_of_prime` |
| The exterior area theorem: for every map of the class, the sum of the index times the squared modulus of the forward coefficient is at most one | `Springer.areaBound_of_sigma` |
| The normalized Loewner evolution: every univalent self-map of the disk fixing the origin, with derivative in (0,1) there, is the end of such an evolution | `Springer.normalizedLoewnerRepresentation` |

## The area theorem

`Springer.AreaBound g` states that the sum of the index times the squared modulus of the corresponding forward coefficient converges to at most one. The paper cites this classical theorem; the folder proves it, `Springer.areaBound_of_sigma`. The proof: the change of variables on an annulus and Bessel's inequality on circles bound the area of the image from below (`Springer.area_annulus_lower`); the maximum principle puts the image inside an ellipse, which bounds the area from above; then the outer radius goes to infinity and the inner radius to one.

## The Loewner evolution

The paper cites the classical parametric representation of Loewner, Kufarev and Pommerenke ([Gumenyuk, §2.2 and Theorem B](https://arxiv.org/pdf/1603.04043#page=7)). The form used here, without the uniqueness of the trajectories, is the proposition `Springer.NormalizedLoewnerRepresentation` (`Springer/LoewnerInput.lean`), and the folder proves it, `Springer.normalizedLoewnerRepresentation`. The steps, in order:

- On an open connected set where each outside point lies on a connected unbounded set outside it, holomorphic functions have primitives, and those without zeros have square roots (`Springer/ConformalRoot.lean`).
- Montel's theorem, Hurwitz's theorem and the Riemann mapping theorem (`Springer/ConformalMontel.lean`, `Springer/ConformalRiemann.lean`).
- For a dilation of the given map, a decreasing family of such sets joins its image to the disk. The conformal radius is continuous along the family, and the Riemann maps give an evolution (`Springer/ConformalFamily.lean`).
- A limit of these evolutions as the dilation tends to one gives an evolution ending at the map itself (`Springer/ConformalLimit.lean`).
- Such an evolution satisfies the Loewner differential equation (`Springer/ConformalFlow.lean`).

## Statements with arguments

Some statements take `Springer.AreaBound` or `Springer.NormalizedLoewnerRepresentation` as arguments. Their forms without those arguments are in `Springer/AreaTwins.lean` and `Springer/LoewnerTwins.lean`.

## Verification of this release

Lean’s native comparator accepted the 30 declarations listed in [comparator.json](../comparator/comparator.json) against their stated types after a clean build. The independent checker nanoda 0.4.32, run as an external kernel of the comparator, accepted them too. [Comparison instructions](../comparator/README.md)

The five additional checkers `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron` accepted the same exported proof. Its SHA-256 digest is `1c2a66e081a9433c01d4850758503bbbe643e4d850782de6f23fd3ef20665821`.

The audit, [AUDIT.md](AUDIT.md), lists 542 public theorems; each depends only on Lean’s three standard axioms.

## Further statements of the paper

The statements below are also proved. They are covered by the build and by the audit; they are not among the compared declarations. All names are in the namespace `Springer`.

| Statement of the paper | Lean declaration |
|---|---|
| The inverse coefficients are polynomials in the coefficients of the map; the formulas for orders 1 to 4 | `inverseCoeff_polynomial`, `inverseCoeff_first`, `inverseCoeff_two`, `inverseCoeff_three`, `inverseCoeff_four` |
| The first Catalan numbers; at even orders the least prime divisor of n+1 is at least 5 exactly when 3 does not divide n+1 | `catalan_first_values`, `five_le_minFac_iff` |
| Theorem 2.1, with the uniqueness of the trajectories | `loewner_representation_with_uniqueness` |
| Lemma 3.1 | `evolution_at_infinity` |
| In its proof: the Koebe estimate, and the conformality of the flow map on the whole image | `loewner_map_lower_bound`, `koebe_quarter`, `flow_map_conformal` |
| The polynomial form of the coefficients of the reciprocal and of the residues, with non-negative integer coefficients; the displayed first coefficients and the example | `reciprocal_coeff_polynomial`, `reciprocal_coeff_first`, `shiftedResidue_polynomial`, `functional_first`, `functional_second`, `reciprocal_example` |
| The closed forms with square roots of the two model series | `hasSum_slitProfile_closed`, `hasSum_modelF_closed` |
| The map z + t/z takes the outside of the circle of radius √t one-to-one onto the complement of a segment | `joukowski_radius` |
| The slit maps: membership in the class, image, all inverse coefficients; they attain the conjectured bound and never exceed it | `slitFamily_sigma`, `slitFamily_image`, `slitFamily_inverseCoeff`, `slitFamily_attains_sigmaBound`, `slitFamily_le_sigmaBound` |
| The maximum at each odd order, its asymptotic size, the numbers at N = 10, and the failure of the lower bound with the factor e | `isGreatest_odd_inverseCoeff`, `catalan_isEquivalent`, `odd_inverseCoeff_growth`, `growth_at_ten`, `no_lower_bound_with_e` |
| The circular-arc maps for every parameter: class, coefficients, image, the image of the circle and how often it is covered, critical points, the fourth inverse coefficient and its largest value | `arcFamily_sigma`, `arcFamily_forward`, `arcFamily_image`, `arcFamily_circle_image`, `arcFamily_circle_covering`, `arcFamily_critical`, `arcFamily_fourth`, `arcFamily_fourth_max` |
| The case of vanishing first coefficients: the identity for the inverse coefficient and the size of the conjectured bound | `inverseCoeff_even_of_gap`, `two_div_le_sigmaBound` |
| The case m = 1 of the disk and the position of the disks | `third_disk_forms`, `disk_position` |
| The map that omits a disk: class, image, inverse coefficients, and where Remark 7.1 is sharp | `diskSlitMap_sigma`, `diskSlitMap_image`, `diskSlitMap_forward`, `diskSlitMap_inverse`, `diskSlitMap_sharpness` |
| Maps with vanishing first coefficient whose fifth inverse coefficient takes every value in the disk of radius 7/9 | `fifth_range_attained` |
| With vanishing first coefficient, the range of the fifth inverse coefficient is exactly the disk of radius 7/9 | `fifth_bound_of_first_zero`, `fifth_range_of_class` |
| The conjecture holds at order 2m when the first m−1 coefficients vanish | `even_bound_of_vanishing` |
| The maps of Theorem 1.4 for m ≥ 3 satisfy Re(z g′(z)/g(z)) > 0, the analytic condition for starlikeness | `trinomialMap_starlike` |

## Results of other authors, proved here

The paper quotes the results below from the literature. The folder proves them from the three standard axioms.

| Result | Lean declaration |
|---|---|
| The Grunsky inequality for the coefficient of order three, |b_3 + b_1²/2| ≤ 1/2 | `grunsky_two` |
| Bazilevich and Netanyahu: among the maps with p-fold symmetry the slit map has the largest modulus of every inverse coefficient; hence a map above the conjectured bound has no p-fold symmetry | `bazilevich_netanyahu`, `no_symmetry_of_sigmaBound_lt` |
| Jenkins and Duren: the bound 2/(2m+1) for the coefficient of order 2m when the first m−1 coefficients vanish, with the maps that attain it | `jenkins_duren`, `jenkins_duren_equality_iff`, `rotatedSlit_sigma` |
| Schiffer and Golusin: the case of order two, with the maps that attain equality | `second_forward_coeff_le`, `second_inverse_equality_iff` |
| Springer’s estimate: the modulus of the nth inverse coefficient is at most 2^n/n | `springer_estimate` |
| Bazilevich, Kubota, Chang, Schiffer and Schober, Tsao: the analogue of the conjecture for the coefficients of the map fails at every order from three on; at odd orders, at order four (where Kubota’s map has real part of the fourth coefficient above 2/5), and at the even orders from six on | `forward_conjecture_fails`, `forward_conjecture_fails_odd`, `kubota_extremal_exists`, `forward_conjecture_fails_even` |
| Schober’s bound at order five: the modulus is at most one plus the squared modulus of the first coefficient | `schober_fifth` |
| Kubota: when the first coefficient is real and non-negative, the sharp bound 2/5 + 729/163840 for the real part of the fourth coefficient; the first four coefficients of every map that reaches it; a map of the class that reaches it, whose fourth inverse coefficient has modulus 5533/16384, below 2/5 | `kubota_fourth_bound`, `kubota_fourth_equality`, `kubota_extremal_exists`, `kubota_fourth_inverse` |
| Kubota: for maps of the class with real coefficients, the sharp bound b_5 ≤ 1/3 + 4/507, and a map with real coefficients that reaches it | `kubota_fifth_real`, `kubota_fifth_extremal_exists` |
| Tammi: among the maps of the class that omit the closed disk of radius ρ about the origin (0 < ρ < 1), the moduli of the first and the third inverse coefficients are at most 1 − ρ²; the map with g + ρ²/g = z + 1/z omits that disk and attains both bounds | `TammiDisk.tammi_first_third`, `TammiDisk.tammi_first`, `TammiDisk.tammi_third` |

The proofs use the area inequality for a polynomial of a map of the class and the Grunsky inequalities that follow from it, `area_inequality`, `grunsky_weak`, `grunsky_one_three` and `grunsky_order_five`, and an area inequality for a Laurent polynomial that changes sign under w ↦ −v²/(4w), `KubotaFifthArea.odd_laurent_area`, and the fact that g − c/g is again in the class when g omits the closed disk of radius ρ about the origin and |c| ≤ ρ², `TammiDisk.sigma_joukowski`. These are tools, not statements of the paper.

## Comparisons that take formulas of other authors

Lean proves the comparisons below with the formulas of the earlier bounds written into the statement or taken as arguments:

| Statement of the paper | What is taken as an argument | Lean declaration |
|---|---|---|
| The earlier bounds in terms of the first coefficient are smaller than the bound from the disk, and imply it for small values | the formulas of the earlier bounds; the one at order five is proved here (`schober_fifth`) | `earlier_bounds_smaller`, `fifth_disk_of_earlier`, `earlier_bounds_imply_disk` |
| The comparisons at orders 23, 25 and 31 | the formulas for these orders (at 23 and 31 as the cited notes give them, at 25 as the note’s estimate gives with the area theorem); the paper does not print them | `later_bounds_comparison` |

Some declarations take as explicit arguments results that the folder also proves, among them `even_bound_of_gap`, `no_symmetry_of_excess`, `fifth_bound_of_classical`, `fifth_range` and `fourth_inverse_of_values`; the forms without those arguments are listed above.

Not formalized: other theorems that the paper only reports, among them Kubota’s sharp bound for the real part of b_4 when the first coefficient is negative, Kubota’s sharp bound for the real part of b_4 + α b_1 b_2, the bounds of Tammi for the second inverse coefficient and from the fifth on, the earlier bounds in terms of the first coefficient at the orders from seven on, and the bounds of Baernstein and Schober for another class; the comparisons at orders 11, 13 and 29, whose formulas are not printed; remarks on the state of knowledge; and the open questions.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
