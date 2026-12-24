<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-03-000118](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000118&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 3, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_springer-1951-inverse-coefficients/
<!-- LIVE-LINKS-END -->

# Springer's 1951 conjecture on inverse coefficients

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_springer-1951-inverse-coefficients).

This folder proves the paper's three main theorems in Lean 4: Theorem 1.2 (the Catalan bound at every odd order, with equality exactly for the rotated slit maps), Theorem 1.3 (the disk bound at every odd order) and Theorem 1.4 (explicit counterexamples at every even order from four on).

The proofs use Lean's three standard axioms, and no mathematical result is taken as given. The two classical results that the argument needs, the exterior area theorem and the existence of the normalized Loewner evolution in the disk, are proved in the folder. For the exact statements and their sources, see [What to read](WHAT_TO_READ.md).

## How to verify

Install Git, Python 3 and elan, the Lean toolchain manager. From the `lean/` directory of a Git checkout, run:

```sh
./scripts/check.sh
```

It downloads Mathlib's build files once, builds the proof, checks the main theorem statements and regenerates the audit, [AUDIT.md](AUDIT.md). Its final line reads `Springer verification passed.` The largest Lean compilation used about 7 GiB of memory with Mathlib already cached.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
