# Springer's 1951 conjecture on inverse coefficients of meromorphic univalent functions

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper & Registry (v6)

- **Paper (v6, 21 pages):** [paper/Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.pdf](paper/Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.pdf)
- **Public LaTeX source (v6):** [tex/Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.tex](tex/Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.tex)
- **Permanent record:** https://mathpreprints.org/OPBVR.WXJRV
- **Hexagon:** https://hexagonmath.org/2611.00925
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24458897
- **Zenodo (v6):** https://doi.org/10.5281/zenodo.25548840
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/main/timestamps)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v3.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000118` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000118&version=1 registers 16 selected statements, the core statements of Theorems 1.2, 1.3, and 1.4, on tag https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v3.03/lean ). All 30 checked statements (Theorems 1.2–1.4, the exterior area theorem, the normalized Loewner representation, and supporting statements) are proved unconditionally using only Lean's three standard axioms.

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.pdf`, v6, 21 pages).
- `tex/` — public LaTeX source for the paper (`Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6.tex`, sections, and figures).
- [lean/](lean/) — the Lean 4 formalization of the paper's three main theorems, the one that is registered on Palomar (the files of tag [`v3.03`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v3.03/lean)). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v4/SHA256SUMS.txt) (170 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:30:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:48:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_springer-1951-inverse-coefficients/blob/main/timestamps/v6/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:55:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
