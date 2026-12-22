# Cryptographic Timestamp Proof — paper_springer-1951-inverse-coefficients (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_springer-1951-inverse-coefficients (v5)`
- **Proof Package Generated:** `2026-12-22 14:48:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `60191101744c91662806b3a3426a8a377ca6c64685cc82a4e045c199af753894`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 14:48:38 UTC** (signed by DigiCert, serial `0xB52F706256584C467B5FA0382B68CCAB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 14:48 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf` | 485,517 | `aea0636ac3be4a24762d96747669a449e817b4180ea66bd580c406232b7dcb6c` |
| `sec_compare.tex` | 7,537 | `4019b3d5b667f38443ff8464cb41752fc5e184959728a455c56a755077d3cf5c` |
| `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5_source.zip` | 34,803 | `033f8309fc798b21489fb8e2d7aca95770e76187137d7378b19658d8e8742fe8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `60191101744c91662806b3a3426a8a377ca6c64685cc82a4e045c199af753894`) at **`2026-12-22 14:48:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf.tsr` certifies `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf` (SHA-256 `aea0636ac3be4a24762d96747669a449e817b4180ea66bd580c406232b7dcb6c`) at **`2026-12-22 14:48:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `60191101744c91662806b3a3426a8a377ca6c64685cc82a4e045c199af753894`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf.ots` certifies `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf` (SHA-256 `aea0636ac3be4a24762d96747669a449e817b4180ea66bd580c406232b7dcb6c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530474
- **GitHub:** https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530474`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_springer-1951-inverse-coefficients`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_springer-1951-inverse-coefficients (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf` and `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
