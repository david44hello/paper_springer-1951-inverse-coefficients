# Cryptographic Timestamp Proof — paper_springer-1951-inverse-coefficients (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_springer-1951-inverse-coefficients (v6)`
- **Proof Package Generated:** `2026-12-23 01:55:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4bdc5b1470f87da170912484406daeb49b11f63cdfca126c8febd3d5ad9ddd69`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:55:34 UTC** (signed by DigiCert, serial `0xC8D810111445C28CCE7482F2CADE15C7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf` | 485,652 | `c89c9bd7e8573bf3c4a0e7728e87c0b134879141b6a95c53f5c951bb1def7b3b` |
| `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_source.zip` | 34,718 | `d595684a782024f99c982be26330449602a6e16aea7836dff61be64666971568` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4bdc5b1470f87da170912484406daeb49b11f63cdfca126c8febd3d5ad9ddd69`) at **`2026-12-23 01:55:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf.tsr` certifies `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf` (SHA-256 `c89c9bd7e8573bf3c4a0e7728e87c0b134879141b6a95c53f5c951bb1def7b3b`) at **`2026-12-23 01:55:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4bdc5b1470f87da170912484406daeb49b11f63cdfca126c8febd3d5ad9ddd69`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf.ots` certifies `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf` (SHA-256 `c89c9bd7e8573bf3c4a0e7728e87c0b134879141b6a95c53f5c951bb1def7b3b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548840
- **GitHub:** https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548840`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_springer-1951-inverse-coefficients/tree/v6`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_springer-1951-inverse-coefficients`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf` and `Goel_Springer_1951_conjecture_on_inverse_coefficients_settled_v6_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
