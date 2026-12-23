# Cryptographic Timestamp Proof — paper_coulomb-fluctuations-positive-ions (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_coulomb-fluctuations-positive-ions (v4)`
- **Proof Package Generated:** `2026-12-23 02:55:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `267b54b94c90c95e52a0bee9ff2d3cd024c6b0a5de9284700323928f0eb48dd0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:55:20 UTC** (signed by DigiCert, serial `0xF64C25EB07DA0FF346A65962228604D3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `coulomb_fluctuations_positive_ions_v4_frozen.pdf` | 892,339 | `a88c0f4919b65b56f37dea888d1ba04f3404d2f0141795041d9b37ab9ecf0887` |
| `coulomb_fluctuations_positive_ions_v4.tex` | 103,662 | `184ad3e38d8e9de42709ac84c9f33e7b9788865368dc2a6c56901e411ff72b1b` |
| `coulomb_fluctuations_positive_ions_v4_source.zip` | 35,007 | `4d463c410a914359975e8cb0b2fa7727b0328c45249bfcc89d1feee1dad1abb8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `267b54b94c90c95e52a0bee9ff2d3cd024c6b0a5de9284700323928f0eb48dd0`) at **`2026-12-23 02:55:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `coulomb_fluctuations_positive_ions_v4_frozen.pdf.tsr` certifies `coulomb_fluctuations_positive_ions_v4_frozen.pdf` (SHA-256 `a88c0f4919b65b56f37dea888d1ba04f3404d2f0141795041d9b37ab9ecf0887`) at **`2026-12-23 02:55:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `267b54b94c90c95e52a0bee9ff2d3cd024c6b0a5de9284700323928f0eb48dd0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `coulomb_fluctuations_positive_ions_v4_frozen.pdf.ots` certifies `coulomb_fluctuations_positive_ions_v4_frozen.pdf` (SHA-256 `a88c0f4919b65b56f37dea888d1ba04f3404d2f0141795041d9b37ab9ecf0887`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25451942
- **GitHub:** https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25451942`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `coulomb_fluctuations_positive_ions_v4_frozen.pdf` and `coulomb_fluctuations_positive_ions_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
