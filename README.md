# Coulomb Fluctuations Reach √(2N) with Macroscopic Electron Jumps in Positive Ions

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/RQCGX.SWCWU  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25451942  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25159022  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01736

## Abstract

We determine the sharp asymptotic scale of particle-number fluctuations in Coulomb grand-canonical optimal transport (GCOT) in every dimension d >= 2, tighten the finite hyperplane bound for d >= 1, and construct macroscopic consecutive electron jumps in clamped all-proton positive molecular ions in R^3. First, any finite-cost Coulomb GCOT optimizer with mean N > 1 satisfies (b-a)^2 <= a+b-2 across supported counts, excluding every triangular pair (C(j,2), C(j+1,2)) (j >= 2) and giving variance bounds (N-1)/2 (integer N) and N/2 - 7/16 (real N), both sharp in d >= 2. Second, coupling an alternating backbone to arcsine-law satellites yields smooth densities whose four separate suprema satisfy u-l, u-N, N-l ~ sqrt(2N) and Var X ~ N/2, closing the gap from N^(log 2/log 6) to sqrt(2N) with constant 1. Third, proton-dimer localization at scale L^(8/15) around individual protons gives 4N-proton ions skipping k-1 ~ sqrt(2N) bound counts (integer coordinates O(N^46)), while an explicit 12-proton ion (L >= 10^60) achieves gap > 0.016/L.

## Files

- `coulomb_fluctuations_positive_ions_v4.pdf` — Preprint PDF (`v4`, 21 pages).
- `coulomb_fluctuations_positive_ions_v4.tex` — LaTeX source (single file, compiles with `pdflatex`).
- `verification/coulomb_check.py`, `verification/verify.log`, `verification/SHA256SUMS` — Standalone zero-dependency Python 3 exact-rational verifier for the finite 12-proton and backbone–satellite certificates
- `coulomb_check_blind.tar.gz`, `coulomb_check_blind.zip` — Self-contained verification archive
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files

The first version (`v1.02`) remains available at tag `v1.02`.

## Reproducing the Exact-Rational Finite Checks

```bash
cd verification
sha256sum -c SHA256SUMS
python3 -I -B coulomb_check.py --test > actual.log && cmp actual.log verify.log
```

This runs in under one second using only the Python 3.9+ standard library and reproduces `verify.log` byte-for-byte.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000033&version=1 ). The one checked statement (the bounds of Theorem 1 for optimal laws on subsets of finitely many distinct sites) is proved unconditionally using only Lean's three standard axioms. Theorem 1 for general intensities, the sharpness of its bounds, Theorems 2, 3, and 4, Lemmas 3.1 and 3.2, and Propositions 1.1 and 4.1 are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in `lean/CLAIM_MAP.tsv` at tag `v2.01`.

## Rights

- Manuscript and verification archive (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:55:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
