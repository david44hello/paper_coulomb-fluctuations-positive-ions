# Coulomb Fluctuations Reach √(2N) with Macroscopic Electron Jumps in Positive Ions

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026; registry link added; mathematics unchanged)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25159022](https://doi.org/10.5281/zenodo.25159022) ([v3: 10.5281/zenodo.25451942](https://doi.org/10.5281/zenodo.25451942)) | [Hexagon 2612.01736](https://hexagonmath.org/2612.01736)

## Abstract

We determine the sharp asymptotic scale of particle-number fluctuations in Coulomb grand-canonical optimal transport (GCOT) in every dimension d >= 2, tighten the finite hyperplane bound for d >= 1, and construct macroscopic consecutive electron jumps in clamped all-proton positive molecular ions in R^3. First, any finite-cost Coulomb GCOT optimizer with mean N > 1 satisfies (b-a)^2 <= a+b-2 across supported counts, excluding every triangular pair (C(j,2), C(j+1,2)) (j >= 2) and giving variance bounds (N-1)/2 (integer N) and N/2 - 7/16 (real N), both sharp in d >= 2. Second, coupling an alternating backbone to arcsine-law satellites yields smooth densities whose four separate suprema satisfy u-l, u-N, N-l ~ sqrt(2N) and Var X ~ N/2, closing the gap from N^(log 2/log 6) to sqrt(2N) with constant 1. Third, proton-dimer localization at scale L^(8/15) around individual protons gives 4N-proton ions skipping k-1 ~ sqrt(2N) bound counts (integer coordinates O(N^46)), while an explicit 12-proton ion (L >= 10^60) achieves gap > 0.016/L. The first result for finitely many sites and supporting steps of the other proofs are verified in Lean.

## Files

- `coulomb_fluctuations_positive_ions_v3.pdf` — Preprint PDF (`v3`, 21 pages; MD5 `9ec53b1c9108cf2bdc190b2b2062b6b0`)
- `coulomb_fluctuations_positive_ions_v3.tex` — LaTeX source (`v3`; single file, compiles with `pdflatex`; MD5 `5d10a2e4ef2965e081f16e309234312e`)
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

## Formal Verification Companion

Only the finite-site Coulomb fluctuation theorem (Theorem 1 for finitely many sites) was checked locally with `lake comparator` using `nanoda 0.4.32` (zero custom axioms) and registered on Palomar at [`PALOMAR-2026-12-18-000033`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000033&version=1). Supporting algebraic, analytic, and conditional deduction steps of the other proofs are formalized separately in the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/v2.01/lean) (Apache-2.0).

## Rights

- Manuscript and verification archive (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
