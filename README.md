# Coulomb Fluctuations Reach √(2N) with Macroscopic Electron Jumps in Positive Ions

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.02` (December 13, 2026)

## Abstract

We determine the sharp asymptotic scale of particle-number fluctuations in Coulomb grand-canonical optimal transport (GCOT) in every dimension $d \ge 2$, tighten the finite hyperplane bound for $d \ge 1$, and construct macroscopic consecutive electron jumps in clamped all-proton positive molecular ions in $\mathbb{R}^3$. First, any finite-cost Coulomb GCOT optimizer with mean $N > 1$ satisfies $(b-a)^2 \le a+b-2$ across supported counts, excluding every triangular pair $(\binom{j}{2},\binom{j+1}{2})$ ($j \ge 2$) and giving variance bounds $(N-1)/2$ (integer $N$) and $N/2 - 7/16$ (real $N$), both sharp in $d \ge 2$. Second, coupling an alternating backbone to arcsine-law satellites yields smooth densities whose four separate suprema satisfy $u-\ell, u-N, N-\ell \sim \sqrt{2N}$ and $\mathrm{Var}\,X \sim N/2$, closing the gap from $N^{\log 2/\log 6}$ to $\sqrt{2N}$ with constant $1$. Third, proton-dimer localization at scale $L^{8/15}$ around individual protons gives $4N$-proton ions skipping $k-1 \sim \sqrt{2N}$ bound counts (integer coordinates $O(N^{46})$), while an explicit $12$-proton ion ($L \ge 10^{60}$) achieves gap $> 0.016/L$.

## Files

- `coulomb_fluctuations_S012_v1.02_ceb94550.pdf` — Preprint PDF (`20` pages, `v1.02`)
- `coulomb_fluctuations_S012_v1.02.tex` — LaTeX source (`v1.02`)
- `verification/coulomb_check.py`, `verification/verify.log`, `verification/SHA256SUMS` — Standalone zero-dependency Python 3 exact-rational verifier for the finite 12-proton and backbone–satellite certificates
- `coulomb_check_blind.tar.gz`, `coulomb_check_blind.zip` — Self-contained verification archive

## Reproducing the Exact-Rational Finite Checks

```bash
cd verification
sha256sum -c SHA256SUMS
python3 -I -B coulomb_check.py --test > actual.log && cmp actual.log verify.log
```

This runs in under one second using only the Python 3.9+ standard library and reproduces `verify.log` byte-for-byte.

## Rights

All rights reserved.
