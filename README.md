# Strict particle-number fluctuations for optimal finite-site Coulomb plans

**Can the particle count be three in one outcome and six in another?** For an optimal Coulomb law of mean count above one, the answer is no. The squared gap would be nine, while the bound is seven.

Fix finitely many distinct sites in Euclidean space of any dimension d ≥ 1. A probability law selects a subset. Each pair of occupied sites contributes the reciprocal of its distance to the cost. Minimize expected cost while keeping the occupation probability of each site fixed.

Lean proves the finite-site bounds of [Theorem 1](https://doi.org/10.5281/zenodo.25159022). Write N > 1 for the mean count. Every supported count is positive. For any two such counts a,b,

```text
(b−a)² ≤ a+b−2.
```

This excludes every pair of consecutive triangular numbers starting with (1,3). The support diameter is at most (1+√(8N−7))/2. The variance is at most N/2−7/16 for all N > 1 and at most (N−1)/2 for integer N.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The comparison covers this finite-site theorem only. The general Borel setting, stronger one-dimensional rigidity, sharpness constructions, asymptotics and quantum applications are separate. The [supporting library](lean/CoulombFluctuations/Paper/Statements.lean) includes four deductions with explicit input records.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
