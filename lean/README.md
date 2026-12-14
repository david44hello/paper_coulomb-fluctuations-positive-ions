# Strict particle-number fluctuations for optimal finite-site Coulomb plans

See [the paper](https://doi.org/10.5281/zenodo.25159022), Theorem 1 and Section 2.

The [sole comparison](RegistryChallenge.lean) concerns probability laws on subsets of finitely many distinct sites in Euclidean dimension d ≥ 1. The law minimizes expected Coulomb cost at fixed site marginals and has mean count N > 1. Lean proves positivity of each supported count and (b−a)² ≤ a+b−2 for any two supported counts. This excludes consecutive triangular pairs. The diameter is at most (1+√(8N−7))/2 and the variance is at most N/2−7/16, with the stronger bound (N−1)/2 for integer N.

The [guide](WHAT_TO_READ.md) explains the [proof](RegistrySolution.lean) and the 24 supporting declarations. Four supporting applications use explicit input records. General Borel intensities, stronger rigidity on the line, sharpness constructions, asymptotic and quantum results are outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 25 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
