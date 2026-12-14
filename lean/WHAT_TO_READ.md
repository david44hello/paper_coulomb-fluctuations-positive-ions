# Strict particle-number fluctuations for optimal finite-site Coulomb plans

The [statement](RegistryChallenge.lean) and [solution](RegistrySolution.lean) compare one theorem, `CoulombPlan.strict_fluctuations`. It proves the finite-site bounds of [Theorem 1](https://doi.org/10.5281/zenodo.25159022). The [claim map](CLAIM_MAP.tsv) gives line numbers in the [version 1.02 source](https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/v1.02).

## What is optimized

Choose n distinct sites in Euclidean space of dimension d ≥ 1. An outcome A is a subset of the sites, possibly empty. The law p assigns nonnegative weights summing to one. The occupation probability of site i is the sum of p(A) over A containing i. These probabilities determine the intensity measure on the sites. Each occupied pair contributes the reciprocal of its Euclidean distance. The code sums over ordered distinct pairs and divides by two.

Assume the mean count N exceeds one and p minimizes expected cost among laws with the same occupation probabilities. For example, on two distinct sites the law occupying both with certainty meets the hypotheses. Any competing law with both marginals one must also put all its mass on that pair.

## Why equality matters

**Exchange.** For any two outcomes A and B of positive probability, exchange their occupations on an arbitrary set of sites. Move half the smaller probability from each original outcome to its exchanged outcome. The modified law has the same marginals. Taking half also works when the outcomes coincide. Optimality forces the signed sum across the cut to be nonpositive. A site carries sign +1 if only A contains it and −1 if only B contains it. All other sites drop out. Write m for the remaining number of sites and a,b for the original counts.

**Averaging.** Following the exchange method of [Di Marino, Lewin and Nenna](https://doi.org/10.1007/s00205-024-02080-x), cut the sites by a moving hyperplane. For a normal v, the offsets separating a given pair form a half-open interval. Its length is the absolute inner product of v with the difference of the site positions.

Integrate over all v with weight max(0,2−‖v‖). Mathlib's measure preservation for linear isometries and a reflection carrying one unit vector to another show that the weighted integral for a displacement z is a fixed positive constant times ‖z‖. This cancels the Coulomb denominator. The ordered sum over different sites therefore averages to a positive multiple of

```text
(sum of signs)² − sum of squared signs = (a−b)² − m.
```

**Strictness.** The average is nonpositive. If it is zero, continuity forces the offset integral to vanish in every unit direction. For a fixed direction, the cut sum is then zero almost everywhere in the offset. It is locally constant around each offset at which the hyperplane misses the sites. Hence every such crossing sum vanishes.

For m ≥ 2 this contradicts the [sweep theorem](CoulombFluctuations/Proofs/Section2StrictBound.lean). Passing a site in the sweep and comparing directions isolates a reciprocal cancellation equation on each line. Squaring the rational function with the signed simple poles leaves a sum of positive double-pole terms. The signs must alternate, which prevents cancellation at the leftmost pole.

Since m ≤ a+b, the squared gap is strictly below a+b whenever a+b ≥ 2, including m ≤ 1. Parity improves this to **(b−a)² ≤ a+b−2**. The largest count is at least two because N > 1, so pairing it with zero rules out the empty outcome. For consecutive triangular numbers j(j−1)/2 and j(j+1)/2 with j ≥ 2, the squared gap and the sum would both equal j².

## From counts to variance

Let l and u be the smallest and largest counts with positive probability. Applying the strict bound to them gives a diameter at most (1+√(8N−7))/2. For the random count X, summing (X−l)(u−X) ≥ 0 over positive weights gives the finite [Bhatia–Davis inequality](https://doi.org/10.1080/00029890.2000.12005203). Zero weights contribute nothing. With r = u+l−2N the resulting bound is

```text
Var X ≤ (u−N)(N−l) ≤ (N−1)/2 + (r−r²)/4.
```

For real r the correction is at most 1/16, giving N/2−7/16. For integer N, r is an integer and the correction is nonpositive.

## Scope of the library

Finiteness of support is automatic here. The comparison excludes the extension to general Borel intensities, existence of an optimizer, the stronger one-dimensional rigidity statement, sharpness constructions, asymptotics and quantum applications.

The [24 supporting declarations](CoulombFluctuations/Paper/Statements.lean) comprise 16 results under their displayed hypotheses, four abstract consistency witnesses and four deductions from [input records](CoulombFluctuations/Defs/Inputs.lean). The witnesses show those records can be inhabited. They do not construct physical models.

| Supporting deduction | Examples of supplied inputs |
|---|---|
| Theorem 1 | Finite support, endpoint estimates, variance and hyperplane exchange data. The compared proof starts independently from the finite-site law. |
| Theorem 2 | Upper bounds and lower estimates for functions representing four fluctuation suprema. The construction of smooth optimizing densities remains separate. |
| Theorem 3 | A discrete tie, a gap, energy approximations, exclusion of larger counts and quantitative error margins |
| Theorem 4 | Upper and lower energy estimates through count six and exclusion above six. The library separately proves the finite six-site gap. |

## Checking the proof

See [How to verify](README.md) and the [25 axiom probes](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks a declaration export. Its inventory reads the public, server and private parts of split modules.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified` and bundled NanoDa. For a seventh run, pass the generated `export.ndjson.nanoda.json` to standalone NanoDa 0.4.32. These last two runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The probes above list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
