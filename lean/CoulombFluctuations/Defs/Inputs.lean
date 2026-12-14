/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# External Analytical Input Records

Explicit premise records separating continuous-space measure-theoretic GCOT,
smooth-density lifting, and three-dimensional quantum IMS localization inputs
from the pure-Mathlib geometric, spectral, and combinatorial core.
-/

@[expose] public section

namespace CoulombFluctuations

noncomputable section

/-- External measure-theoretic hyperplane-averaging inputs for a finite-cost
optimal Coulomb GCOT plan on `ℝ^d` (`d ≥ 1`) with finite particle-number support
`supp`, mean `N > 1`, and Bhatia-Davis variance bound `hVarLe`. -/
structure StrictFluctuationInput where
  d : ℕ
  hd : 1 ≤ d
  N : ℝ
  hN : 1 < N
  supp : Finset ℕ
  hSuppNonempty : supp.Nonempty
  ℓ : ℕ
  u : ℕ
  hℓ_mem : ℓ ∈ supp
  hu_mem : u ∈ supp
  hℓ_le : ∀ n ∈ supp, ℓ ≤ n
  hu_ge : ∀ n ∈ supp, n ≤ u
  hMeanBounds : (ℓ : ℝ) ≤ N ∧ N ≤ (u : ℝ)
  varX : ℝ
  hVarLe : varX ≤ ((u : ℝ) - N) * (N - (ℓ : ℝ))
  /-- For any two supported counts `a, b`, deleting common points yields `m ≤ a + b`
  distinct points (`m ≡ a + b [MOD 2]`) with signs `s_i ∈ {±1}` satisfying
  `(b - a)² ≤ m`, and equality `(b - a)² = m` with `m ≥ 2` forces `F(ν, t) = 0`
  on every hyperplane avoiding the `m` points. -/
  hExchange : ∀ a ∈ supp, ∀ b ∈ supp,
    ∃ (m : ℕ) (x : Fin m → Fin d → ℝ) (s : Fin m → ℝ),
      m ≤ a + b ∧
      m % 2 = (a + b) % 2 ∧
      Function.Injective x ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (m : ℤ) ∧
      (((b : ℤ) - (a : ℤ)) ^ 2 = (m : ℤ) → 2 ≤ m →
        ∀ (ν : Fin d → ℝ) (t : ℝ),
          vecDot ν ν = 1 → (∀ i, vecDot ν (x i) ≠ t) → crossSum x s ν t = 0)

/-- External GCOT smooth-density lifting and upper-bound inputs for the four
separate asymptotic fluctuation suprema in dimension `d ≥ 2`: `hUpperBounds`
supplies the Theorem 1 upper bounds and `hLowerPlan` supplies the numerical
lower bounds implied by existence of two-point `{ℓ, ℓ + k}` optimal plans
(with `Pr(X = ℓ + k) = (N - ℓ)/k`) for the balanced, upper-excursion, and
lower-excursion regimes. -/
structure SharpAsymptoticInput where
  d : ℕ
  hd : 2 ≤ d
  supDiam : ℝ → ℝ
  supUpperExc : ℝ → ℝ
  supLowerExc : ℝ → ℝ
  supVar : ℝ → ℝ
  hUpperBounds : ∀ N : ℝ, 1 < N →
    supDiam N ≤ (1 + Real.sqrt (8 * N - 7)) / 2 ∧
    supUpperExc N ≤ (1 + Real.sqrt (8 * N - 7)) / 2 ∧
    supLowerExc N ≤ (1 + Real.sqrt (8 * N - 7)) / 2 ∧
    supVar N ≤ N / 2 - 7 / 16
  hLowerPlan : ∀ ε δ : ℝ, 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 →
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
      let k := satParamK ε δ N
      ∀ ℓ : ℕ, (ℓ : ℝ) < N → N < ((ℓ + k : ℕ) : ℝ) →
        (|(ℓ : ℝ) - (N - (k : ℝ) / 2)| ≤ 1 / 2 ∨
          (ℓ : ℝ) = (Nat.floor N : ℝ) - 1 ∨
          ((ℓ + k : ℕ) : ℝ) = (Nat.ceil N : ℝ) + 1) →
        (k : ℝ) ≤ supDiam N ∧
        ((N - (ℓ : ℝ)) / (k : ℝ)) * (1 - (N - (ℓ : ℝ)) / (k : ℝ)) * (k : ℝ) ^ 2 ≤ supVar N ∧
        ((ℓ + k : ℕ) : ℝ) - N ≤ supUpperExc N ∧
        N - (ℓ : ℝ) ≤ supLowerExc N

/-- External discrete-gap and 3D quantum IMS localization inputs for a family of
`4N`-proton positive ions with vanishing parameter schedules `ε(N), δ(N) → 0`
and even jump width `k(N) = M(N) - 2 ⌈ε(N) M(N)⌉` where `M(N)` is the largest
even integer at most `√(2N / (1 + δ(N)))`. -/
structure MacroJumpInput where
  N0 : ℕ
  ε : ℕ → ℝ
  δ : ℕ → ℝ
  hε_bounds : ∀ N ≥ N0, 0 < ε N ∧ ε N < 1 / 4
  hδ_bounds : ∀ N ≥ N0, 0 < δ N ∧ δ N < 1
  hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)
  hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0)
  k : ℕ → ℕ
  hK_def : ∀ N ≥ N0,
    let M := 2 * Nat.floor (Real.sqrt (2 * (N : ℝ) / (1 + δ N)) / 2)
    k N = M - 2 * Nat.ceil (ε N * (M : ℝ)) ∧ 2 ≤ k N ∧ k N ≤ 2 * N
  L : ℕ → ℝ
  E : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  mStar : ℕ → ℝ
  gap : ℕ → ℝ
  err : ℕ → ℝ
  badFloor : ℕ → ℝ
  hL_pos : ∀ N ≥ N0, 0 < L N
  hGap_pos : ∀ N ≥ N0, 0 < gap N
  hErr_pos : ∀ N ≥ N0, 0 < err N
  hMStar_nonpos : ∀ N ≥ N0, mStar N ≤ 0
  hU_tie : ∀ N ≥ N0,
    U N (N - k N / 2) = mStar N ∧
    U N (N + k N / 2) = mStar N ∧
    (∀ n ≤ 2 * N, n ≠ N - k N / 2 → n ≠ N + k N / 2 → mStar N + gap N ≤ U N n) ∧
    (∀ n ≤ 2 * N, mStar N ≤ U N n ∧ U N n ≤ 0)
  hGoodExpansion : ∀ N ≥ N0, ∀ n ≤ 2 * N,
    let eL := -(1 / 2 : ℝ) - (L N) ^ (-(4 / 5 : ℝ))
    |E N n - (n : ℝ) * eL - U N n / L N| ≤ err N / L N
  hBadExclusion : ∀ N ≥ N0,
    let eL := -(1 / 2 : ℝ) - (L N) ^ (-(4 / 5 : ℝ))
    ∀ μ : ℝ, |μ - eL| ≤ 2 * err N / ((k N : ℝ) * L N) →
      ∀ n : ℕ, 2 * N < n → badFloor N / L N ≤ E N n - μ * (n : ℝ)
  hMargins : ∀ N ≥ N0,
    2 * err N * (1 + (2 * N : ℝ) / (k N : ℝ)) < gap N ∧
    mStar N + err N + (2 * N : ℝ) * (2 * err N / (k N : ℝ)) < badFloor N ∧
    (-mStar N + 2 * err N) / L N < 1 / 2 + (L N) ^ (-(4 / 5 : ℝ))

/-- External 3D quantum IMS localization and hydrogen quadratic-form inputs for
the explicit twelve-proton positive ion at scale `L ≥ 10⁶⁰`. -/
structure TwelveProtonQuantumInput where
  L : ℝ
  hL : (10 ^ 60 : ℝ) ≤ L
  E : ℕ → ℝ
  hGoodUpper : ∀ n ≤ 6, ∀ S : Finset (Fin 6), S.card = n →
    let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
    E n ≤ (n : ℝ) * eL + (sixU S + 1 / 1000) / L
  hGoodLower : ∀ n ≤ 6, ∃ S : Finset (Fin 6), S.card = n ∧
    let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
    (n : ℝ) * eL + (sixU S - 1 / 1000) / L ≤ E n
  hBadExclusion :
    let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
    ∀ μ : ℝ, |μ - eL| ≤ 1 / L →
      ∀ n : ℕ, 6 < n →
        (-24 + min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4)) / L ≤ E n - μ * (n : ℝ)

end

end CoulombFluctuations
