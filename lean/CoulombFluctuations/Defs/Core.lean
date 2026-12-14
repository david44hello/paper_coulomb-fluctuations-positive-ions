/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Coulomb Fluctuations and Positive-Ion Electron Jumps

Pure Mathlib definitions shared across the strict hyperplane fluctuation bound,
backbone-satellite arcsine construction, proton-dimer realization, and explicit
twelve-proton positive-ion certificate modules.
-/

@[expose] public section

namespace CoulombFluctuations

noncomputable section

/-! ### 1. Euclidean Geometry and Hyperplane Crossing Sums -/

/-- Standard Euclidean inner product on `ℝ^d`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ k, u k * v k

/-- Squared Euclidean distance on `ℝ^d`. -/
def vecDistSq {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ k, (u k - v k) ^ 2

/-- Euclidean distance on `ℝ^d`. -/
def vecDist {d : ℕ} (u v : Fin d → ℝ) : ℝ := Real.sqrt (vecDistSq u v)

/-- Real sign function taking values in `{-1, 0, 1}`. -/
def signR (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0

/-- Signed Coulomb crossing sum `F(ν, t)` across the hyperplane `⟨ν, x⟩ = t`. -/
def crossSum {d m : ℕ} (x : Fin m → Fin d → ℝ) (s : Fin m → ℝ)
    (ν : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i.1 < j.1 ∧ (vecDot ν (x i) - t) * (vecDot ν (x j) - t) < 0 then
      s i * s j / vecDist (x i) (x j)
    else 0

/-! ### 2. Finite Priced Coulomb Energy and Ising Representation -/

/-- Half-degree price `P_i = (1/2) ∑_{j ≠ i} w_{ij}` on a finite site set. -/
def halfDegPrice {m : ℕ} (w : Fin m → Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, w i j) / 2

/-- Priced pair energy `U_P(S) = ∑_{i < j ∈ S} w_{ij} - ∑_{i ∈ S} P_i`. -/
def pricedEnergy {m : ℕ} (w : Fin m → Fin m → ℝ) (P : Fin m → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, if i.1 < j.1 then w i j else 0) - ∑ i ∈ S, P i

/-- Total weight of edges crossing the cut `(S, Sᶜ)`. -/
def cutWeight {m : ℕ} (w : Fin m → Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w i j

/-- Ising pair interaction `F(s) = ∑_{i < j} w_{ij} s_i s_j`. -/
def isingEnergy {m : ℕ} (w : Fin m → Fin m → ℝ) (s : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * s i * s j else 0

/-- Sum of all unordered pair weights `∑_{i < j} w_{ij}`. -/
def totalPairWeight {m : ℕ} (w : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j else 0

/-- Spin encoding `s_i = 2 · 1_{i ∈ S} - 1 ∈ {-1, 1}` of a subset `S`. -/
def subsetSign {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then 1 else -1

/-! ### 3. Alternating Backbone, Window Decomposition, and Satellite Field -/

/-- Window decomposition weight `A_r = 2 / (r (r² - 1))`. -/
def windowCoeff (r : ℕ) : ℝ := 2 / ((r : ℝ) * ((r : ℝ) ^ 2 - 1))

/-- Alternating backbone reference spin `s^0_i = (-1)^{i+1}` (0-indexed). -/
def bbRef (i : ℕ) : ℝ := (-1 : ℝ) ^ (i + 1)

/-- Local backbone phase `p_i = s^0_i s_i`. -/
def bbPhase {b : ℕ} (s : Fin b → ℝ) (i : Fin b) : ℝ := bbRef i.1 * s i

/-- Backbone Coulomb interaction `F_bb(s) = ∑_{i < j} s_i s_j / (j - i)`. -/
def bbEnergy {b : ℕ} (s : Fin b → ℝ) : ℝ :=
  ∑ i : Fin b, ∑ j : Fin b, if i.1 < j.1 then s i * s j / ((j.1 - i.1 : ℕ) : ℝ) else 0

/-- Zero-extension of a finite backbone sign word to `ℤ`. -/
def bbExt {b : ℕ} (s : Fin b → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then
    if h : n.toNat < b then s ⟨n.toNat, h⟩ else 0
  else 0

/-- Consecutive window sum `∑_{j=0}^{r-1} s_{n+j}` of length `r` starting at `n ∈ ℤ`. -/
def bbWindowSum {b : ℕ} (s : Fin b → ℝ) (r : ℕ) (n : ℤ) : ℝ :=
  ∑ j : Fin r, bbExt s (n + (j.1 : ℤ))

/-- Number of backbone walls `{(i, i+1) | s_i = s_{i+1}}`. -/
def bbWallCount {b : ℕ} (s : Fin b → ℝ) : ℕ :=
  (Finset.univ.filter (fun p : Fin b × Fin b => p.1.1 + 1 = p.2.1 ∧ s p.1 = s p.2)).card

/-- Alternating Gaussian sum `∑_{n ∈ ℤ} (-1)^n exp(-n² v)`. -/
def altGaussian (v : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v)

/-- Poisson-summed reference backbone field integral `β(h)` at height `h > 0`. -/
def betaIntegral (h : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ),
    (Real.exp (-(h ^ 2) * v) / v) *
      ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v)

/-- Backbone-satellite parameter `M(N, δ) = ⌊√(2N / (1 + δ))⌋`. -/
def satParamM (δ N : ℝ) : ℕ := Nat.floor (Real.sqrt (2 * N / (1 + δ)))

/-- Retained satellite count `k(N, ε, δ) = M - 2 ⌈ε M⌉`. -/
def satParamK (ε δ N : ℝ) : ℕ :=
  satParamM δ N - 2 * Nat.ceil (ε * (satParamM δ N : ℝ))

/-! ### 4. Explicit Six-Site Geometry and Twelve-Proton Configuration -/

/-- Six planar sites `A = {(±7/10, 0)}`, `B = {(±17/10, 0)}`, `C = {(0, ±√51/10)}`. -/
def sixSite : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (-(7 : ℝ) / 10, 0)
  | ⟨1, _⟩ => ((7 : ℝ) / 10, 0)
  | ⟨2, _⟩ => (-(17 : ℝ) / 10, 0)
  | ⟨3, _⟩ => ((17 : ℝ) / 10, 0)
  | ⟨4, _⟩ => (0, -Real.sqrt 51 / 10)
  | ⟨5, _⟩ => (0, Real.sqrt 51 / 10)

/-- Embedding of the six planar sites into the `z = 0` plane of `ℝ³`. -/
def sixSite3 (i : Fin 6) : Fin 3 → ℝ
  | ⟨0, _⟩ => (sixSite i).1
  | ⟨1, _⟩ => (sixSite i).2
  | ⟨2, _⟩ => 0

/-- Euclidean distance between two of the six planar sites. -/
def sixDist (i j : Fin 6) : ℝ :=
  Real.sqrt (((sixSite i).1 - (sixSite j).1) ^ 2 + ((sixSite i).2 - (sixSite j).2) ^ 2)

/-- Pairwise Coulomb weight `w_{ij} = |x_i - x_j|⁻¹` (`0` on the diagonal). -/
def sixWeight (i j : Fin 6) : ℝ :=
  if i = j then 0 else (sixDist i j)⁻¹

/-- Site degree `D_i = ∑_{j ≠ i} w_{ij}` for the six-site configuration. -/
def sixDeg (i : Fin 6) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, sixWeight i j

/-- Half-degree priced energy `U(S)` on the six-site configuration. -/
def sixU (S : Finset (Fin 6)) : ℝ :=
  pricedEnergy sixWeight (halfDegPrice sixWeight) S

/-- Two-site inner pair `A = {0, 1}`. -/
def sixSetA : Finset (Fin 6) := {0, 1}

/-- Four-site outer union `B ∪ C = {2, 3, 4, 5}`. -/
def sixSetBC : Finset (Fin 6) := {2, 3, 4, 5}

/-- Nominal dimer separation `R_i = L / (10⁶ - 3 D_i / 2)` for the twelve-proton ion. -/
def twelveDimerSep (L : ℝ) (i : Fin 6) : ℝ :=
  L / ((10 ^ 6 : ℝ) - 3 * sixDeg i / 2)

/-- Perturbed proton position `Y_{i,±} = L x_i ± (1/2) R_i e_3 + η` in `ℝ³`. -/
def twelveProtonPos (L : ℝ) (i : Fin 6) (sgn : ℝ) (η : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => L * sixSite3 i k + (if k.1 = 2 then sgn * twelveDimerSep L i / 2 else 0) + η k

end

end CoulombFluctuations
