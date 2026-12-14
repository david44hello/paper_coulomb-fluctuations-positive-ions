/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
public import CoulombFluctuations.Defs.Inputs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic
import CoulombFluctuations.Proofs.Section2StrictBound
import CoulombFluctuations.Proofs.Section3BackboneArcsine
import CoulombFluctuations.Proofs.Section4DimerRealization
import CoulombFluctuations.Proofs.Section5TwelveProton
import CoulombFluctuations.Proofs.Headlines

/-!
# Public Statements for Coulomb Fluctuations and Positive-Ion Electron Jumps

The 24 supporting declarations include four deductions from explicit input structures.
-/

@[expose] public section

namespace CoulombFluctuations

/-! ### Section 2: Strict Finite Fluctuation Bound (Theorem 1) -/

/-- No configuration of `r ≥ 2` distinct real points with `±1` signs satisfies
all `r` collinear reciprocal cancellation equations `∑_{j ≠ i} s_j / (t_j - t_i) = 0`. -/
theorem collinear_sign_sum_contradiction
    {r : ℕ} (hr : 2 ≤ r) (t s : Fin r → ℝ)
    (ht : Function.Injective t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hcancel : ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, s j / (t j - t i) = 0) :
    False :=
  Proofs.collinear_sign_sum_contradiction hr t s ht hs hcancel

/-- Vanishing of the hyperplane crossing sum `F(ν, t)` on all avoiding hyperplanes
implies the sweep identity for every generic direction `ν` and yields a contradiction
for any `m ≥ 2` distinct signed points in `ℝ^d` (`d ≥ 1`). -/
theorem hyperplane_sweep_to_collinear_cancel
    {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (x : Fin m → Fin d → ℝ) (s : Fin m → ℝ)
    (hx : Function.Injective x) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hF : ∀ (ν : Fin d → ℝ) (t : ℝ),
      vecDot ν ν = 1 → (∀ i, vecDot ν (x i) ≠ t) → crossSum x s ν t = 0) :
    (∀ (ν : Fin d → ℝ), vecDot ν ν = 1 →
      Function.Injective (fun i => vecDot ν (x i)) →
      ∀ i : Fin m,
        ∑ j ∈ Finset.univ.erase i,
          s j * signR (vecDot ν (x j) - vecDot ν (x i)) / vecDist (x j) (x i) = 0) ∧
    False :=
  Proofs.hyperplane_sweep_to_collinear_cancel hd hm x s hx hs hF

/-- Parity tightening from `(b - a)² < a + b` to `(b - a)² ≤ a + b - 2`, uniform
exclusion of all triangular pairs `(C(j, 2), C(j+1, 2))` (`j ≥ 2`), worst-case
diameter upper bound `(1 + √(8N - 7)) / 2`, and `ℓ ≥ 2` whenever `u - ℓ ≥ 2`. -/
theorem strict_bound_and_triangular_exclusion :
    (∀ a b : ℕ, 2 ≤ a + b → ((b : ℤ) - (a : ℤ)) ^ 2 < (a + b : ℤ) →
      ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) - 2) ∧
    (∀ j : ℕ, 2 ≤ j →
      let a := j * (j - 1) / 2
      let b := (j + 1) * j / 2
      ((b : ℤ) - (a : ℤ)) ^ 2 = (a + b : ℤ) ∧
      ¬ (((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) - 2)) ∧
    (∀ (ℓ u : ℕ) (N : ℝ), ℓ ≤ u → (ℓ : ℝ) ≤ N → N ≤ (u : ℝ) → 1 < N →
      ((u : ℝ) - (ℓ : ℝ)) ^ 2 ≤ (u : ℝ) + (ℓ : ℝ) - 2 →
      ((u : ℝ) - (ℓ : ℝ) ≤ (1 + Real.sqrt (8 * N - 7)) / 2) ∧
      (2 ≤ u - ℓ → 2 ≤ ℓ)) :=
  Proofs.strict_bound_and_triangular_exclusion

/-- Finite Bhatia-Davis variance inequality, sharp variance bounds `N / 2 - 7 / 16`
(arbitrary real `N > 1`) and `(N - 1) / 2` (integer `N`), and scalar two-point
variance equalities at `N = 5/4` (`{1, 2}`), `N = 3` (`{2, 4}`), and `N = 11/4`
(`{2, 4}`). -/
theorem sharp_variance_bounds_and_attainment :
    (∀ {K : ℕ} (p x : Fin K → ℝ) (ℓ u N : ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∀ i, ℓ ≤ x i ∧ x i ≤ u) → (∑ i, p i * x i = N) →
      ∑ i, p i * (x i - N) ^ 2 ≤ (u - N) * (N - ℓ)) ∧
    (∀ (ℓ u : ℤ) (N V : ℝ), (ℓ : ℝ) ≤ N → N ≤ (u : ℝ) → 1 < N →
      ((u : ℝ) - (ℓ : ℝ)) ^ 2 ≤ (u : ℝ) + (ℓ : ℝ) - 2 →
      V ≤ ((u : ℝ) - N) * (N - (ℓ : ℝ)) →
      V ≤ N / 2 - 7 / 16 ∧ ((∃ n : ℤ, (n : ℝ) = N) → V ≤ (N - 1) / 2)) ∧
    ((1 + Real.sqrt (8 * (5 / 4 : ℝ) - 7)) / 2 < 2 ∧
      (1 / 4 : ℝ) * (1 - 1 / 4) * ((2 : ℝ) - 1) ^ 2 = (5 / 4 : ℝ) / 2 - 7 / 16 ∧
      (1 / 2 : ℝ) * (1 - 1 / 2) * ((4 : ℝ) - 2) ^ 2 = ((3 : ℝ) - 1) / 2 ∧
      (3 / 8 : ℝ) * (1 - 3 / 8) * ((4 : ℝ) - 2) ^ 2 = (11 / 4 : ℝ) / 2 - 7 / 16) :=
  Proofs.sharp_variance_bounds_and_attainment

/-! ### Section 3: Backbone-Satellite Construction and Asymptotic Regimes (Theorem 2) -/

/-- Exact equivalence between half-degree priced Coulomb energy, negative half cut
weight, and Ising spin energy, with complementary subset symmetry. -/
theorem priced_energy_ising_identity
    {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_diag : ∀ i, w i i = 0)
    (S : Finset (Fin m)) :
    pricedEnergy w (halfDegPrice w) S = -(cutWeight w S) / 2 ∧
    pricedEnergy w (halfDegPrice w) S =
      (isingEnergy w (subsetSign S) - totalPairWeight w) / 4 ∧
    pricedEnergy w (halfDegPrice w) (Finset.univ \ S) =
      pricedEnergy w (halfDegPrice w) S :=
  Proofs.priced_energy_ising_identity w hw_sym hw_diag S

/-- Exact odd-inverse-square sum, scale-invariant `(p, q)` integral, exact arcsine
cut integral `∫_{x < z < y} dσ(x) dσ(y) / (y - x) = 1/2` for all `0 < z < 1`, and
discrete rounded cut-sum bound. -/
theorem arcsine_cut_integral_half :
    ((4 / Real.pi ^ 2) * ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 = 1 / 2) ∧
    ((4 / Real.pi ^ 2) *
      ∫ p in Set.Ioo (0 : ℝ) 1, (∫ q in Set.Ioi (1 : ℝ), (1 : ℝ) / (q ^ 2 - p ^ 2)) = 1 / 2) ∧
    (∀ z : ℝ, 0 < z → z < 1 →
      ∫ x in Set.Ioo (0 : ℝ) z,
        (∫ y in Set.Ioo z (1 : ℝ),
          (1 : ℝ) / ((y - x) * Real.pi ^ 2 * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)))) =
        1 / 2) ∧
    (∀ {k : ℕ} (j0 : Fin k) (M b η : ℝ) (a t : Fin k → ℝ) (I : Fin k → Fin k → ℝ),
      0 < M → 0 < b → 0 ≤ η → η < 1 →
      (∀ j l : Fin k, j ≤ j0 → j0 < l →
        a j < a l ∧ 1 / (a l - a j) ≤ M ^ 2 * I j l ∧
        (1 - η) * (b * (a l - a j)) ≤ t l - t j) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ j0),
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => j0 < l), I j l ≤ 1 / 2) →
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ j0),
            ∑ l ∈ Finset.univ.filter (fun l : Fin k => j0 < l), 1 / (t l - t j) ≤
        (1 / (1 - η)) * (M ^ 2 / b)) :=
  Proofs.arcsine_cut_integral_half

/-- Window weights `A_r`, exact telescoping `∑ (r - Δ) A_r = 1/Δ`, nonnegative
window decomposition of backbone excess `F_bb(s) - F_bb(s⁰)`, length-2 lower
bound `(2/3) W`, even-window telescoping `1 - 1/(R+1)`, and combined wall plus
phase-jump lower bound `(γ/6) W + (1 - γ/2) J`. -/
theorem backbone_window_decomposition_and_wall_bound :
    (∀ r : ℕ, 2 ≤ r →
      windowCoeff r = 1 / ((r : ℝ) - 1) - 2 / (r : ℝ) + 1 / ((r : ℝ) + 1) ∧
      0 < windowCoeff r) ∧
    (∀ Δ : ℕ, 1 ≤ Δ →
      HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * windowCoeff (Δ + k + 1)) (1 / (Δ : ℝ))) ∧
    (∀ (b : ℕ) (s : Fin b → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∀ (m : ℕ) (n : ℤ),
        0 ≤ (bbWindowSum s (m + 2) n) ^ 2 -
            (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2) ∧
      HasSum
        (fun m : ℕ =>
          (1 / 2 : ℝ) * windowCoeff (m + 2) *
            ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
              ((bbWindowSum s (m + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2))
        (bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) ∧
      (2 / 3 : ℝ) * (bbWallCount s : ℝ) ≤
        bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) ∧
    (∀ M : ℕ,
      ∑ m ∈ Finset.range M, (2 : ℝ) / (((2 * (m + 1) : ℕ) : ℝ) ^ 2 - 1) =
        1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) ∧
    (∀ (b k' M : ℕ) (γ : ℝ) (s : Fin b → ℝ) (t : Fin k' → Fin b),
      (∀ i, s i = 1 ∨ s i = -1) →
      0 < γ → γ < 1 → 1 ≤ M → 1 / ((2 * M + 1 : ℕ) : ℝ) < γ / 4 →
      StrictMono t →
      (∀ (j : Fin k') (p : Fin b × Fin b),
        p.1.1 + 1 = p.2.1 → s p.1 = s p.2 →
        2 * M ≤ Int.natAbs (((t j).1 : ℤ) - (p.1.1 : ℤ)) ∧
        2 * M ≤ Int.natAbs (((t j).1 : ℤ) - (p.2.1 : ℤ))) →
      let J :=
        (Finset.univ.filter (fun p : Fin k' × Fin k' =>
          p.1.1 + 1 = p.2.1 ∧ bbPhase s (t p.1) ≠ bbPhase s (t p.2))).card
      (γ / 6) * (bbWallCount s : ℝ) + (1 - γ / 2) * (J : ℝ) ≤
        bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) :=
  Proofs.backbone_window_decomposition_and_wall_bound

/-- Alternating Gaussian Poisson summation, strict positivity and quantitative
lower bound `(log 2) exp(-(2 + π²/4) h) ≤ β(h)`, backbone-satellite phase
decomposition, and Step 4 strict energy gap for `W + Q ≥ 1`. -/
theorem backbone_satellite_field_and_combined_excess :
    (∀ v : ℝ, 0 < v →
      altGaussian v =
        Real.sqrt (Real.pi / v) *
          ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) ∧
      0 < altGaussian v) ∧
    (∀ h : ℝ, 0 < h →
      0 < betaIntegral h ∧
      Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h) ≤ betaIntegral h) ∧
    (∀ (b : ℕ) (s : Fin b → ℝ) (f : ℤ → ℝ) (t : Fin b),
      (∀ i, s i = 1 ∨ s i = -1) →
      ∑ i : Fin b, s i * f ((i.1 : ℤ) - (t.1 : ℤ)) =
        bbPhase s t * (∑ i : Fin b, bbRef i.1 * f ((i.1 : ℤ) - (t.1 : ℤ))) +
        ∑ i : Fin b, bbRef i.1 * (bbPhase s i - bbPhase s t) * f ((i.1 : ℤ) - (t.1 : ℤ))) ∧
    (∀ (γ β h ε₁ ε₂ η Fbb Fbs Fss : ℝ) (W J Q : ℕ),
      0 < γ → 0 < β → 0 < h → 24 / γ < h →
      0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ η →
      ε₁ + 2 * η < γ / 6 - 2 / h → ε₂ < γ / 2 → 2 * η < β →
      (γ / 6) * (W : ℝ) + (1 - γ / 2) * (J : ℝ) ≤ Fbb →
      β * (Q : ℝ) - (2 / h + ε₁) * (W : ℝ) ≤ Fbs →
      -(1 - γ + ε₂) * (J : ℝ) - 2 * η * ((W : ℝ) + (Q : ℝ)) ≤ Fss →
      0 ≤ Fbb + Fbs + Fss ∧ (1 ≤ W + Q → 0 < Fbb + Fbs + Fss)) :=
  Proofs.backbone_satellite_field_and_combined_excess

/-- Proportional-thinning cost-drop identity and strict optimality criterion,
multi-occupancy repulsion lower bound, and asymptotic convergence of `k / √(2N)`
and variance/excursion regimes. -/
theorem smoothing_thinning_and_asymptotic_regimes :
    (∀ mStar g θ τ pPlus pMinus : ℝ,
      0 < g → 0 < θ → θ < 1 → 0 < τ → 2 * τ < g * min θ (1 - θ) →
      0 ≤ pPlus → pPlus ≤ θ → 0 ≤ pMinus → pMinus ≤ 1 - θ →
      let t := min (pPlus / θ) (pMinus / (1 - θ))
      let q := 1 - t
      0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q ∧
      q * (mStar + τ) - (q * (mStar - τ) + q * min θ (1 - θ) * g) =
        -q * (g * min θ (1 - θ) - 2 * τ) ∧
      (0 < q → q * (mStar + τ) < q * (mStar - τ) + q * min θ (1 - θ) * g) ∧
      (q = 0 ↔ pPlus = θ ∧ pMinus = 1 - θ)) ∧
    (∀ {m : ℕ} (n : Fin m → ℕ) (r Pmax : ℝ),
      0 < r → 0 ≤ Pmax → Pmax ≤ 1 / (2 * r) →
      let nEx : ℕ := ∑ i, (n i - 1)
      (1 / (2 * r) - Pmax) * (nEx : ℝ) - (m : ℝ) * Pmax ≤
        (∑ i, ((n i * (n i - 1) / 2 : ℕ) : ℝ) / (2 * r)) -
          Pmax * ((m : ℝ) + (nEx : ℝ))) ∧
    (∀ ε δ : ℝ, 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 →
      Filter.Tendsto
        (fun N : ℝ => (satParamK ε δ N : ℝ) / Real.sqrt (2 * N))
        Filter.atTop (nhds ((1 - 2 * ε) / Real.sqrt (1 + δ)))) ∧
    (∀ (k : ℕ) (θ : ℝ), 0 < k → |θ - 1 / 2| ≤ 1 / (2 * (k : ℝ)) →
      (k : ℝ) ^ 2 / 4 - 1 / 4 ≤ θ * (1 - θ) * (k : ℝ) ^ 2) :=
  Proofs.smoothing_thinning_and_asymptotic_regimes

/-! ### Section 4: Programmable Dimer Realization and Quantitative Scaling (Prop 4.1, Thm 3, Prop 1.1) -/

/-- Quadratic partition-of-unity gradient bound, exact dimer partner reciprocal
expansion, remote dimer dipole cancellation in `ℝ³`, and uniform extra-occupation
grand-energy exclusion bound. -/
theorem dimer_taylor_and_ims_budget :
    (∀ T r : ℝ, 0 < T →
      let φ := (Real.pi / 2) * ((r - T) / T)
      Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 ∧
      (1 / 2 : ℝ) * ((Real.pi / (2 * T) * Real.sin φ) ^ 2 +
        (Real.pi / (2 * T) * Real.cos φ) ^ 2) = Real.pi ^ 2 / (8 * T ^ 2)) ∧
    (∀ L D_i P_i : ℝ, 0 < L →
      let d_i := 2 * D_i - P_i
      let R_i := L ^ (4 / 5 : ℝ) + d_i * L ^ (3 / 5 : ℝ)
      let e_L := -(1 / 2 : ℝ) - L ^ (-(4 / 5 : ℝ))
      0 < R_i →
      -(1 / 2 : ℝ) - 1 / R_i - 2 * D_i / L =
        e_L - P_i / L -
          d_i ^ 2 / (L ^ (6 / 5 : ℝ) * (1 + d_i * L ^ (-(1 / 5 : ℝ))))) ∧
    (∀ z v : Fin 3 → ℝ, 0 < vecDist z 0 → vecDist v 0 ≤ vecDist z 0 / 2 →
      |1 / vecDist (fun k => z k - v k) 0 +
       1 / vecDist (fun k => z k + v k) 0 -
       2 / vecDist z 0| ≤
        16 * vecDist v 0 ^ 2 / vecDist z 0 ^ 3) ∧
    (∀ {m : ℕ} (nSite : Fin m → ℕ) (nExt : ℕ) (L C' : ℝ),
      0 < L → 0 ≤ C' → 0 ≤ L ^ (-(4 / 5 : ℝ)) / 2 - C' / L →
      m < nExt + ∑ i, nSite i →
      -(m : ℝ) * C' / L + min (1 / 3 : ℝ) (L ^ (-(4 / 5 : ℝ)) / 2 - C' / L) ≤
        (nExt : ℝ) * (1 / 3 : ℝ) +
        ∑ i, (((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) * (L ^ (-(4 / 5 : ℝ)) / 2) -
              (nSite i : ℝ) * (C' / L))) :=
  Proofs.dimer_taylor_and_ims_budget

/-- General discrete-to-quantum chord-tie, strict skipped-count grand-energy margin,
and strictly decreasing sector-energy (`E(n) < E(n - 1)`) criterion. -/
theorem macro_jump_chord_and_binding_criterion
    (m ℓ u : ℕ) (L eL mStar g err badFloor : ℝ) (E U : ℕ → ℝ)
    (hℓu : ℓ < u) (hum : u ≤ m) (hL : 0 < L) (hg : 0 < g) (herr : 0 < err)
    (hU_tie : U ℓ = mStar ∧ U u = mStar)
    (hU_gap : ∀ n ≤ m, n ≠ ℓ → n ≠ u → mStar + g ≤ U n)
    (hU_range : ∀ n ≤ m, mStar ≤ U n ∧ U n ≤ 0)
    (hGood : ∀ n ≤ m, |E n - (n : ℝ) * eL - U n / L| ≤ err / L)
    (hBad : ∀ μ : ℝ, |μ - eL| ≤ 2 * err / (((u - ℓ : ℕ) : ℝ) * L) →
      ∀ n : ℕ, m < n → badFloor / L ≤ E n - μ * (n : ℝ))
    (hMarginGood : 2 * err * (1 + (m : ℝ) / ((u - ℓ : ℕ) : ℝ)) < g)
    (hMarginBad : mStar + err + (m : ℝ) * (2 * err / ((u - ℓ : ℕ) : ℝ)) < badFloor)
    (hMarginBind : (-mStar + 2 * err) / L < -eL) :
    let μL := (E u - E ℓ) / ((u - ℓ : ℕ) : ℝ)
    |μL - eL| ≤ 2 * err / (((u - ℓ : ℕ) : ℝ) * L) ∧
    E ℓ - μL * (ℓ : ℝ) = E u - μL * (u : ℝ) ∧
    (∀ n : ℕ, n ≠ ℓ → n ≠ u → E ℓ - μL * (ℓ : ℝ) < E n - μL * (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ m → E n < E (n - 1)) :=
  Proofs.macro_jump_chord_and_binding_criterion m ℓ u L eL mStar g err badFloor E U
    hℓu hum hL hg herr hU_tie hU_gap hU_range hGood hBad hMarginGood hMarginBad hMarginBind

/-- Quantitative parameter scaling for integer nuclear coordinates `O(N^46)`:
Poisson exponent `< 1/4`, `N^{-1/4}` field lower bound, height-wall dominance
`2/h < γ/6`, good-pattern error `O(m^{-2})`, excess penalty `m^9 / 2`, and
coordinate scale `m L = m^{46}`. -/
theorem quantitative_integer_coordinate_scaling :
    ((2 + Real.pi ^ 2 / 4) / 20 < 1 / 4) ∧
    (∀ N : ℝ, 2 ≤ N →
      Real.log 2 * N ^ (-(1 / 4 : ℝ)) ≤
        Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * (Real.log N / 20))) ∧
    (∀ lam : ℝ, 280 ≤ lam →
      let δ := 2048 / lam
      let γ := δ / (1 + δ)
      let h := lam / 20
      2 / h < γ / 6) ∧
    (∀ m : ℝ, 1 ≤ m →
      let L := m ^ (45 : ℝ)
      m * L ^ (-(1 / 15 : ℝ)) = m ^ (-(2 : ℝ)) ∧
      m ^ (3 : ℝ) * L ^ (-(1 / 5 : ℝ)) = m ^ (-(6 : ℝ)) ∧
      m * L = m ^ (46 : ℝ) ∧
      L ^ (1 / 5 : ℝ) / 2 = m ^ (9 : ℝ) / 2) :=
  Proofs.quantitative_integer_coordinate_scaling

/-! ### Section 5: Explicit Twelve-Proton Positive-Ion Certificate (Theorem 4) -/

/-- Exact pairwise distances (`≥ 1`), exact Coulomb weights and rational upper
bounds, degree ceiling `D_i ≤ 5`, exact minimum `U(A) = U(B ∪ C) = -41/12`, and
strict gap `U(S) > -41/12 + 18/1000` over all 62 non-optimal subsets of `Fin 6`. -/
theorem six_site_exact_weights_and_gap :
    (∀ i j : Fin 6, i ≠ j → 1 ≤ sixDist i j) ∧
    (sixWeight 0 1 = 5 / 7 ∧ sixWeight 2 3 = 5 / 17 ∧
      sixWeight 4 5 = 5 / Real.sqrt 51 ∧ sixWeight 0 2 = 1 ∧
      sixWeight 0 3 = 5 / 12 ∧ sixWeight 0 4 = 1 ∧
      sixWeight 2 4 = Real.sqrt (5 / 17)) ∧
    (sixWeight 0 1 < 7143 / 10000 ∧ sixWeight 2 3 < 2942 / 10000 ∧
      sixWeight 4 5 < 7002 / 10000 ∧ sixWeight 2 4 < 5424 / 10000) ∧
    (∀ i : Fin 6, sixDeg i ≤ 5) ∧
    (sixU sixSetA = -(41 : ℝ) / 12 ∧ sixU sixSetBC = -(41 : ℝ) / 12) ∧
    (∀ S : Finset (Fin 6), S ≠ sixSetA → S ≠ sixSetBC →
      -(41 : ℝ) / 12 + 18 / 1000 < sixU S) ∧
    (∀ S : Finset (Fin 6), -(41 : ℝ) / 12 ≤ sixU S ∧ sixU S ≤ 0) :=
  Proofs.six_site_exact_weights_and_gap

/-- Exact geometric separation, pairwise disjointness of the twelve `2T`-balls,
partner-proton and remote-dimer reciprocal distance error bounds, localization
and hydrogen tail bounds, and total `1/1000` good-sector budget for `L ≥ 10⁶⁰`. -/
theorem twelve_proton_geometry_and_error_budget
    (L : ℝ) (hL : (10 ^ 60 : ℝ) ≤ L) :
    let T := L ^ (2 / 3 : ℝ)
    let B0 : ℝ := 10 ^ 6
    (T / L ≤ (10 : ℝ) ^ (-20 : ℤ) ∧ L / T ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ i : Fin 6, L / B0 ≤ twelveDimerSep L i ∧ twelveDimerSep L i < 2 * L / B0) ∧
    (∀ (i j : Fin 6) (s₁ s₂ : ℝ) (η₁ η₂ : Fin 3 → ℝ),
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      (i ≠ j ∨ s₁ ≠ s₂) →
      4 * T < vecDist (twelveProtonPos L i s₁ η₁) (twelveProtonPos L j s₂ η₂)) ∧
    (∀ (i : Fin 6) (s : ℝ) (η₁ η₂ y : Fin 3 → ℝ),
      (s = 1 ∨ s = -1) → vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      vecDist y (twelveProtonPos L i s η₁) ≤ 2 * T →
      |1 / vecDist y (twelveProtonPos L i (-s) η₂) - 1 / twelveDimerSep L i| ≤
        6 * (10 : ℝ) ^ (-8 : ℤ) / L) ∧
    (∀ (i j : Fin 6) (s₁ s₂ : ℝ) (η₁ η₂ y₁ y₂ : Fin 3 → ℝ),
      i ≠ j → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      vecDist y₁ (twelveProtonPos L i s₁ η₁) ≤ 2 * T →
      vecDist y₂ (twelveProtonPos L j s₂ η₂) ≤ 2 * T →
      |1 / vecDist y₁ y₂ - sixWeight i j / L| < 4 * (10 : ℝ) ^ (-6 : ℤ) / L) ∧
    (Real.pi ^ 2 / 8 < 2 ∧ 13 * Real.exp (-4) < 1 / 2 ∧
      6 * (5 * (10 : ℝ) ^ (-5 : ℤ)) + 15 * (4 * (10 : ℝ) ^ (-6 : ℤ)) < (1 : ℝ) / 1000) :=
  Proofs.twelve_proton_geometry_and_error_budget L hL

/-- Twelve-proton sector-energy certificate: given `1/(1000 L)` good-sector bounds
and uniform bad-sector exclusion for `L ≥ 10⁶⁰`, deduces `E(3) - (E(2)+E(4))/2 > 0.016/L`,
unique minimizers `{2, 4}` at `μ_* = (E(4)-E(2))/2`, and `E(n) < E(n-1)` for `1 ≤ n ≤ 6`. -/
theorem twelve_proton_sector_and_gap_certificate
    (L : ℝ) (hL : (10 ^ 60 : ℝ) ≤ L) (E : ℕ → ℝ)
    (hGoodUpper : ∀ n ≤ 6, ∀ S : Finset (Fin 6), S.card = n →
      let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
      E n ≤ (n : ℝ) * eL + (sixU S + 1 / 1000) / L)
    (hGoodLower : ∀ n ≤ 6, ∃ S : Finset (Fin 6), S.card = n ∧
      let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
      (n : ℝ) * eL + (sixU S - 1 / 1000) / L ≤ E n)
    (hBad :
      let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
      ∀ μ : ℝ, |μ - eL| ≤ 1 / L →
        ∀ n : ℕ, 6 < n →
          (-24 + min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4)) / L ≤ E n - μ * (n : ℝ)) :
    let eL := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
    let μStar := (E 4 - E 2) / 2
    E 3 - (E 2 + E 4) / 2 > 16 / (1000 * L) ∧
    |μStar - eL| ≤ 1 / (1000 * L) ∧
    E 2 - μStar * 2 = E 4 - μStar * 4 ∧
    (∀ n : ℕ, n ≠ 2 → n ≠ 4 → E 2 - μStar * 2 < E n - μStar * (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 6 → E n < E (n - 1)) :=
  Proofs.twelve_proton_sector_and_gap_certificate L hL E hGoodUpper hGoodLower hBad

/-- Exact algebraic particle-vacancy duality identity relating occupied-site
Coulomb energy plus nuclear repulsion and site attraction to vacancy repulsion. -/
theorem particle_vacancy_ten_proton_duality
    {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_diag : ∀ i, w i i = 0)
    (S : Finset (Fin m)) :
    let n : Fin m → ℝ := fun i => if i ∈ S then 1 else 0
    let D : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, w i j
    (∀ i j, (1 - n i) * (1 - n j) = 1 - n i - n j + n i * n j) ∧
    totalPairWeight w +
      (∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * n i * n j else 0) -
      ∑ i : Fin m, D i * n i =
      ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * (1 - n i) * (1 - n j) else 0 :=
  Proofs.particle_vacancy_ten_proton_duality w hw_sym hw_diag S

/-! ### Non-Vacuity Consistency Witnesses -/

/-- Consistency witness inhabiting `StrictFluctuationInput` with `d = 2`, `N = 3`,
support `{2, 4}`, and sharp variance `Var X = 1 = (N - 1)/2`. -/
theorem nv_strict_fluctuation_input : Nonempty StrictFluctuationInput :=
  Proofs.nv_strict_fluctuation_input

/-- Consistency witness inhabiting `SharpAsymptoticInput` in dimension `d = 2`. -/
theorem nv_sharp_asymptotic_input : Nonempty SharpAsymptoticInput :=
  Proofs.nv_sharp_asymptotic_input

/-- Consistency witness inhabiting `MacroJumpInput`. -/
theorem nv_macro_jump_input : Nonempty MacroJumpInput :=
  Proofs.nv_macro_jump_input

/-- Consistency witness inhabiting `TwelveProtonQuantumInput` at `L = 10⁶⁰`. -/
theorem nv_twelve_proton_quantum_input : Nonempty TwelveProtonQuantumInput :=
  Proofs.nv_twelve_proton_quantum_input

/-! ### Conditional Headline Applications (Theorems 1–4) -/

/-- Theorem 1 (conditional on `StrictFluctuationInput`): proves every supported
count is positive, `(b - a)² ≤ a + b - 2` across supported counts, exclusion of
all triangular pairs `(C(j, 2), C(j+1, 2))` (`j ≥ 2`), diameter bound
`(1 + √(8N - 7))/2`, and sharp variance bounds `N/2 - 7/16` (real `N`) and
`(N - 1)/2` (integer `N`). -/
theorem thm_1_strict_fluctuation_and_variance (I : StrictFluctuationInput) :
    (∀ n ∈ I.supp, 1 ≤ n) ∧
    (∀ a ∈ I.supp, ∀ b ∈ I.supp, ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) - 2) ∧
    (∀ j : ℕ, 2 ≤ j → ¬ (j * (j - 1) / 2 ∈ I.supp ∧ (j + 1) * j / 2 ∈ I.supp)) ∧
    ((I.u : ℝ) - (I.ℓ : ℝ) ≤ (1 + Real.sqrt (8 * I.N - 7)) / 2) ∧
    I.varX ≤ I.N / 2 - 7 / 16 ∧
    ((∃ n : ℤ, (n : ℝ) = I.N) → I.varX ≤ (I.N - 1) / 2) :=
  Proofs.thm_1_strict_fluctuation_and_variance I

/-- Theorem 2 (conditional on `SharpAsymptoticInput`): proves all four exact
asymptotic limits `sup(u - ℓ)/√(2N) → 1`, `sup(u - N)/√(2N) → 1`,
`sup(N - ℓ)/√(2N) → 1`, and `sup(Var X)/(N/2) → 1` as real `N → ∞`. -/
theorem thm_2_sharp_asymptotic_constants (I : SharpAsymptoticInput) :
    Filter.Tendsto (fun N : ℝ => I.supDiam N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supUpperExc N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supLowerExc N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supVar N / (N / 2)) Filter.atTop (nhds 1) :=
  Proofs.thm_2_sharp_asymptotic_constants I

/-- Theorem 3 (conditional on `MacroJumpInput`): proves unique tied minimizers
`ℓ = N - k/2` and `u = N + k/2` at `μ_L`, strict chord skipping for all
`k - 1` intermediate counts, `E(n) < E(n - 1)` for `1 ≤ n ≤ 2N`, and both
`k(N)/√(2N) → 1` and `(k(N) - 1)/√(2N) → 1` from the vanishing schedule
`ε(N), δ(N) → 0`. -/
theorem thm_3_macroscopic_positive_ion_jump (I : MacroJumpInput) :
    (∀ N ≥ I.N0,
      let ℓ := N - I.k N / 2
      let u := N + I.k N / 2
      let μL := (I.E N u - I.E N ℓ) / ((u - ℓ : ℕ) : ℝ)
      I.E N ℓ - μL * (ℓ : ℝ) = I.E N u - μL * (u : ℝ) ∧
      (∀ n : ℕ, n ≠ ℓ → n ≠ u → I.E N ℓ - μL * (ℓ : ℝ) < I.E N n - μL * (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → I.E N n < I.E N (n - 1))) ∧
    Filter.Tendsto
      (fun N : ℕ => (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun N : ℕ => ((I.k N - 1 : ℕ) : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 1) :=
  Proofs.thm_3_macroscopic_positive_ion_jump I

/-- Theorem 4 (conditional on `TwelveProtonQuantumInput`): proves the explicit
twelve-proton nonconvexity gap `E(3) - (E(2) + E(4))/2 > 0.016/L`, unique
minimizers `{2, 4}` at `μ_* = (E(4) - E(2))/2`, and `E(n) < E(n - 1)` for
`1 ≤ n ≤ 6`. -/
theorem thm_4_twelve_proton_certificate (I : TwelveProtonQuantumInput) :
    let μStar := (I.E 4 - I.E 2) / 2
    I.E 3 - (I.E 2 + I.E 4) / 2 > 16 / (1000 * I.L) ∧
    I.E 2 - μStar * 2 = I.E 4 - μStar * 4 ∧
    (∀ n : ℕ, n ≠ 2 → n ≠ 4 → I.E 2 - μStar * 2 < I.E n - μStar * (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 6 → I.E n < I.E (n - 1)) :=
  Proofs.thm_4_twelve_proton_certificate I

end CoulombFluctuations
