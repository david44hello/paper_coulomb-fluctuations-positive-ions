/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Real.Sqrt

/-! # Strict particle-number fluctuations for optimal finite-site Coulomb plans

Consider probability laws on subsets of a finite set of distinct sites
in Euclidean space that minimize mean Coulomb cost at fixed site marginals.
The theorem gives the strict support bound, triangular exclusion, diameter
and variance estimates of Theorem 1 in this setting. The extension to
general Borel intensities and smooth-density attainments are separate.
-/

@[expose] public section
noncomputable section
namespace CoulombPlan

abbrev Config (n : ℕ) := Finset (Fin n)
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {n d : ℕ}

def occ (A : Config n) (i : Fin n) : ℝ := if i ∈ A then 1 else 0

/-- Count each unordered pair of occupied, distinct sites once. -/
def cost (x : Fin n → Space d) (A : Config n) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else occ A i * occ A j / ‖x i - x j‖) / 2

def law (p : Config n → ℝ) : Prop := (∀ A, 0 ≤ p A) ∧ ∑ A, p A = 1

def average (p f : Config n → ℝ) : ℝ := ∑ A, p A * f A

def mean (p : Config n → ℝ) : ℝ := average p (fun A => A.card)

def variance (p : Config n → ℝ) : ℝ :=
  average p (fun A => ((A.card : ℝ) - mean p) ^ 2)

/-- For every cost-minimizing law of mean N > 1 with fixed individual
occupation probabilities, all supported counts are positive. Two counts
a,b satisfy (b−a)² ≤ a+b−2, excluding all consecutive triangular pairs.
The diameter is at most (1+√(8N−7))/2. The variance is at most N/2−7/16
and at most (N−1)/2 for integer N. -/
theorem strict_fluctuations (hd : 1 ≤ d) (x : Fin n → Space d) (hx : Function.Injective x)
    (p : Config n → ℝ) (hp : law p) (hN : 1 < mean p)
    (hopt : ∀ q : Config n → ℝ, law q →
      (∀ i, average q (fun A => occ A i) = average p (fun A => occ A i)) →
      average p (cost x) ≤ average q (cost x)) :
    (∀ A, 0 < p A → 0 < A.card) ∧
    (∀ A B, 0 < p A → 0 < p B →
      ((B.card : ℤ) - A.card) ^ 2 ≤ (A.card : ℤ) + B.card - 2 ∧
      |(B.card : ℝ) - A.card| ≤ (1 + Real.sqrt (8 * mean p - 7)) / 2) ∧
    (∀ j : ℕ, 2 ≤ j → ∀ A B, 0 < p A → 0 < p B →
      A.card = j * (j-1) / 2 → B.card ≠ (j+1) * j / 2) ∧
    variance p ≤ mean p / 2 - 7 / 16 ∧
    ((∃ k : ℤ, (k : ℝ) = mean p) → variance p ≤ (mean p - 1) / 2) := by
  sorry

end CoulombPlan
