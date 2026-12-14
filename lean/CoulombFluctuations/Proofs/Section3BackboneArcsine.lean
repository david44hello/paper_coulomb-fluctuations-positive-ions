/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Backbone-Satellite Arcsine Construction, Window Decomposition, and Asymptotic Regimes

Pure Mathlib proofs of the half-degree Ising identity, exact scale-invariant arcsine
cut integral, nonnegative backbone window decomposition and wall/phase-jump lower bounds,
alternating Gaussian Poisson summation and satellite field lower bound, proportional-thinning
smoothing algebra, and asymptotic fluctuation regimes.
-/

@[expose] public section

namespace CoulombFluctuations.Proofs

noncomputable section

/-! ### 1. Priced Energy and Ising Equivalence -/

private lemma sum_strict_lt_double {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hf_sym : ∀ i j, f i j = f j i) (hf_diag : ∀ i, f i i = 0)
    (S : Finset (Fin m)) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if i.1 < j.1 then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, f i j := by
  have hswap :
      ∑ i ∈ S, ∑ j ∈ S, (if i.1 < j.1 then f i j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, (if j.1 < i.1 then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h : j.1 < i.1
    · simp only [h, ↓reduceIte, hf_sym j i]
    · simp only [h, ↓reduceIte]
  have hadd :
      (∑ i ∈ S, ∑ j ∈ S, if i.1 < j.1 then f i j else 0) +
        (∑ i ∈ S, ∑ j ∈ S, if j.1 < i.1 then f i j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hnot : ¬ (j.1 < i.1) := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceIte, add_zero]
    · have hij : i = j := Fin.ext heq
      subst hij
      simp only [lt_irrefl, ↓reduceIte, add_zero, hf_diag]
    · have hnot : ¬ (i.1 < j.1) := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceIte, zero_add]
  linarith

theorem priced_energy_ising_identity
    {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_diag : ∀ i, w i i = 0)
    (S : Finset (Fin m)) :
    pricedEnergy w (halfDegPrice w) S = -(cutWeight w S) / 2 ∧
    pricedEnergy w (halfDegPrice w) S =
      (isingEnergy w (subsetSign S) - totalPairWeight w) / 4 ∧
    pricedEnergy w (halfDegPrice w) (Finset.univ \ S) =
      pricedEnergy w (halfDegPrice w) S := by
  have hpair_S :
      ∑ i ∈ S, ∑ j ∈ S, (if i.1 < j.1 then w i j else 0) =
        (∑ i ∈ S, ∑ j ∈ S, w i j) / 2 := by
    linarith [sum_strict_lt_double w hw_sym hw_diag S]
  have hdeg : ∀ i : Fin m,
      ∑ j ∈ Finset.univ.erase i, w i j = ∑ j ∈ S, w i j + ∑ j ∈ Finset.univ \ S, w i j := by
    intro i
    have h1 : ∑ j ∈ Finset.univ.erase i, w i j = ∑ j : Fin m, w i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => w i j) (Finset.mem_univ i), hw_diag,
        zero_add]
    rw [h1]
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have hU_cut : pricedEnergy w (halfDegPrice w) S = -(cutWeight w S) / 2 := by
    unfold pricedEnergy halfDegPrice cutWeight
    rw [hpair_S]
    have hsum_P :
        ∑ i ∈ S, (∑ j ∈ Finset.univ.erase i, w i j) / 2 =
          (∑ i ∈ S, ∑ j ∈ S, w i j) / 2 + (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w i j) / 2 := by
      simp_rw [hdeg, add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    linarith
  have hcut_sym : cutWeight w (Finset.univ \ S) = cutWeight w S := by
    unfold cutWeight
    have hsdiff : Finset.univ \ (Finset.univ \ S) = S := by
      ext x; simp
    rw [hsdiff, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hw_sym j i))
  have hU_ising :
      pricedEnergy w (halfDegPrice w) S =
        (isingEnergy w (subsetSign S) - totalPairWeight w) / 4 := by
    rw [hU_cut]
    let g : Fin m → Fin m → ℝ := fun i j => w i j * (subsetSign S i * subsetSign S j - 1)
    have hg_sym : ∀ i j, g i j = g j i := by
      intro i j; dsimp only [g]; rw [hw_sym i j]; ring
    have hg_diag : ∀ i, g i i = 0 := by
      intro i; dsimp only [g]; rw [hw_diag i, zero_mul]
    have hdiff_eq :
        isingEnergy w (subsetSign S) - totalPairWeight w =
          ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then g i j else 0 := by
      unfold isingEnergy totalPairWeight
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : i.1 < j.1
      · simp only [h, ↓reduceIte, g]; ring
      · simp only [h, ↓reduceIte, sub_self]
    have h2 : 2 * (isingEnergy w (subsetSign S) - totalPairWeight w) =
        ∑ i : Fin m, ∑ j : Fin m, g i j := by
      rw [hdiff_eq]
      exact sum_strict_lt_double g hg_sym hg_diag Finset.univ
    have hsplit : ∀ f : Fin m → ℝ, ∑ i : Fin m, f i = ∑ i ∈ S, f i + ∑ i ∈ Finset.univ \ S, f i := by
      intro f
      have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
      have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have htot : ∑ i : Fin m, ∑ j : Fin m, g i j = -4 * cutWeight w S := by
      rw [hsplit (fun i => ∑ j : Fin m, g i j)]
      have hSS : ∑ i ∈ S, ∑ j ∈ S, g i j = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
        simp only [g, subsetSign, hi, hj, ↓reduceIte]; ring
      have hCC : ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
        have hi' : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hj' : j ∉ S := (Finset.mem_sdiff.mp hj).2
        simp only [g, subsetSign, hi', hj', ↓reduceIte]; ring
      have hSC : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g i j = -2 * cutWeight w S := by
        unfold cutWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' : j ∉ S := (Finset.mem_sdiff.mp hj).2
        simp only [g, subsetSign, hi, hj', ↓reduceIte]; ring
      have hCS : ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g i j = -2 * cutWeight w S := by
        have h1 : ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g i j =
            ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ (Finset.univ \ S), g i j := by
          have hsdiff : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
          rw [hsdiff]
        have h2' : ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g i j = -2 * cutWeight w (Finset.univ \ S) := by
          unfold cutWeight
          have hsdiff : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
          rw [hsdiff, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hi' : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp only [g, subsetSign, hi', hj, ↓reduceIte]; ring
        rw [h2', hcut_sym]
      have hA : ∑ i ∈ S, ∑ j : Fin m, g i j = -2 * cutWeight w S := by
        simp_rw [hsplit (fun j => g _ j), Finset.sum_add_distrib, hSS, zero_add, hSC]
      have hB : ∑ i ∈ Finset.univ \ S, ∑ j : Fin m, g i j = -2 * cutWeight w S := by
        simp_rw [hsplit (fun j => g _ j), Finset.sum_add_distrib, hCC, add_zero, hCS]
      linarith
    linarith
  have hU_compl :
      pricedEnergy w (halfDegPrice w) (Finset.univ \ S) = pricedEnergy w (halfDegPrice w) S := by
    have h1 : pricedEnergy w (halfDegPrice w) (Finset.univ \ S) =
        -(cutWeight w (Finset.univ \ S)) / 2 := by
      -- reuse the same proof pattern via hcut_sym
      unfold pricedEnergy halfDegPrice cutWeight
      have hpair_C :
          ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, (if i.1 < j.1 then w i j else 0) =
            (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, w i j) / 2 := by
        linarith [sum_strict_lt_double w hw_sym hw_diag (Finset.univ \ S)]
      rw [hpair_C]
      have hdeg_C : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.erase i, w i j =
            ∑ j ∈ Finset.univ \ S, w i j + ∑ j ∈ Finset.univ \ (Finset.univ \ S), w i j := by
        intro i
        have h1' : ∑ j ∈ Finset.univ.erase i, w i j = ∑ j : Fin m, w i j := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => w i j) (Finset.mem_univ i), hw_diag,
            zero_add]
        rw [h1']
        have hdisj : Disjoint (Finset.univ \ S) (Finset.univ \ (Finset.univ \ S)) := Finset.disjoint_sdiff
        have hunion : (Finset.univ \ S) ∪ (Finset.univ \ (Finset.univ \ S)) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        conv_lhs => rw [← hunion]
        exact Finset.sum_union hdisj
      have hsum_PC :
          ∑ i ∈ Finset.univ \ S, (∑ j ∈ Finset.univ.erase i, w i j) / 2 =
            (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, w i j) / 2 +
            (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ (Finset.univ \ S), w i j) / 2 := by
        simp_rw [hdeg_C, add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      linarith
    rw [h1, hcut_sym, hU_cut]
  exact ⟨hU_cut, hU_ising, hU_compl⟩

/-! ### 2. Exact Arcsine Cut Integral and Rounded Cut-Sum Bound -/

private def natSumEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with k | k
    · simp
    · simp only [Nat.mul_add_mod, Nat.one_mod, one_ne_zero, ↓reduceIte]
      congr 1; omega
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma hasSum_odd_inv_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hzeta := hasSum_zeta_two
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hzeta.summable
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have hmul : HasSum (fun k : ℕ => (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2))
        ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) := hzeta.mul_left (1 / 4 : ℝ)
    convert hmul using 1
    · ext k
      rcases k with _ | k
      · simp
      · have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hk ⊢; field_simp; ring
    · ring
  have hodd_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hsplit : (∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) +
      (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    have hhs : HasSum ((fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) ∘ natSumEquiv)
        (Real.pi ^ 2 / 24 + ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
      HasSum.sum heven hodd_sum.hasSum
    have htot := ((Equiv.hasSum_iff natSumEquiv).mp hhs).tsum_eq
    rw [heven.tsum_eq]
    exact htot.symm
  have hval : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    rw [heven.tsum_eq, hzeta.tsum_eq] at hsplit
    linarith
  rw [← hval]
  exact hodd_sum.hasSum

private lemma integral_Ioi_pow_inv (p : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun q : ℝ => p ^ (2 * n) / q ^ (2 * n + 2)) (Set.Ioi (1 : ℝ)) ∧
    ∫ q in Set.Ioi (1 : ℝ), p ^ (2 * n) / q ^ (2 * n + 2) =
      p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) := by
  let g : ℝ → ℝ := fun q => -(p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)) * (q ^ (2 * n + 1))⁻¹
  have hderiv : ∀ q ∈ Set.Ici (1 : ℝ),
      HasDerivAt g (p ^ (2 * n) / q ^ (2 * n + 2)) q := by
    intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * q ^ (2 * n)) q := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * n + 1) q
    have hinv : HasDerivAt (fun x : ℝ => (x ^ (2 * n + 1))⁻¹)
        (-(((2 * n + 1 : ℕ) : ℝ) * q ^ (2 * n)) / (q ^ (2 * n + 1)) ^ 2) q :=
      hpow.inv (pow_ne_zero _ hq_ne)
    have hmul := hinv.const_mul (-(p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)))
    convert hmul using 1
    have h2n1_ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hnn : ∀ q ∈ Set.Ioi (1 : ℝ), 0 ≤ p ^ (2 * n) / q ^ (2 * n + 2) := by
    intro q hq
    have hq_pos : 0 < q := lt_trans zero_lt_one hq
    positivity
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hpow_atTop : Filter.Tendsto (fun q : ℝ => q ^ (2 * n + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by omega)
    have hinv_zero : Filter.Tendsto (fun q : ℝ => (q ^ (2 * n + 1))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpow_atTop
    simpa [g] using hinv_zero.const_mul (-(p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)))
  have hint : MeasureTheory.IntegrableOn (fun q : ℝ => p ^ (2 * n) / q ^ (2 * n + 2)) (Set.Ioi (1 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hval : ∫ q in Set.Ioi (1 : ℝ), p ^ (2 * n) / q ^ (2 * n + 2) = 0 - g 1 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  refine ⟨hint, ?_⟩
  rw [hval]
  dsimp only [g]
  simp

private lemma inner_q_integral (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ q in Set.Ioi (1 : ℝ), (1 : ℝ) / (q ^ 2 - p ^ 2) =
      ∑' n : ℕ, p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) := by
  have hpoint : ∀ q ∈ Set.Ioi (1 : ℝ),
      (1 : ℝ) / (q ^ 2 - p ^ 2) = ∑' n : ℕ, p ^ (2 * n) / q ^ (2 * n + 2) := by
    intro q hq
    have hq1 : 1 < q := hq
    have hq_pos : 0 < q := lt_trans zero_lt_one hq1
    have hq2_pos : 0 < q ^ 2 := by positivity
    have hr_nn : 0 ≤ (p / q) ^ 2 := sq_nonneg _
    have hr_lt : (p / q) ^ 2 < 1 := by
      have hpq : p / q < 1 := (div_lt_one hq_pos).mpr (lt_trans hp1 hq1)
      have hpq_nn : 0 ≤ p / q := div_nonneg (le_of_lt hp0) (le_of_lt hq_pos)
      nlinarith
    have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
    have hmul := hgeom.mul_left (1 / q ^ 2)
    have hlhs : (1 / q ^ 2) * (1 - (p / q) ^ 2)⁻¹ = (1 : ℝ) / (q ^ 2 - p ^ 2) := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hdiff_ne : q ^ 2 - p ^ 2 ≠ 0 := by nlinarith
      field_simp
    rw [← hlhs, ← hmul.tsum_eq]
    congr 1
    ext n
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    rw [← pow_mul, div_pow, one_div, inv_mul_eq_div, div_div, ← pow_add]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint]
  have hF_int : ∀ n : ℕ,
      MeasureTheory.Integrable (fun q : ℝ => p ^ (2 * n) / q ^ (2 * n + 2))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := fun n =>
    (integral_Ioi_pow_inv p (le_of_lt hp0) n).1
  have hF_norm : ∀ n : ℕ,
      ∫ q in Set.Ioi (1 : ℝ), ‖p ^ (2 * n) / q ^ (2 * n + 2)‖ =
        p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) := by
    intro n
    have hcongr : ∫ q in Set.Ioi (1 : ℝ), ‖p ^ (2 * n) / q ^ (2 * n + 2)‖ =
        ∫ q in Set.Ioi (1 : ℝ), p ^ (2 * n) / q ^ (2 * n + 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun q hq => ?_)
      have hq_pos : 0 < q := lt_trans zero_lt_one hq
      exact Real.norm_of_nonneg (by positivity)
    rw [hcongr]
    exact (integral_Ioi_pow_inv p (le_of_lt hp0) n).2
  have hF_sum : Summable (fun n : ℕ => ∫ q in Set.Ioi (1 : ℝ), ‖p ^ (2 * n) / q ^ (2 * n + 2)‖) := by
    simp_rw [hF_norm]
    have hgeom : Summable (fun n : ℕ => (p ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg p) (by nlinarith)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    rw [← pow_mul]
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * n)
    exact div_le_self (by positivity) h1
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [← hswap.tsum_eq]
  congr 1
  ext n
  exact (integral_Ioi_pow_inv p (le_of_lt hp0) n).2

private lemma double_pq_integral :
    (4 / Real.pi ^ 2) *
      ∫ p in Set.Ioo (0 : ℝ) 1, (∫ q in Set.Ioi (1 : ℝ), (1 : ℝ) / (q ^ 2 - p ^ 2)) = 1 / 2 := by
  have hcongr :
      ∫ p in Set.Ioo (0 : ℝ) 1, (∫ q in Set.Ioi (1 : ℝ), (1 : ℝ) / (q ^ 2 - p ^ 2)) =
        ∫ p in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun p hp => ?_)
    exact inner_q_integral p hp.1 hp.2
  rw [hcongr]
  have hterm_int : ∀ n : ℕ,
      MeasureTheory.IntegrableOn (fun p : ℝ => p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ))
        (Set.Ioo (0 : ℝ) 1) := by
    intro n
    have hcont : Continuous (fun p : ℝ => p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)) :=
      (continuous_pow (2 * n)).div_const _
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hterm_val : ∀ n : ℕ,
      ∫ p in Set.Ioo (0 : ℝ) 1, p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) =
        (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_div, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (2 * n)), sub_zero]
    have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp
  have hnorm_val : ∀ n : ℕ,
      ∫ p in Set.Ioo (0 : ℝ) 1, ‖p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)‖ =
        (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    have h1 : ∫ p in Set.Ioo (0 : ℝ) 1, ‖p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)‖ =
        ∫ p in Set.Ioo (0 : ℝ) 1, p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun p hp => ?_)
      exact Real.norm_of_nonneg (by positivity [le_of_lt hp.1])
    rw [h1, hterm_val n]
  have hsum : Summable (fun n : ℕ =>
      ∫ p in Set.Ioo (0 : ℝ) 1, ‖p ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)‖) := by
    simp_rw [hnorm_val]
    exact hasSum_odd_inv_sq.summable
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hterm_int hsum
  rw [← hswap.tsum_eq]
  simp_rw [hterm_val]
  rw [hasSum_odd_inv_sq.tsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma arcsine_cut_change_of_vars (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    ∫ x in Set.Ioo (0 : ℝ) z,
      (∫ y in Set.Ioo z (1 : ℝ),
        (1 : ℝ) / ((y - x) * Real.pi ^ 2 * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)))) =
      1 / 2 := by
  set c : ℝ := Real.sqrt (z / (1 - z))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hz0 (by linarith))
  have hc_sq : c ^ 2 = z / (1 - z) := Real.sq_sqrt (le_of_lt (div_pos hz0 (by linarith)))
  have hz_eq : c ^ 2 / (1 + c ^ 2) = z := by
    rw [hc_sq]
    have h1z : 1 - z ≠ 0 := by linarith
    field_simp
    ring
  let φ : ℝ → ℝ := fun u => (c * u) ^ 2 / (1 + (c * u) ^ 2)
  let φ' : ℝ → ℝ := fun u => 2 * c ^ 2 * u / (1 + (c * u) ^ 2) ^ 2
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
    intro u
    have hden_pos : 0 < 1 + (c * u) ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => (c * t) ^ 2) (2 * c ^ 2 * u) u := by
      have hct : HasDerivAt (fun t : ℝ => c * t) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      convert hct.pow 2 using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => 1 + (c * t) ^ 2) (2 * c ^ 2 * u) u := by
      simpa using h1.const_add 1
    convert h1.div h2 (ne_of_gt hden_pos) using 1
    dsimp only [φ']
    ring
  have hφ_strictMono : StrictMonoOn φ (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    have hca : (c * a) ^ 2 < (c * b) ^ 2 := by
      have h1 : c * a < c * b := mul_lt_mul_of_pos_left hab hc_pos
      have h2 : 0 < c * a := mul_pos hc_pos ha_pos
      nlinarith
    have hda : 0 < 1 + (c * a) ^ 2 := by positivity
    have hdb : 0 < 1 + (c * b) ^ 2 := by positivity
    dsimp only [φ]
    rw [div_lt_div_iff₀ hda hdb]
    nlinarith
  have hφ_inj_Ioo : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) :=
    hφ_strictMono.injOn.mono (fun _ hx => hx.1)
  have hφ_inj_Ioi : Set.InjOn φ (Set.Ioi (1 : ℝ)) :=
    hφ_strictMono.injOn.mono (fun _ hx => lt_trans zero_lt_one hx)
  have himg_Ioo : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) z := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [← hz_eq]
      have h1 : φ u < φ 1 := hφ_strictMono hu0 zero_lt_one hu1
      simpa [φ] using h1
    · rintro ⟨hx0, hxz⟩
      have hx1 : x < 1 := lt_trans hxz hz1
      set u : ℝ := Real.sqrt (x / (1 - x)) / c
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (Real.sqrt_pos.mpr (div_pos hx0 (by linarith))) hc_pos
      · rw [div_lt_one hc_pos]
        exact Real.sqrt_lt_sqrt (le_of_lt (div_pos hx0 (by linarith))) (by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith)
      · have hcu : c * u = Real.sqrt (x / (1 - x)) := by
          dsimp only [u]; field_simp
        dsimp only [φ]
        rw [hcu, Real.sq_sqrt (le_of_lt (div_pos hx0 (by linarith)))]
        have h1x : 1 - x ≠ 0 := by linarith
        field_simp
        ring
  have himg_Ioi : φ '' Set.Ioi (1 : ℝ) = Set.Ioo z (1 : ℝ) := by
    ext y
    constructor
    · rintro ⟨u, hu1, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hz_eq]
        have h1 : φ 1 < φ u := hφ_strictMono zero_lt_one (lt_trans zero_lt_one hu1) hu1
        simpa [φ] using h1
      · dsimp only [φ]
        rw [div_lt_one (by positivity)]
        linarith
    · rintro ⟨hzy, hy1⟩
      have hy0 : 0 < y := lt_trans hz0 hzy
      set u : ℝ := Real.sqrt (y / (1 - y)) / c
      refine ⟨u, ?_, ?_⟩
      · show 1 < u
        dsimp only [u]
        rw [one_lt_div hc_pos]
        exact Real.sqrt_lt_sqrt (le_of_lt (div_pos hz0 (by linarith))) (by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith)
      · have hcu : c * u = Real.sqrt (y / (1 - y)) := by
          dsimp only [u]; field_simp
        dsimp only [φ]
        rw [hcu, Real.sq_sqrt (le_of_lt (div_pos hy0 (by linarith)))]
        have h1y : 1 - y ≠ 0 := by linarith
        field_simp
        ring
  rw [← himg_Ioo]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun p _ => (hφ_deriv p).hasDerivWithinAt) hφ_inj_Ioo]
  have houter :
      ∫ p in Set.Ioo (0 : ℝ) 1,
        |φ' p| •
          (∫ y in Set.Ioo z (1 : ℝ),
            (1 : ℝ) / ((y - φ p) * Real.pi ^ 2 *
              Real.sqrt (φ p * (1 - φ p)) * Real.sqrt (y * (1 - y)))) =
      ∫ p in Set.Ioo (0 : ℝ) 1,
        (4 / Real.pi ^ 2) * (∫ q in Set.Ioi (1 : ℝ), (1 : ℝ) / (q ^ 2 - p ^ 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun p hp => ?_)
    rw [← himg_Ioi]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun q _ => (hφ_deriv q).hasDerivWithinAt) hφ_inj_Ioi]
    simp only [smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun q hq => ?_)
    have hp0 : 0 < p := hp.1
    have hq0 : 0 < q := lt_trans zero_lt_one hq
    have hdp : 0 < 1 + (c * p) ^ 2 := by positivity
    have hdq : 0 < 1 + (c * q) ^ 2 := by positivity
    have hφ'p : |φ' p| = 2 * c ^ 2 * p / (1 + (c * p) ^ 2) ^ 2 :=
      abs_of_pos (by dsimp only [φ']; positivity)
    have hφ'q : |φ' q| = 2 * c ^ 2 * q / (1 + (c * q) ^ 2) ^ 2 :=
      abs_of_pos (by dsimp only [φ']; positivity)
    have hsqrt_p : Real.sqrt (φ p * (1 - φ p)) = c * p / (1 + (c * p) ^ 2) := by
      have heq : φ p * (1 - φ p) = (c * p / (1 + (c * p) ^ 2)) ^ 2 := by
        dsimp only [φ]; field_simp; ring
      rw [heq, Real.sqrt_sq (by positivity)]
    have hsqrt_q : Real.sqrt (φ q * (1 - φ q)) = c * q / (1 + (c * q) ^ 2) := by
      have heq : φ q * (1 - φ q) = (c * q / (1 + (c * q) ^ 2)) ^ 2 := by
        dsimp only [φ]; field_simp; ring
      rw [heq, Real.sqrt_sq (by positivity)]
    have hdiff : φ q - φ p = c ^ 2 * (q ^ 2 - p ^ 2) / ((1 + (c * p) ^ 2) * (1 + (c * q) ^ 2)) := by
      dsimp only [φ]; field_simp; ring
    rw [hφ'p, hφ'q, hsqrt_p, hsqrt_q, hdiff]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hqp : q ^ 2 - p ^ 2 ≠ 0 := by
      have hp1 : p < 1 := hp.2
      have hq1 : 1 < q := hq
      nlinarith
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hq_ne : q ≠ 0 := ne_of_gt hq0
    field_simp
    ring
  rw [houter, MeasureTheory.integral_const_mul, double_pq_integral]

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
        (1 / (1 - η)) * (M ^ 2 / b)) := by
  refine ⟨?_, double_pq_integral, arcsine_cut_change_of_vars, ?_⟩
  · rw [hasSum_odd_inv_sq.tsum_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · intro k j0 M b η a t I hM hb hη0 hη1 hpair hIsum
    have h1η : 0 < 1 - η := by linarith
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ j0),
        ∀ l ∈ Finset.univ.filter (fun l : Fin k => j0 < l),
          1 / (t l - t j) ≤ (1 / (1 - η)) * (M ^ 2 / b) * I j l := by
      intro j hj l hl
      have hj' : j ≤ j0 := (Finset.mem_filter.mp hj).2
      have hl' : j0 < l := (Finset.mem_filter.mp hl).2
      rcases hpair j l hj' hl' with ⟨hal, hI, ht⟩
      have hda_pos : 0 < a l - a j := by linarith
      have hlow_pos : 0 < (1 - η) * (b * (a l - a j)) := by positivity
      have h1 : 1 / (t l - t j) ≤ 1 / ((1 - η) * (b * (a l - a j))) :=
        one_div_le_one_div_of_le hlow_pos ht
      have h2 : 1 / ((1 - η) * (b * (a l - a j))) =
          (1 / (1 - η)) * (1 / b) * (1 / (a l - a j)) := by
        have h1η_ne : 1 - η ≠ 0 := ne_of_gt h1η
        have hb_ne : b ≠ 0 := ne_of_gt hb
        have hda_ne : a l - a j ≠ 0 := ne_of_gt hda_pos
        field_simp
      have h3 : (1 / (1 - η)) * (1 / b) * (1 / (a l - a j)) ≤
          (1 / (1 - η)) * (1 / b) * (M ^ 2 * I j l) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      have h4 : (1 / (1 - η)) * (1 / b) * (M ^ 2 * I j l) =
          (1 / (1 - η)) * (M ^ 2 / b) * I j l := by ring
      linarith
    have hsum_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ j0),
          ∑ l ∈ Finset.univ.filter (fun l : Fin k => j0 < l), 1 / (t l - t j) ≤
        ((1 / (1 - η)) * (M ^ 2 / b)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ j0),
            ∑ l ∈ Finset.univ.filter (fun l : Fin k => j0 < l), I j l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun l hl => hterm j hj l hl)
    have hcoeff_nn : 0 ≤ (1 / (1 - η)) * (M ^ 2 / b) := by positivity
    nlinarith

/-! ### 3. Backbone Window Decomposition and Wall / Phase-Jump Lower Bounds -/

private lemma windowCoeff_eq_and_pos (r : ℕ) (hr : 2 ≤ r) :
    windowCoeff r = 1 / ((r : ℝ) - 1) - 2 / (r : ℝ) + 1 / ((r : ℝ) + 1) ∧
    0 < windowCoeff r := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hrm1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hrp1_ne : (r : ℝ) + 1 ≠ 0 := by linarith
  have hsq_ne : (r : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  constructor
  · unfold windowCoeff
    field_simp
    ring
  · unfold windowCoeff
    have hden : 0 < (r : ℝ) * ((r : ℝ) ^ 2 - 1) := by nlinarith
    positivity

private lemma window_telescope_partial (Δ N : ℕ) (hΔ : 1 ≤ Δ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * windowCoeff (Δ + k + 1) =
      1 / (Δ : ℝ) - ((N + 1 : ℕ) : ℝ) / ((Δ + N : ℕ) : ℝ) +
        (N : ℝ) / ((Δ + N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hge2 : 2 ≤ Δ + N + 1 := by omega
    rw [(windowCoeff_eq_and_pos (Δ + N + 1) hge2).1]
    have hΔN_pos : (0 : ℝ) < ((Δ + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ + N)
    have hΔN1_pos : (0 : ℝ) < ((Δ + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ + N + 1)
    have hΔN2_pos : (0 : ℝ) < ((Δ + N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ + N + 2)
    have h1 : (((Δ + N + 1 : ℕ) : ℝ) - 1) = ((Δ + N : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((Δ + N + 1 : ℕ) : ℝ) + 1) = ((Δ + N + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2]
    have hne0 : ((Δ + N : ℕ) : ℝ) ≠ 0 := ne_of_gt hΔN_pos
    have hne1 : ((Δ + N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hΔN1_pos
    have hne2 : ((Δ + N + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hΔN2_pos
    push_cast at hne0 hne1 hne2 ⊢
    field_simp
    ring

private lemma hasSum_window_telescope (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * windowCoeff (Δ + k + 1)) (1 / (Δ : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    have hpos := (windowCoeff_eq_and_pos (Δ + k + 1) (by omega)).2
    positivity)]
  have hpart : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * windowCoeff (Δ + k + 1)) =
      fun N : ℕ => 1 / (Δ : ℝ) - ((Δ + 2 * N + 1 : ℕ) : ℝ) /
        (((Δ + N : ℕ) : ℝ) * ((Δ + N + 1 : ℕ) : ℝ)) := by
    ext N
    rw [window_telescope_partial Δ N hΔ]
    have hne0 : ((Δ + N : ℕ) : ℝ) ≠ 0 := by positivity
    have hne1 : ((Δ + N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne0 hne1 ⊢
    field_simp
    ring
  rw [hpart]
  have hrem : Filter.Tendsto
      (fun N : ℕ => ((Δ + 2 * N + 1 : ℕ) : ℝ) / (((Δ + N : ℕ) : ℝ) * ((Δ + N + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, 1 ≤ N →
        0 ≤ ((Δ + 2 * N + 1 : ℕ) : ℝ) / (((Δ + N : ℕ) : ℝ) * ((Δ + N + 1 : ℕ) : ℝ)) ∧
        ((Δ + 2 * N + 1 : ℕ) : ℝ) / (((Δ + N : ℕ) : ℝ) * ((Δ + N + 1 : ℕ) : ℝ)) ≤
          ((Δ + 3 : ℕ) : ℝ) / (N : ℝ) := by
      intro N hN
      refine ⟨by positivity, ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hden_pos : (0 : ℝ) < ((Δ + N : ℕ) : ℝ) * ((Δ + N + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hden_pos hN_pos]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith [mul_nonneg hΔ_nn (le_of_lt hN_pos), sq_nonneg (Δ : ℝ), sq_nonneg (N : ℝ)]
    have hupper : Filter.Tendsto (fun N : ℕ => ((Δ + 3 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((Δ + 3 : ℕ) : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).1⟩
    · exact Filter.eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).2⟩
  simpa using tendsto_const_nhds.sub hrem

private lemma bbRef_sum_Ico (a c : ℕ) :
    (∑ k ∈ Finset.Ico a c, bbRef k) ^ 2 = if (c - a) % 2 = 0 then 0 else 1 := by
  by_cases hac : a ≤ c
  · set L := c - a
    have hc : c = a + L := (Nat.add_sub_cancel' hac).symm
    rw [hc]
    clear hc hac
    induction L with
    | zero => simp
    | succ L ih =>
      have hIco : Finset.Ico a (a + (L + 1)) = insert (a + L) (Finset.Ico a (a + L)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a + L ∉ Finset.Ico a (a + L) := by simp
      rw [hIco, Finset.sum_insert hnot]
      by_cases hpar : L % 2 = 0
      · have h0 : ∑ k ∈ Finset.Ico a (a + L), bbRef k = 0 := by
          have := ih; simp only [hpar, ↓reduceIte] at this
          exact sq_eq_zero_iff.mp this
        have hpar1 : (L + 1) % 2 ≠ 0 := by omega
        rw [h0, add_zero]
        simp only [hpar1, ↓reduceIte, bbRef]
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      · -- L is odd; let's compute directly: sum over a..a+L-1 is (-1)^(a+1)
        have hsum_odd : ∀ k : ℕ, ∑ j ∈ Finset.Ico a (a + (2 * k + 1)), bbRef j = bbRef a := by
          intro k
          induction k with
          | zero =>
            have h1 : Finset.Ico a (a + 1) = {a} := by ext x; simp
            rw [h1, Finset.sum_singleton]
          | succ k ihk =>
            have h1 : Finset.Ico a (a + (2 * (k + 1) + 1)) =
                insert (a + (2 * k + 2)) (insert (a + (2 * k + 1)) (Finset.Ico a (a + (2 * k + 1)))) := by
              ext x; simp; omega
            rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ihk]
            simp only [bbRef]
            ring
        have hL_eq : L = 2 * (L / 2) + 1 := by omega
        rw [hL_eq, hsum_odd (L / 2)]
        have hpar1 : (2 * (L / 2) + 1 + 1) % 2 = 0 := by omega
        simp only [hpar1, ↓reduceIte, bbRef]
        have hsum0 : (-1 : ℝ) ^ (a + (2 * (L / 2) + 1) + 1) + (-1 : ℝ) ^ (a + 1) = 0 := by
          have heq : a + (2 * (L / 2) + 1) + 1 = (a + 1) + (2 * (L / 2) + 1) := by omega
          rw [heq, pow_add (-1 : ℝ) (a + 1), pow_add (-1 : ℝ) (2 * (L / 2)),
            pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          ring
        rw [hsum0, zero_pow two_ne_zero]
  · have hsub : c - a = 0 := by omega
    have hemp : Finset.Ico a c = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, hsub]; simp

private lemma sign_sum_sq_ge_parity {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i = 1 ∨ f i = -1) :
    (if S.card % 2 = 0 then (0 : ℝ) else 1) ≤ (∑ i ∈ S, f i) ^ 2 := by
  by_cases hpar : S.card % 2 = 0
  · simp only [hpar, ↓reduceIte]; exact sq_nonneg _
  · simp only [hpar, ↓reduceIte]
    have hex : ∀ T : Finset ι, (∀ i ∈ T, f i = 1 ∨ f i = -1) →
        ∃ z : ℤ, (z : ℝ) = ∑ i ∈ T, f i ∧ z % 2 = (T.card : ℤ) % 2 := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp, by simp⟩
      | insert a s ha ih =>
        intro hT
        have hfs : ∀ i ∈ s, f i = 1 ∨ f i = -1 := fun i hi => hT i (Finset.mem_insert_of_mem hi)
        rcases ih hfs with ⟨z, hz, hzm⟩
        rcases hT a (Finset.mem_insert_self a s) with ha1 | ha1
        · refine ⟨z + 1, ?_, ?_⟩
          · rw [Finset.sum_insert ha, ha1, ← hz]; push_cast; ring
          · rw [Finset.card_insert_of_notMem ha]; push_cast; omega
        · refine ⟨z - 1, ?_, ?_⟩
          · rw [Finset.sum_insert ha, ha1, ← hz]; push_cast; ring
          · rw [Finset.card_insert_of_notMem ha]; push_cast; omega
    rcases hex S hf with ⟨z, hz, hzm⟩
    rw [← hz]
    have hzne : z ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
    have hsq : (1 : ℤ) ≤ z ^ 2 := by nlinarith [sq_abs z]
    exact_mod_cast hsq

private lemma bbWindowSum_eq_sum_Ico {b : ℕ} (s : Fin b → ℝ) (r : ℕ) (n : ℤ) :
    ∃ a c : ℕ, a ≤ c ∧ c ≤ b ∧
      bbWindowSum s r n =
        ∑ k ∈ Finset.Ico a c, (if h : k < b then s ⟨k, h⟩ else 0) ∧
      bbWindowSum (fun i : Fin b => bbRef i.1) r n =
        ∑ k ∈ Finset.Ico a c, bbRef k := by
  let a : ℕ := max 0 (Int.toNat n)
  -- More precisely: active indices k ∈ [0, b) are those with n ≤ k < n + r
  let lo : ℕ := (max 0 n).toNat
  let hi : ℕ := min b (max 0 (n + r)).toNat
  have hlo_le : lo ≤ hi ∨ hi < lo := le_or_gt lo hi
  let a' : ℕ := min lo hi
  let c' : ℕ := hi
  refine ⟨a', c', min_le_right _ _, min_le_left _ _, ?_, ?_⟩
  · -- Show bbWindowSum s r n equals sum over Ico a' c'
    have hbij : ∀ (g : Fin b → ℝ),
        bbWindowSum g r n =
          ∑ k ∈ Finset.Ico a' c', (if h : k < b then g ⟨k, h⟩ else 0) := by
      intro g
      unfold bbWindowSum bbExt
      have hfilt :
          ∑ j : Fin r, (if 0 ≤ n + (j.1 : ℤ) then
              if h : (n + (j.1 : ℤ)).toNat < b then g ⟨(n + (j.1 : ℤ)).toNat, h⟩ else 0
            else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r =>
              0 ≤ n + (j.1 : ℤ) ∧ (n + (j.1 : ℤ)).toNat < b),
            (if h : (n + (j.1 : ℤ)).toNat < b then g ⟨(n + (j.1 : ℤ)).toNat, h⟩ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h0 : 0 ≤ n + (j.1 : ℤ)
        · by_cases hlt : (n + (j.1 : ℤ)).toNat < b
          · simp only [h0, hlt, and_self, ↓reduceIte, ↓reduceDIte]
          · simp only [h0, hlt, and_false, ↓reduceIte, ↓reduceDIte]
        · simp only [h0, false_and, ↓reduceIte]
      rw [hfilt]
      refine Finset.sum_nbij (fun j : Fin r => (n + (j.1 : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Ico, a', c', lo, hi]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hj₁).2.1
        have h2 := (Finset.mem_filter.mp hj₂).2.1
        ext
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico, a', c', lo, hi] at hk
        have hkn : n ≤ (k : ℤ) := by omega
        have hkr : (k : ℤ) < n + (r : ℤ) := by omega
        let j : Fin r := ⟨((k : ℤ) - n).toNat, by omega⟩
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, j]
          omega
        · dsimp only [j]; omega
      · intro j _
        rfl
    exact hbij s
  · have hbij := (by
      unfold bbWindowSum bbExt
      have hfilt :
          ∑ j : Fin r, (if 0 ≤ n + (j.1 : ℤ) then
              if h : (n + (j.1 : ℤ)).toNat < b then bbRef (n + (j.1 : ℤ)).toNat else 0
            else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r =>
              0 ≤ n + (j.1 : ℤ) ∧ (n + (j.1 : ℤ)).toNat < b),
            bbRef (n + (j.1 : ℤ)).toNat := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h0 : 0 ≤ n + (j.1 : ℤ)
        · by_cases hlt : (n + (j.1 : ℤ)).toNat < b
          · simp only [h0, hlt, and_self, ↓reduceIte, ↓reduceDIte]
          · simp only [h0, hlt, and_false, ↓reduceIte, ↓reduceDIte]
        · simp only [h0, false_and, ↓reduceIte]
      rw [hfilt]
      refine Finset.sum_nbij (fun j : Fin r => (n + (j.1 : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Ico, a', c', lo, hi]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hj₁).2.1
        have h2 := (Finset.mem_filter.mp hj₂).2.1
        ext
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico, a', c', lo, hi] at hk
        let j : Fin r := ⟨((k : ℤ) - n).toNat, by omega⟩
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, j]
          omega
        · dsimp only [j]; omega
      · intro j _
        rfl : bbWindowSum (fun i : Fin b => bbRef i.1) r n = ∑ k ∈ Finset.Ico a' c', bbRef k)
    exact hbij

private lemma bbWindow_nonneg {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (r : ℕ) (n : ℤ) :
    0 ≤ (bbWindowSum s r n) ^ 2 - (bbWindowSum (fun i : Fin b => bbRef i.1) r n) ^ 2 := by
  rcases bbWindowSum_eq_sum_Ico s r n with ⟨a, c, hac, hcb, hs_eq, href_eq⟩
  rw [hs_eq, href_eq, bbRef_sum_Ico a c]
  have hge := sign_sum_sq_ge_parity (Finset.Ico a c)
    (fun k => if h : k < b then s ⟨k, h⟩ else 0) (fun k hk => by
      have hkb : k < b := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hcb
      simp only [hkb, ↓reduceDIte]
      exact hs ⟨k, hkb⟩)
  rw [Nat.card_Ico] at hge
  linarith

private lemma bbWindow_level_identity {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (m : ℕ) :
    (1 / 2 : ℝ) * windowCoeff (m + 2) *
      ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
        ((bbWindowSum s (m + 2) n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2) =
    ∑ i : Fin b, ∑ j : Fin b,
      if i.1 < j.1 then
        (s i * s j - bbRef i.1 * bbRef j.1) *
          (if j.1 - i.1 < m + 2 then ((m + 2 - (j.1 - i.1) : ℕ) : ℝ) * windowCoeff (m + 2) else 0)
      else 0 := by
  set r := m + 2
  let ref : Fin b → ℝ := fun i => bbRef i.1
  have hsq_diff : ∀ n : ℤ,
      (bbWindowSum s r n) ^ 2 - (bbWindowSum ref r n) ^ 2 =
        2 * ∑ u : Fin r, ∑ v : Fin r,
          if u.1 < v.1 then
            bbExt s (n + (u.1 : ℤ)) * bbExt s (n + (v.1 : ℤ)) -
              bbExt ref (n + (u.1 : ℤ)) * bbExt ref (n + (v.1 : ℤ))
          else 0 := by
    intro n
    have hdiag : ∀ k : ℤ, bbExt s k * bbExt s k = bbExt ref k * bbExt ref k := by
      intro k
      unfold bbExt
      by_cases h0 : 0 ≤ k
      · by_cases hlt : k.toNat < b
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, ref, bbRef]
          have hsq1 : (-1 : ℝ) ^ (k.toNat + 1) * (-1 : ℝ) ^ (k.toNat + 1) = 1 := by
            rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
          rcases hs ⟨k.toNat, hlt⟩ with h1 | h1 <;> rw [h1, hsq1] <;> norm_num
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      · simp only [h0, ↓reduceIte]
    have hexpand : ∀ g : Fin b → ℝ,
        (bbWindowSum g r n) ^ 2 = ∑ u : Fin r, ∑ v : Fin r,
          bbExt g (n + (u.1 : ℤ)) * bbExt g (n + (v.1 : ℤ)) := by
      intro g
      unfold bbWindowSum
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    rw [hexpand s, hexpand ref, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    let F : Fin r → Fin r → ℝ := fun u v =>
      bbExt s (n + (u.1 : ℤ)) * bbExt s (n + (v.1 : ℤ)) -
        bbExt ref (n + (u.1 : ℤ)) * bbExt ref (n + (v.1 : ℤ))
    have hF_sym : ∀ u v, F u v = F v u := by intro u v; dsimp only [F]; ring
    have hF_diag : ∀ u, F u u = 0 := by intro u; dsimp only [F]; rw [hdiag]; ring
    exact (sum_strict_lt_double F hF_sym hF_diag Finset.univ).symm
  -- Rewrite the sum over n, u < v by indexing by i = n + u, j = n + v
  have hinner :
      ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
        ∑ u : Fin r, ∑ v : Fin r,
          (if u.1 < v.1 then
            bbExt s (n + (u.1 : ℤ)) * bbExt s (n + (v.1 : ℤ)) -
              bbExt ref (n + (u.1 : ℤ)) * bbExt ref (n + (v.1 : ℤ))
          else 0) =
      ∑ i : Fin b, ∑ j : Fin b,
        if i.1 < j.1 then
          (s i * s j - ref i * ref j) *
            (if j.1 - i.1 < r then ((r - (j.1 - i.1) : ℕ) : ℝ) else 0)
        else 0 := by
    -- Express each (n, u, v) term as sum over i < j of Kronecker indicator
    have hterm_eq : ∀ n : ℤ, ∀ u v : Fin r,
        (if u.1 < v.1 then
          bbExt s (n + (u.1 : ℤ)) * bbExt s (n + (v.1 : ℤ)) -
            bbExt ref (n + (u.1 : ℤ)) * bbExt ref (n + (v.1 : ℤ))
        else 0) =
        ∑ i : Fin b, ∑ j : Fin b,
          if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
            s i * s j - ref i * ref j
          else 0 := by
      intro n u v
      by_cases huv : u.1 < v.1
      · simp only [huv, ↓reduceIte]
        by_cases hi : 0 ≤ n + (u.1 : ℤ) ∧ (n + (u.1 : ℤ)).toNat < b
        · by_cases hj : 0 ≤ n + (v.1 : ℤ) ∧ (n + (v.1 : ℤ)).toNat < b
          · let i0 : Fin b := ⟨(n + (u.1 : ℤ)).toNat, hi.2⟩
            let j0 : Fin b := ⟨(n + (v.1 : ℤ)).toNat, hj.2⟩
            have hi0 : (i0.1 : ℤ) = n + (u.1 : ℤ) := by dsimp only [i0]; omega
            have hj0 : (j0.1 : ℤ) = n + (v.1 : ℤ) := by dsimp only [j0]; omega
            have hij0 : i0.1 < j0.1 := by omega
            rw [Finset.sum_eq_single i0]
            · rw [Finset.sum_eq_single j0]
              · simp only [hij0, hi0, hj0, and_self, ↓reduceIte, bbExt, hi.1, hi.2, hj.1, hj.2,
                  ↓reduceDIte, i0, j0]
              · intro j _ hne
                have hnot : ¬ (i0.1 < j.1 ∧ n + (u.1 : ℤ) = (i0.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
                  intro h; apply hne; ext; omega
                simp only [hnot, ↓reduceIte]
              · intro h; exact absurd (Finset.mem_univ j0) h
            · intro i _ hne
              refine Finset.sum_eq_zero (fun j _ => ?_)
              have hnot : ¬ (i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
                intro h; apply hne; ext; omega
              simp only [hnot, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ i0) h
          · have hlhs : bbExt s (n + (v.1 : ℤ)) = 0 ∧ bbExt ref (n + (v.1 : ℤ)) = 0 := by
              unfold bbExt
              by_cases h0 : 0 ≤ n + (v.1 : ℤ)
              · have hlt : ¬ (n + (v.1 : ℤ)).toNat < b := fun h => hj ⟨h0, h⟩
                simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, and_self]
              · simp only [h0, ↓reduceIte, and_self]
            rw [hlhs.1, hlhs.2, mul_zero, mul_zero, sub_self]
            symm
            refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
            have hnot : ¬ (i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
              intro h; apply hj; exact ⟨by omega, by omega⟩
            simp only [hnot, ↓reduceIte]
        · have hlhs : bbExt s (n + (u.1 : ℤ)) = 0 ∧ bbExt ref (n + (u.1 : ℤ)) = 0 := by
            unfold bbExt
            by_cases h0 : 0 ≤ n + (u.1 : ℤ)
            · have hlt : ¬ (n + (u.1 : ℤ)).toNat < b := fun h => hi ⟨h0, h⟩
              simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, and_self]
            · simp only [h0, ↓reduceIte, and_self]
          rw [hlhs.1, hlhs.2, zero_mul, zero_mul, sub_self]
          symm
          refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
          have hnot : ¬ (i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
            intro h; apply hi; exact ⟨by omega, by omega⟩
          simp only [hnot, ↓reduceIte]
      · simp only [huv, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
        have hnot : ¬ (i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
          intro h; omega
        simp only [hnot, ↓reduceIte]
    simp_rw [hterm_eq]
    have hswap_all :
        ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
          ∑ u : Fin r, ∑ v : Fin r, ∑ i : Fin b, ∑ j : Fin b,
            (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) =
        ∑ i : Fin b, ∑ j : Fin b,
          ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
            ∑ u : Fin r, ∑ v : Fin r,
              (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
                s i * s j - ref i * ref j else 0) := by
      -- Pull ∑ i and ∑ j out past v, then u, then n
      have h1 : ∀ (n : ℤ) (u : Fin r),
          ∑ v : Fin r, ∑ i : Fin b, ∑ j : Fin b,
            (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) =
          ∑ i : Fin b, ∑ j : Fin b, ∑ v : Fin r,
            (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) := by
        intro n u
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      simp_rw [h1]
      have h2 : ∀ (n : ℤ),
          ∑ u : Fin r, ∑ i : Fin b, ∑ j : Fin b, ∑ v : Fin r,
            (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) =
          ∑ i : Fin b, ∑ j : Fin b, ∑ u : Fin r, ∑ v : Fin r,
            (if i.1 < j.1 ∧ n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) := by
        intro n
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      simp_rw [h2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [hswap_all]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hij : i.1 < j.1
    · simp only [hij, true_and, ↓reduceIte]
      have hinner_n : ∀ n : ℤ,
          ∑ u : Fin r, ∑ v : Fin r,
            (if n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ) then
              s i * s j - ref i * ref j else 0) =
          if (j.1 : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ n ∧ n ≤ (i.1 : ℤ) then
            s i * s j - ref i * ref j else 0 := by
        intro n
        by_cases hn : (j.1 : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ n ∧ n ≤ (i.1 : ℤ)
        · simp only [hn]
          let u0 : Fin r := ⟨((i.1 : ℤ) - n).toNat, by omega⟩
          let v0 : Fin r := ⟨((j.1 : ℤ) - n).toNat, by omega⟩
          have hu0 : n + (u0.1 : ℤ) = (i.1 : ℤ) := by dsimp only [u0]; omega
          have hv0 : n + (v0.1 : ℤ) = (j.1 : ℤ) := by dsimp only [v0]; omega
          rw [Finset.sum_eq_single u0]
          · rw [Finset.sum_eq_single v0]
            · simp only [hu0, hv0, and_self, ↓reduceIte]
            · intro v _ hne
              have hnot : ¬ (n + (u0.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
                intro h; apply hne; ext; omega
              simp only [hnot, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ v0) h
          · intro u _ hne
            refine Finset.sum_eq_zero (fun v _ => ?_)
            have hnot : ¬ (n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
              intro h; apply hne; ext; omega
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ u0) h
        · simp only [hn, ↓reduceIte]
          refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
          have hnot : ¬ (n + (u.1 : ℤ) = (i.1 : ℤ) ∧ n + (v.1 : ℤ) = (j.1 : ℤ)) := by
            intro h; apply hn; omega
          simp only [hnot, ↓reduceIte]
      simp_rw [hinner_n, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hfilt_eq :
          (Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ)).filter
            (fun n => (j.1 : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ n ∧ n ≤ (i.1 : ℤ)) =
          Finset.Icc ((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) (i.1 : ℤ) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
      rw [hfilt_eq]
      by_cases hlt : j.1 - i.1 < r
      · simp only [hlt, ↓reduceIte]
        have hcard : (Finset.Icc ((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) (i.1 : ℤ)).card = r - (j.1 - i.1) := by
          rw [Int.card_Icc]
          omega
        exact_mod_cast hcard
      · simp only [hlt, ↓reduceIte]
        have hemp : Finset.Icc ((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) (i.1 : ℤ) = ∅ :=
          Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
    · simp only [hij, false_and, ↓reduceIte, Finset.sum_const_zero]
  calc (1 / 2 : ℝ) * windowCoeff r *
        ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
          ((bbWindowSum s r n) ^ 2 - (bbWindowSum ref r n) ^ 2)
      = windowCoeff r *
          ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
            ∑ u : Fin r, ∑ v : Fin r,
              if u.1 < v.1 then
                bbExt s (n + (u.1 : ℤ)) * bbExt s (n + (v.1 : ℤ)) -
                  bbExt ref (n + (u.1 : ℤ)) * bbExt ref (n + (v.1 : ℤ))
              else 0 := by
          simp_rw [hsq_diff, ← Finset.mul_sum]; ring
    _ = windowCoeff r *
          ∑ i : Fin b, ∑ j : Fin b,
            if i.1 < j.1 then
              (s i * s j - ref i * ref j) *
                (if j.1 - i.1 < r then ((r - (j.1 - i.1) : ℕ) : ℝ) else 0)
            else 0 := by rw [hinner]
    _ = ∑ i : Fin b, ∑ j : Fin b,
          if i.1 < j.1 then
            (s i * s j - bbRef i.1 * bbRef j.1) *
              (if j.1 - i.1 < r then ((r - (j.1 - i.1) : ℕ) : ℝ) * windowCoeff r else 0)
          else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hij : i.1 < j.1
          · by_cases hlt : j.1 - i.1 < r
            · simp only [hij, hlt, ↓reduceIte, ref]; ring
            · simp only [hij, hlt, ↓reduceIte, mul_zero]
          · simp only [hij, ↓reduceIte, mul_zero]

private lemma bbWindow_hasSum {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    HasSum
      (fun m : ℕ =>
        (1 / 2 : ℝ) * windowCoeff (m + 2) *
          ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
            ((bbWindowSum s (m + 2) n) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2))
      (bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) := by
  have hfn : (fun m : ℕ =>
      (1 / 2 : ℝ) * windowCoeff (m + 2) *
        ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
          ((bbWindowSum s (m + 2) n) ^ 2 -
           (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2)) =
      fun m : ℕ => ∑ i : Fin b, ∑ j : Fin b,
        if i.1 < j.1 then
          (s i * s j - bbRef i.1 * bbRef j.1) *
            (if j.1 - i.1 < m + 2 then ((m + 2 - (j.1 - i.1) : ℕ) : ℝ) * windowCoeff (m + 2) else 0)
        else 0 := by
    ext m; exact bbWindow_level_identity s hs m
  rw [hfn]
  have hE : bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1) =
      ∑ i : Fin b, ∑ j : Fin b,
        if i.1 < j.1 then (s i * s j - bbRef i.1 * bbRef j.1) * (1 / ((j.1 - i.1 : ℕ) : ℝ))
        else 0 := by
    unfold bbEnergy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i.1 < j.1
    · simp only [hij, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, sub_self]
  rw [hE]
  refine hasSum_sum (fun i _ => hasSum_sum (fun j _ => ?_))
  by_cases hij : i.1 < j.1
  · simp only [hij, ↓reduceIte]
    set Δ := j.1 - i.1
    have hΔ : 1 ≤ Δ := by omega
    have hshift : HasSum
        (fun m : ℕ => if Δ < m + 2 then ((m + 2 - Δ : ℕ) : ℝ) * windowCoeff (m + 2) else 0)
        (1 / (Δ : ℝ)) := by
      have h0 := hasSum_window_telescope Δ hΔ
      have hzero : ∑ m ∈ Finset.range (Δ - 1),
          (if Δ < m + 2 then ((m + 2 - Δ : ℕ) : ℝ) * windowCoeff (m + 2) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun m hm => ?_)
        have hlt := Finset.mem_range.mp hm
        have hnot : ¬ (Δ < m + 2) := by omega
        simp only [hnot, ↓reduceIte]
      refine (hasSum_nat_add_iff' (Δ - 1)).mp ?_
      rw [hzero, sub_zero]
      convert h0 using 1
      ext k
      have h3 : k + (Δ - 1) + 2 = Δ + k + 1 := by omega
      rw [h3]
      have h1 : Δ < Δ + k + 1 := by omega
      have h2 : Δ + k + 1 - Δ = k + 1 := by omega
      simp only [h1, ↓reduceIte, h2]
    exact hshift.mul_left (s i * s j - bbRef i.1 * bbRef j.1)
  · simp only [hij, ↓reduceIte]
    exact hasSum_zero

private lemma bbWindow_len2_wall_val {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (p : Fin b × Fin b) (hadj : p.1.1 + 1 = p.2.1) (hwall : s p.1 = s p.2) :
    (bbWindowSum s 2 (p.1.1 : ℤ)) ^ 2 -
      (bbWindowSum (fun i : Fin b => bbRef i.1) 2 (p.1.1 : ℤ)) ^ 2 = 4 := by
  have h1 : bbWindowSum s 2 (p.1.1 : ℤ) = s p.1 + s p.2 := by
    unfold bbWindowSum bbExt
    rw [Fin.sum_univ_two]
    have hp1 : p.1.1 < b := p.1.2
    have hp2 : p.1.1 + 1 < b := by omega
    have heq2 : (⟨p.1.1 + 1, hp2⟩ : Fin b) = p.2 := Fin.ext hadj
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, add_zero, Nat.cast_one,
      Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hp1, ↓reduceDIte]
    have hnn : (0 : ℤ) ≤ (p.1.1 : ℤ) + 1 := by omega
    have htn : ((p.1.1 : ℤ) + 1).toNat = p.1.1 + 1 := by omega
    simp only [hnn, ↓reduceIte, htn, hp2, ↓reduceDIte, heq2]
  have h2 : bbWindowSum (fun i : Fin b => bbRef i.1) 2 (p.1.1 : ℤ) = 0 := by
    unfold bbWindowSum bbExt
    rw [Fin.sum_univ_two]
    have hp1 : p.1.1 < b := p.1.2
    have hp2 : p.1.1 + 1 < b := by omega
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, add_zero, Nat.cast_one,
      Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hp1, ↓reduceDIte]
    have hnn : (0 : ℤ) ≤ (p.1.1 : ℤ) + 1 := by omega
    have htn : ((p.1.1 : ℤ) + 1).toNat = p.1.1 + 1 := by omega
    simp only [hnn, ↓reduceIte, htn, hp2, ↓reduceDIte, bbRef]
    rw [pow_succ]
    ring
  rw [h1, h2, ← hwall]
  rcases hs p.1 with h | h <;> rw [h] <;> norm_num

private lemma bbEnergy_ge_two_thirds_walls {b : ℕ} (s : Fin b → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (2 / 3 : ℝ) * (bbWallCount s : ℝ) ≤
      bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1) := by
  have hHS := bbWindow_hasSum s hs
  have hterm_nn : ∀ m : ℕ, 0 ≤ (1 / 2 : ℝ) * windowCoeff (m + 2) *
      ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
        ((bbWindowSum s (m + 2) n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2) := by
    intro m
    have hc := (windowCoeff_eq_and_pos (m + 2) (by omega)).2
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => bbWindow_nonneg s hs (m + 2) n))
  have hm0 := le_hasSum hHS 0 (fun m _ => hterm_nn m)
  have hw2 : (1 / 2 : ℝ) * windowCoeff 2 = 1 / 6 := by
    unfold windowCoeff; norm_num
  simp only [zero_add] at hm0
  rw [hw2] at hm0
  let walls := Finset.univ.filter (fun p : Fin b × Fin b => p.1.1 + 1 = p.2.1 ∧ s p.1 = s p.2)
  have hsub : walls.image (fun p => (p.1.1 : ℤ)) ⊆ Finset.Ico (-1 : ℤ) (b : ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    simp only [Finset.mem_Ico]
    exact ⟨by omega, by exact_mod_cast p.1.2⟩
  have hsum_ge :
      ∑ n ∈ walls.image (fun p => (p.1.1 : ℤ)),
        ((bbWindowSum s 2 n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) ≤
      ∑ n ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
        ((bbWindowSum s 2 n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => bbWindow_nonneg s hs 2 n)
  have hinj : Set.InjOn (fun p : Fin b × Fin b => (p.1.1 : ℤ)) (walls : Set (Fin b × Fin b)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hp₁).2.1
    have h2 := (Finset.mem_filter.mp hp₂).2.1
    ext <;> omega
  have hsum_img :
      ∑ n ∈ walls.image (fun p => (p.1.1 : ℤ)),
        ((bbWindowSum s 2 n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) =
      4 * (walls.card : ℝ) := by
    rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => hinj hp₁ hp₂ heq)]
    have h4 : ∑ p ∈ walls,
        ((bbWindowSum s 2 (p.1.1 : ℤ)) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) 2 (p.1.1 : ℤ)) ^ 2) =
        ∑ _p ∈ walls, (4 : ℝ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hp' := (Finset.mem_filter.mp hp).2
      exact bbWindow_len2_wall_val s hs p hp'.1 hp'.2
    rw [h4, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold bbWallCount
  change (2 / 3 : ℝ) * (walls.card : ℝ) ≤ bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)
  linarith

private lemma even_window_telescope (M : ℕ) :
    ∑ m ∈ Finset.range M, (2 : ℝ) / (((2 * (m + 1) : ℕ) : ℝ) ^ 2 - 1) =
      1 - 1 / ((2 * M + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((2 * (M + 1) + 1 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < (((2 * (M + 1) : ℕ) : ℝ) ^ 2 - 1) := by
      have : (2 : ℝ) ≤ ((2 * (M + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * (M + 1))
      nlinarith
    have hne1 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt h1
    have hne2 : ((2 * (M + 1) + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt h2
    push_cast at hne1 hne2 ⊢
    have hfact : (2 * ((M : ℝ) + 1)) ^ 2 - 1 = (2 * (M : ℝ) + 1) * (2 * ((M : ℝ) + 1) + 1) := by ring
    rw [hfact]
    field_simp
    ring

private lemma bbPhase_eq_iff_not_wall {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (i j : Fin b) (hadj : i.1 + 1 = j.1) :
    bbPhase s i ≠ bbPhase s j ↔ s i = s j := by
  unfold bbPhase bbRef
  rw [← hadj]
  have hpow : (-1 : ℝ) ^ (i.1 + 1 + 1) = -((-1 : ℝ) ^ (i.1 + 1)) := by rw [pow_succ]; ring
  have hne0 : (-1 : ℝ) ^ (i.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow]
  rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> rw [hi, hj]
  · constructor
    · intro _; rfl
    · intro _ heq; apply hne0; linarith
  · constructor
    · intro h; exfalso; apply h; ring
    · intro h; norm_num at h
  · constructor
    · intro h; exfalso; apply h; ring
    · intro h; norm_num at h
  · constructor
    · intro _; rfl
    · intro _ heq; apply hne0; linarith

private lemma bbPhase_const_of_no_walls {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (a c : ℕ) (hac : a ≤ c) (hcb : c < b)
    (hno : ∀ k : ℕ, a ≤ k → k < c → ∀ h1 : k < b, ∀ h2 : k + 1 < b,
      s ⟨k, h1⟩ ≠ s ⟨k + 1, h2⟩) :
    bbPhase s ⟨a, lt_of_le_of_lt hac hcb⟩ = bbPhase s ⟨c, hcb⟩ := by
  induction c with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ c ih =>
    by_cases hlt : a ≤ c
    · have hprev := ih hlt (by omega) (fun k hak hkc h1 h2 => hno k hak (by omega) h1 h2)
      have hne := hno c hlt (by omega) (by omega) hcb
      have hstep : bbPhase s ⟨c, by omega⟩ = bbPhase s ⟨c + 1, hcb⟩ := by
        by_contra hneq
        exact hne ((bbPhase_eq_iff_not_wall s hs ⟨c, by omega⟩ ⟨c + 1, hcb⟩ rfl).mp hneq)
      exact hprev.trans hstep
    · have ha : a = c + 1 := by omega
      subst ha; rfl

private lemma bbWindow_single_wall_even_val {b : ℕ} (s : Fin b → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (lo hi e j d : ℕ) (hlo_le : lo < e - 2 * d) (h2d : 2 * d ≤ e)
    (hdj : d ≤ j) (hhi_ge : e + 2 * (j - d) + 1 < hi) (hhi_b : hi < b)
    (hleft : ∀ k : ℕ, lo ≤ k → k < e → ∀ h1 : k < b, ∀ h2 : k + 1 < b,
      s ⟨k, h1⟩ ≠ s ⟨k + 1, h2⟩)
    (hright : ∀ k : ℕ, e + 1 ≤ k → k < hi → ∀ h1 : k < b, ∀ h2 : k + 1 < b,
      s ⟨k, h1⟩ ≠ s ⟨k + 1, h2⟩)
    (he_wall : s ⟨e, by omega⟩ = s ⟨e + 1, by omega⟩) :
    (bbWindowSum s (2 * (j + 1)) ((e : ℤ) - (2 * d : ℤ))) ^ 2 -
      (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * (j + 1)) ((e : ℤ) - (2 * d : ℤ))) ^ 2 = 4 := by
  set n0 : ℕ := e - 2 * d
  have hn0_int : (n0 : ℤ) = (e : ℤ) - (2 * d : ℤ) := by omega
  have hnb : n0 + 2 * (j + 1) ≤ b := by omega
  have hpL : ∀ k : ℕ, n0 ≤ k → k ≤ e → ∀ hk : k < b,
      s ⟨k, hk⟩ = bbPhase s ⟨e, by omega⟩ * bbRef k := by
    intro k hkn hke hk
    have hph := bbPhase_const_of_no_walls s hs k e hke (by omega)
      (fun u hku hue h1 h2 => hleft u (by omega) hue h1 h2)
    have hph' : bbPhase s ⟨k, hk⟩ = bbPhase s ⟨e, by omega⟩ := hph
    have href2 : bbRef k * bbRef k = 1 := by
      unfold bbRef; rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    calc s ⟨k, hk⟩ = bbRef k * (bbRef k * s ⟨k, hk⟩) := by rw [← mul_assoc, href2, one_mul]
      _ = bbRef k * bbPhase s ⟨k, hk⟩ := rfl
      _ = bbRef k * bbPhase s ⟨e, by omega⟩ := by rw [hph']
      _ = bbPhase s ⟨e, by omega⟩ * bbRef k := mul_comm _ _
  have hpR : ∀ k : ℕ, e + 1 ≤ k → k ≤ e + 2 * (j - d) + 1 → ∀ hk : k < b,
      s ⟨k, hk⟩ = bbPhase s ⟨e + 1, by omega⟩ * bbRef k := by
    intro k hke hkh hk
    have hph := bbPhase_const_of_no_walls s hs (e + 1) k hke hk
      (fun u heu huk h1 h2 => hright u heu (by omega) h1 h2)
    have hph' : bbPhase s ⟨k, hk⟩ = bbPhase s ⟨e + 1, by omega⟩ := hph.symm
    have href2 : bbRef k * bbRef k = 1 := by
      unfold bbRef; rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    calc s ⟨k, hk⟩ = bbRef k * (bbRef k * s ⟨k, hk⟩) := by rw [← mul_assoc, href2, one_mul]
      _ = bbRef k * bbPhase s ⟨k, hk⟩ := rfl
      _ = bbRef k * bbPhase s ⟨e + 1, by omega⟩ := by rw [hph']
      _ = bbPhase s ⟨e + 1, by omega⟩ * bbRef k := mul_comm _ _
  have hsum_ref : bbWindowSum (fun i : Fin b => bbRef i.1) (2 * (j + 1)) ((e : ℤ) - (2 * d : ℤ)) = 0 := by
    rw [← hn0_int]
    rcases bbWindowSum_eq_sum_Ico s (2 * (j + 1)) (n0 : ℤ) with ⟨a, c, hac, _, _, href_eq⟩
    rw [href_eq]
    -- Actually compute directly since n0 + 2*(j+1) ≤ b
    have hdirect : bbWindowSum (fun i : Fin b => bbRef i.1) (2 * (j + 1)) (n0 : ℤ) =
        ∑ k ∈ Finset.Ico n0 (n0 + 2 * (j + 1)), bbRef k := by
      unfold bbWindowSum bbExt
      refine Finset.sum_nbij (fun u : Fin (2 * (j + 1)) => n0 + u.1) ?_ ?_ ?_ ?_
      · intro u _; simp only [Finset.mem_Ico]; omega
      · intro u₁ _ u₂ _ heq; dsimp only at heq; ext; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨⟨k - n0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
      · intro u _
        have hnn : (0 : ℤ) ≤ (n0 : ℤ) + (u.1 : ℤ) := by omega
        have htn : ((n0 : ℤ) + (u.1 : ℤ)).toNat = n0 + u.1 := by omega
        have hlt : n0 + u.1 < b := by omega
        simp only [hnn, ↓reduceIte, htn, hlt, ↓reduceDIte]
    rw [← href_eq, hdirect]
    have hsq := bbRef_sum_Ico n0 (n0 + 2 * (j + 1))
    have hev : (n0 + 2 * (j + 1) - n0) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hsum_s : bbWindowSum s (2 * (j + 1)) ((e : ℤ) - (2 * d : ℤ)) = 2 * s ⟨e, by omega⟩ := by
    rw [← hn0_int]
    have hdirect : bbWindowSum s (2 * (j + 1)) (n0 : ℤ) =
        ∑ k ∈ Finset.Ico n0 (n0 + 2 * (j + 1)), if hk : k < b then s ⟨k, hk⟩ else 0 := by
      unfold bbWindowSum bbExt
      refine Finset.sum_nbij (fun u : Fin (2 * (j + 1)) => n0 + u.1) ?_ ?_ ?_ ?_
      · intro u _; simp only [Finset.mem_Ico]; omega
      · intro u₁ _ u₂ _ heq; dsimp only at heq; ext; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨⟨k - n0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
      · intro u _
        have hnn : (0 : ℤ) ≤ (n0 : ℤ) + (u.1 : ℤ) := by omega
        have htn : ((n0 : ℤ) + (u.1 : ℤ)).toNat = n0 + u.1 := by omega
        have hlt : n0 + u.1 < b := by omega
        simp only [hnn, ↓reduceIte, htn, hlt, ↓reduceDIte]
    rw [hdirect]
    have hsplit : Finset.Ico n0 (n0 + 2 * (j + 1)) =
        Finset.Ico n0 (e + 1) ∪ Finset.Ico (e + 1) (n0 + 2 * (j + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico n0 (e + 1)) (Finset.Ico (e + 1) (n0 + 2 * (j + 1))) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hodd_sum : ∀ a k : ℕ, ∑ u ∈ Finset.Ico a (a + (2 * k + 1)), bbRef u = bbRef a := by
      intro a k
      induction k with
      | zero =>
        have h1 : Finset.Ico a (a + 1) = {a} := by ext x; simp
        rw [h1, Finset.sum_singleton]
      | succ k ihk =>
        have h1 : Finset.Ico a (a + (2 * (k + 1) + 1)) =
            insert (a + (2 * k + 2)) (insert (a + (2 * k + 1)) (Finset.Ico a (a + (2 * k + 1)))) := by
          ext x; simp; omega
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ihk]
        simp only [bbRef]
        ring
    have hL : ∑ k ∈ Finset.Ico n0 (e + 1), (if hk : k < b then s ⟨k, hk⟩ else 0) = s ⟨e, by omega⟩ := by
      have h1 : ∑ k ∈ Finset.Ico n0 (e + 1), (if hk : k < b then s ⟨k, hk⟩ else 0) =
          bbPhase s ⟨e, by omega⟩ * ∑ k ∈ Finset.Ico n0 (n0 + (2 * d + 1)), bbRef k := by
        have heq : e + 1 = n0 + (2 * d + 1) := by omega
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_Ico.mp hk
        have hkb : k < b := by omega
        simp only [hkb, ↓reduceDIte]
        exact hpL k hk'.1 (by omega) hkb
      rw [h1, hodd_sum n0 d]
      have href_eq : bbRef n0 = bbRef e := by
        unfold bbRef
        have heq : e + 1 = (n0 + 1) + 2 * d := by omega
        rw [heq, pow_add (-1 : ℝ) (n0 + 1), pow_mul, neg_one_sq, one_pow, mul_one]
      rw [href_eq]
      unfold bbPhase
      have href2 : bbRef e * bbRef e = 1 := by
        unfold bbRef; rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      calc bbRef e * s ⟨e, by omega⟩ * bbRef e = (bbRef e * bbRef e) * s ⟨e, by omega⟩ := by ring
        _ = s ⟨e, by omega⟩ := by rw [href2, one_mul]
    have hR : ∑ k ∈ Finset.Ico (e + 1) (n0 + 2 * (j + 1)), (if hk : k < b then s ⟨k, hk⟩ else 0) =
        s ⟨e + 1, by omega⟩ := by
      have h1 : ∑ k ∈ Finset.Ico (e + 1) (n0 + 2 * (j + 1)), (if hk : k < b then s ⟨k, hk⟩ else 0) =
          bbPhase s ⟨e + 1, by omega⟩ * ∑ k ∈ Finset.Ico (e + 1) ((e + 1) + (2 * (j - d) + 1)), bbRef k := by
        have heq : n0 + 2 * (j + 1) = (e + 1) + (2 * (j - d) + 1) := by omega
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_Ico.mp hk
        have hkb : k < b := by omega
        simp only [hkb, ↓reduceDIte]
        exact hpR k hk'.1 (by omega) hkb
      rw [h1, hodd_sum (e + 1) (j - d)]
      unfold bbPhase
      have href2 : bbRef (e + 1) * bbRef (e + 1) = 1 := by
        unfold bbRef; rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      calc bbRef (e + 1) * s ⟨e + 1, by omega⟩ * bbRef (e + 1)
          = (bbRef (e + 1) * bbRef (e + 1)) * s ⟨e + 1, by omega⟩ := by ring
        _ = s ⟨e + 1, by omega⟩ := by rw [href2, one_mul]
    rw [hL, hR, ← he_wall]; ring
  rw [hsum_s, hsum_ref]
  rcases hs ⟨e, by omega⟩ with h | h <;> rw [h] <;> norm_num

private lemma bbEnergy_ge_jumps {b k' M : ℕ} (s : Fin b → ℝ) (t : Fin k' → Fin b)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hM : 1 ≤ M) (ht : StrictMono t)
    (hsep : ∀ (j : Fin k') (p : Fin b × Fin b),
      p.1.1 + 1 = p.2.1 → s p.1 = s p.2 →
      2 * M ≤ Int.natAbs (((t j).1 : ℤ) - (p.1.1 : ℤ)) ∧
      2 * M ≤ Int.natAbs (((t j).1 : ℤ) - (p.2.1 : ℤ))) :
    let J :=
      (Finset.univ.filter (fun p : Fin k' × Fin k' =>
        p.1.1 + 1 = p.2.1 ∧ bbPhase s (t p.1) ≠ bbPhase s (t p.2))).card
    (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) * (J : ℝ) ≤
      bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1) := by
  dsimp only
  let Jset := Finset.univ.filter (fun p : Fin k' × Fin k' =>
    p.1.1 + 1 = p.2.1 ∧ bbPhase s (t p.1) ≠ bbPhase s (t p.2))
  have hHS := bbWindow_hasSum s hs
  have hterm_nn : ∀ m : ℕ, 0 ≤ (1 / 2 : ℝ) * windowCoeff (m + 2) *
      ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
        ((bbWindowSum s (m + 2) n) ^ 2 -
         (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2) := by
    intro m
    have hc := (windowCoeff_eq_and_pos (m + 2) (by omega)).2
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => bbWindow_nonneg s hs (m + 2) n))
  -- Retain only even window lengths r = 2*(j+1) = (2*j) + 2 for j ∈ range M
  have heven_le :
      ∑ j ∈ Finset.range M,
        (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
          ∑ n ∈ Finset.Ico (-((2 * j + 1 : ℕ) : ℤ)) (b : ℤ),
            ((bbWindowSum s (2 * j + 2) n) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) ≤
      bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1) := by
    have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a₁ a₂ h => by dsimp only at h; omega
    have hsum_img :
        ∑ m ∈ (Finset.range M).image (fun j => 2 * j),
          (1 / 2 : ℝ) * windowCoeff (m + 2) *
            ∑ n ∈ Finset.Ico (-((m + 1 : ℕ) : ℤ)) (b : ℤ),
              ((bbWindowSum s (m + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (m + 2) n) ^ 2) =
        ∑ j ∈ Finset.range M,
          (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
            ∑ n ∈ Finset.Ico (-((2 * j + 1 : ℕ) : ℤ)) (b : ℤ),
              ((bbWindowSum s (2 * j + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) :=
      Finset.sum_image (fun a _ c _ h => hinj h)
    rw [← hsum_img]
    exact sum_le_hasSum _ (fun m _ => hterm_nn m) hHS
  -- For each j ∈ range M, restrict n to disjoint slices Ioo (t q.1) (t q.2) for q ∈ Jset
  have hdisj_slices :
      ∀ j ∈ Finset.range M,
        ∑ q ∈ Jset, ∑ n ∈ Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ),
          ((bbWindowSum s (2 * j + 2) n) ^ 2 -
           (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) ≤
        ∑ n ∈ Finset.Ico (-((2 * j + 1 : ℕ) : ℤ)) (b : ℤ),
          ((bbWindowSum s (2 * j + 2) n) ^ 2 -
           (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
    intro j _
    have hpd : (Jset : Set (Fin k' × Fin k')).PairwiseDisjoint
        (fun q => Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hq₁).2.1
      have h2 := (Finset.mem_filter.mp hq₂).2.1
      have hx1 := Finset.mem_Ioo.mp hx₁
      have hx2 := Finset.mem_Ioo.mp hx₂
      rcases lt_trichotomy q₁.1.1 q₂.1.1 with hlt | heq | hgt
      · have hle : q₁.2 ≤ q₂.1 := by exact Fin.le_def.mpr (by omega)
        have htle : (t q₁.2).1 ≤ (t q₂.1).1 := Fin.le_def.mp (ht.monotone hle)
        omega
      · apply hne; ext <;> omega
      · have hle : q₂.2 ≤ q₁.1 := by exact Fin.le_def.mpr (by omega)
        have htle : (t q₂.2).1 ≤ (t q₁.1).1 := Fin.le_def.mp (ht.monotone hle)
        omega
    rw [← Finset.sum_biUnion hpd]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => bbWindow_nonneg s hs (2 * j + 2) n)
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
    have hx' := Finset.mem_Ioo.mp hxq
    simp only [Finset.mem_Ico]
    exact ⟨by omega, lt_trans hx'.2 (by exact_mod_cast (t q.2).2)⟩
  -- Swap j and q: show each q ∈ Jset contributes at least 1 - 1 / (2*M + 1)
  have hper_q : ∀ q ∈ Jset,
      1 - 1 / ((2 * M + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range M,
          (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
            ∑ n ∈ Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ),
              ((bbWindowSum s (2 * j + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
    intro q hq
    have hq_adj : q.1.1 + 1 = q.2.1 := (Finset.mem_filter.mp hq).2.1
    have hq_ne : bbPhase s (t q.1) ≠ bbPhase s (t q.2) := (Finset.mem_filter.mp hq).2.2
    have ht_lt : (t q.1).1 < (t q.2).1 := ht (Fin.lt_def.mpr (by omega))
    let lo := (t q.1).1
    let hi := (t q.2).1
    have hhi_b : hi < b := (t q.2).2
    let wq := (Finset.Ico lo hi).filter (fun e => ∃ h1 : e < b, ∃ h2 : e + 1 < b,
      s ⟨e, h1⟩ = s ⟨e + 1, h2⟩)
    have hwq_pos : 1 ≤ wq.card := by
      by_contra h0
      have hemp : wq = ∅ := Finset.card_eq_zero.mp (by omega)
      have hno : ∀ k : ℕ, lo ≤ k → k < hi → ∀ h1 : k < b, ∀ h2 : k + 1 < b,
          s ⟨k, h1⟩ ≠ s ⟨k + 1, h2⟩ := by
        intro k hlo hhi h1 h2 heq
        have hmem : k ∈ wq := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, h1, h2, heq⟩
        rw [hemp] at hmem; exact Finset.notMem_empty k hmem
      have hsame := bbPhase_const_of_no_walls s hs lo hi (le_of_lt ht_lt) hhi_b hno
      exact hq_ne hsame
    have hwq_sep : ∀ e ∈ wq, lo + 2 * M ≤ e ∧ e + 1 + 2 * M ≤ hi := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hIco, h1, h2, hwall⟩
      have hIco' := Finset.mem_Ico.mp hIco
      have hsep1 := hsep q.1 (⟨e, h1⟩, ⟨e + 1, h2⟩) rfl hwall
      have hsep2 := hsep q.2 (⟨e, h1⟩, ⟨e + 1, h2⟩) rfl hwall
      dsimp only at hsep1 hsep2
      exact ⟨by omega, by omega⟩
    by_cases h2w : 2 ≤ wq.card
    · -- Retain only j = 0 (r = 2): at least 2 walls each contributing 2/3, total ≥ 4/3 > 1
      have hj0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hle_sum :
          (1 / 2 : ℝ) * windowCoeff 2 *
            ∑ n ∈ Finset.Ioo (lo : ℤ) (hi : ℤ),
              ((bbWindowSum s 2 n) ^ 2 - (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) ≤
          ∑ j ∈ Finset.range M,
            (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
              ∑ n ∈ Finset.Ioo (lo : ℤ) (hi : ℤ),
                ((bbWindowSum s (2 * j + 2) n) ^ 2 -
                 (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
        exact Finset.single_le_sum (f := fun j =>
          (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
            ∑ n ∈ Finset.Ioo (lo : ℤ) (hi : ℤ),
              ((bbWindowSum s (2 * j + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2))
          (fun j _ => mul_nonneg (by have := (windowCoeff_eq_and_pos (2 * j + 2) (by omega)).2; positivity)
            (Finset.sum_nonneg (fun n _ => bbWindow_nonneg s hs (2 * j + 2) n))) hj0
      have himg_sub : wq.image (fun e : ℕ => (e : ℤ)) ⊆ Finset.Ioo (lo : ℤ) (hi : ℤ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        have hs' := hwq_sep e he
        simp only [Finset.mem_Ioo]; omega
      have hsub_ge :
          ∑ n ∈ wq.image (fun e : ℕ => (e : ℤ)),
            ((bbWindowSum s 2 n) ^ 2 - (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) ≤
          ∑ n ∈ Finset.Ioo (lo : ℤ) (hi : ℤ),
            ((bbWindowSum s 2 n) ^ 2 - (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun n _ _ => bbWindow_nonneg s hs 2 n)
      have himg_val :
          ∑ n ∈ wq.image (fun e : ℕ => (e : ℤ)),
            ((bbWindowSum s 2 n) ^ 2 - (bbWindowSum (fun i : Fin b => bbRef i.1) 2 n) ^ 2) =
          4 * (wq.card : ℝ) := by
        rw [Finset.sum_image (fun a _ c _ h => by omega)]
        have h4 : ∑ e ∈ wq,
            ((bbWindowSum s 2 (e : ℤ)) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) 2 (e : ℤ)) ^ 2) =
            ∑ _e ∈ wq, (4 : ℝ) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2, hwall⟩
          exact bbWindow_len2_wall_val s hs (⟨e, h1⟩, ⟨e + 1, h2⟩) rfl hwall
        rw [h4, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hw2 : (1 / 2 : ℝ) * windowCoeff 2 = 1 / 6 := by unfold windowCoeff; norm_num
      have hcard2 : (2 : ℝ) ≤ (wq.card : ℝ) := by exact_mod_cast h2w
      have hinv_nn : (0 : ℝ) ≤ 1 / ((2 * M + 1 : ℕ) : ℝ) := by positivity
      dsimp only [lo, hi] at hle_sum hsub_ge
      rw [hw2] at hle_sum
      linarith
    · -- Exactly 1 wall e in wq
      have hcard1 : wq.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨e, hwe⟩
      have he_mem : e ∈ wq := by rw [hwe]; exact Finset.mem_singleton_self e
      rcases Finset.mem_filter.mp he_mem with ⟨_, h1, h2, he_wall⟩
      have he_sep := hwq_sep e he_mem
      have hleft : ∀ k : ℕ, lo ≤ k → k < e → ∀ hk1 : k < b, ∀ hk2 : k + 1 < b,
          s ⟨k, hk1⟩ ≠ s ⟨k + 1, hk2⟩ := by
        intro k hlo hke hk1 hk2 heq
        have hmem : k ∈ wq := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, hk1, hk2, heq⟩
        rw [hwe, Finset.mem_singleton] at hmem
        omega
      have hright : ∀ k : ℕ, e + 1 ≤ k → k < hi → ∀ hk1 : k < b, ∀ hk2 : k + 1 < b,
          s ⟨k, hk1⟩ ≠ s ⟨k + 1, hk2⟩ := by
        intro k hek khi hk1 hk2 heq
        have hmem : k ∈ wq := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, khi⟩, hk1, hk2, heq⟩
        rw [hwe, Finset.mem_singleton] at hmem
        omega
      rw [← even_window_telescope M]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjM : j < M := Finset.mem_range.mp hj
      let S_j := (Finset.range (j + 1)).image (fun d : ℕ => (e : ℤ) - (2 * d : ℤ))
      have hSj_sub : S_j ⊆ Finset.Ioo (lo : ℤ) (hi : ℤ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        have hdj : d < j + 1 := Finset.mem_range.mp hd
        simp only [Finset.mem_Ioo]; omega
      have hsum_Sj :
          ∑ n ∈ S_j,
            ((bbWindowSum s (2 * j + 2) n) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) ≤
          ∑ n ∈ Finset.Ioo (lo : ℤ) (hi : ℤ),
            ((bbWindowSum s (2 * j + 2) n) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSj_sub
          (fun n _ _ => bbWindow_nonneg s hs (2 * j + 2) n)
      have hSj_val :
          ∑ n ∈ S_j,
            ((bbWindowSum s (2 * j + 2) n) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) =
          4 * ((j + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun a _ c _ h => by omega)]
        have h4 : ∑ d ∈ Finset.range (j + 1),
            ((bbWindowSum s (2 * j + 2) ((e : ℤ) - (2 * d : ℤ))) ^ 2 -
             (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) ((e : ℤ) - (2 * d : ℤ))) ^ 2) =
            ∑ _d ∈ Finset.range (j + 1), (4 : ℝ) := by
          refine Finset.sum_congr rfl (fun d hd => ?_)
          have hdj : d ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have h2j2 : 2 * j + 2 = 2 * (j + 1) := by omega
          rw [h2j2]
          exact bbWindow_single_wall_even_val s hs lo hi e j d (by omega) (by omega)
            hdj (by omega) hhi_b hleft hright he_wall
        rw [h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have hcoeff_eq :
          (1 / 2 : ℝ) * windowCoeff (2 * j + 2) * (4 * ((j + 1 : ℕ) : ℝ)) =
            (2 : ℝ) / (((2 * (j + 1) : ℕ) : ℝ) ^ 2 - 1) := by
        unfold windowCoeff
        have h2j2 : 2 * j + 2 = 2 * (j + 1) := by omega
        rw [h2j2]
        have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
        push_cast at hne ⊢
        field_simp
        ring
      have hc_nn : 0 ≤ (1 / 2 : ℝ) * windowCoeff (2 * j + 2) := by
        have := (windowCoeff_eq_and_pos (2 * j + 2) (by omega)).2; positivity
      have hstep := mul_le_mul_of_nonneg_left hsum_Sj hc_nn
      rw [hSj_val, hcoeff_eq] at hstep
      exact hstep
  have hJ_bound :
      (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) * (Jset.card : ℝ) ≤
        ∑ j ∈ Finset.range M,
          (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
            ∑ n ∈ Finset.Ico (-((2 * j + 1 : ℕ) : ℤ)) (b : ℤ),
              ((bbWindowSum s (2 * j + 2) n) ^ 2 -
               (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
    calc (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) * (Jset.card : ℝ)
        = ∑ _q ∈ Jset, (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Jset, ∑ j ∈ Finset.range M,
            (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
              ∑ n ∈ Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ),
                ((bbWindowSum s (2 * j + 2) n) ^ 2 -
                 (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) :=
          Finset.sum_le_sum (fun q hq => hper_q q hq)
      _ = ∑ j ∈ Finset.range M, ∑ q ∈ Jset,
            (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
              ∑ n ∈ Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ),
                ((bbWindowSum s (2 * j + 2) n) ^ 2 -
                 (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range M,
            (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
              ∑ q ∈ Jset, ∑ n ∈ Finset.Ioo ((t q.1).1 : ℤ) ((t q.2).1 : ℤ),
                ((bbWindowSum s (2 * j + 2) n) ^ 2 -
                 (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
          refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ j ∈ Finset.range M,
            (1 / 2 : ℝ) * windowCoeff (2 * j + 2) *
              ∑ n ∈ Finset.Ico (-((2 * j + 1 : ℕ) : ℤ)) (b : ℤ),
                ((bbWindowSum s (2 * j + 2) n) ^ 2 -
                 (bbWindowSum (fun i : Fin b => bbRef i.1) (2 * j + 2) n) ^ 2) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hc_nn : 0 ≤ (1 / 2 : ℝ) * windowCoeff (2 * j + 2) := by
            have := (windowCoeff_eq_and_pos (2 * j + 2) (by omega)).2; positivity
          exact mul_le_mul_of_nonneg_left (hdisj_slices j hj) hc_nn
  exact le_trans hJ_bound heven_le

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
        bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) := by
  refine ⟨windowCoeff_eq_and_pos, hasSum_window_telescope, ?_, even_window_telescope, ?_⟩
  · intro b s hs
    exact ⟨fun m n => bbWindow_nonneg s hs (m + 2) n, bbWindow_hasSum s hs,
      bbEnergy_ge_two_thirds_walls s hs⟩
  · intro b k' M γ s t hs hγ0 hγ1 hM hMγ ht hsep
    dsimp only
    set J := (Finset.univ.filter (fun p : Fin k' × Fin k' =>
      p.1.1 + 1 = p.2.1 ∧ bbPhase s (t p.1) ≠ bbPhase s (t p.2))).card
    have hW := bbEnergy_ge_two_thirds_walls s hs
    have hJ := bbEnergy_ge_jumps s t hs hM ht hsep
    have h1 : (1 - γ / 4) * (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) ≥ 1 - γ / 2 := by
      have h2 : 1 - γ / 4 ≤ 1 - 1 / ((2 * M + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    have hcomb1 : (γ / 4) * ((2 / 3 : ℝ) * (bbWallCount s : ℝ)) +
        (1 - γ / 4) * ((1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) * (J : ℝ)) ≤
        bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1) := by
      have hw' : (γ / 4) * ((2 / 3 : ℝ) * (bbWallCount s : ℝ)) ≤
          (γ / 4) * (bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) :=
        mul_le_mul_of_nonneg_left hW (by linarith)
      have hj' : (1 - γ / 4) * ((1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) * (J : ℝ)) ≤
          (1 - γ / 4) * (bbEnergy s - bbEnergy (fun i : Fin b => bbRef i.1)) :=
        mul_le_mul_of_nonneg_left hJ (by linarith)
      linarith
    nlinarith

/-! ### 4. Alternating Gaussian Poisson Summation and Satellite Field Lower Bound -/

private def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k
    · simp
    · simp
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma summable_exp_neg_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => le_of_lt (Real.exp_pos _)) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

private lemma tsum_int_split_parity {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1)) := by
  have h1 : Summable (fun k : ℤ => f (2 * k)) := hf.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun k : ℤ => f (2 * k + 1)) := hf.comp_injective (fun a b h => by omega)
  have hsum : HasSum (f ∘ intParityEquiv) ((∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1))) :=
    HasSum.sum h1.hasSum h2.hasSum
  have htot := (Equiv.hasSum_iff intParityEquiv).mp hsum
  exact htot.tsum_eq

private lemma altGaussian_poisson_and_pos (v : ℝ) (hv : 0 < v) :
    altGaussian v =
      Real.sqrt (Real.pi / v) *
        ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) ∧
    0 < altGaussian v := by
  have hsum_all : Summable (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) * v)) := by
    convert summable_exp_neg_int_sq hv using 1; ext n; ring_nf
  have hsum_alt : Summable (fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) * v)) hsum_all ?_
    intro n
    rw [norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    have h1 : ‖(-1 : ℝ) ^ n‖ = 1 := by simp
    rw [h1, one_mul]
  have halt_split : altGaussian v =
      2 * (∑' k : ℤ, Real.exp (-((2 * k : ℤ) : ℝ) ^ 2 * v)) -
        (∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) * v)) := by
    unfold altGaussian
    rw [tsum_int_split_parity hsum_alt, tsum_int_split_parity hsum_all]
    have hev : (∑' k : ℤ, (-1 : ℝ) ^ (2 * k) * Real.exp (-((2 * k : ℤ) : ℝ) ^ 2 * v)) =
        ∑' k : ℤ, Real.exp (-((2 * k : ℤ) : ℝ) ^ 2 * v) := by
      congr 1; ext k
      have : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_zpow ⟨k, by omega⟩
      rw [this, one_mul]
    have hodd : (∑' k : ℤ, (-1 : ℝ) ^ (2 * k + 1) * Real.exp (-((2 * k + 1 : ℤ) : ℝ) ^ 2 * v)) =
        -(∑' k : ℤ, Real.exp (-((2 * k + 1 : ℤ) : ℝ) ^ 2 * v)) := by
      rw [← tsum_neg]
      congr 1; ext k
      have : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_zpow ⟨k, rfl⟩
      rw [this]; ring
    rw [hev, hodd]
    ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp1 := Real.tsum_exp_neg_mul_int_sq (a := 4 * v / Real.pi) (by positivity)
  have hp2 := Real.tsum_exp_neg_mul_int_sq (a := v / Real.pi) (by positivity)
  have hrew1 : (∑' k : ℤ, Real.exp (-((2 * k : ℤ) : ℝ) ^ 2 * v)) =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / v) *
        (∑' m : ℤ, Real.exp (-(Real.pi ^ 2) / (4 * v) * (m : ℝ) ^ 2)) := by
    have hlhs : (fun k : ℤ => Real.exp (-((2 * k : ℤ) : ℝ) ^ 2 * v)) =
        (fun k : ℤ => Real.exp (-Real.pi * (4 * v / Real.pi) * (k : ℝ) ^ 2)) := by
      ext k; congr 1; push_cast; field_simp; ring
    have hrhs_exp : (fun m : ℤ => Real.exp (-Real.pi / (4 * v / Real.pi) * (m : ℝ) ^ 2)) =
        (fun m : ℤ => Real.exp (-(Real.pi ^ 2) / (4 * v) * (m : ℝ) ^ 2)) := by
      ext m; congr 1; field_simp
    have hsqrt : (1 : ℝ) / (4 * v / Real.pi) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt (Real.pi / v) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt (4 * v / Real.pi) = 2 * Real.sqrt (v / Real.pi) := by
        rw [show 4 * v / Real.pi = 4 * (v / Real.pi) by ring, Real.sqrt_mul (by norm_num)]
        norm_num
      rw [h1, Real.sqrt_div (le_of_lt hv), Real.sqrt_div (le_of_lt hpi)]
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
      have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
      field_simp
    rw [hlhs, hp1, hrhs_exp, hsqrt]
  have hrew2 : (∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) * v)) =
      Real.sqrt (Real.pi / v) *
        (∑' k : ℤ, Real.exp (-(Real.pi ^ 2) / v * (k : ℝ) ^ 2)) := by
    have hlhs : (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) * v)) =
        (fun n : ℤ => Real.exp (-Real.pi * (v / Real.pi) * (n : ℝ) ^ 2)) := by
      ext n; congr 1; field_simp
    have hrhs_exp : (fun k : ℤ => Real.exp (-Real.pi / (v / Real.pi) * (k : ℝ) ^ 2)) =
        (fun k : ℤ => Real.exp (-(Real.pi ^ 2) / v * (k : ℝ) ^ 2)) := by
      ext k; congr 1; field_simp
    have hsqrt : (1 : ℝ) / (v / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / v) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt hv), Real.sqrt_div (le_of_lt hpi)]
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
      have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
      field_simp
    rw [hlhs, hp2, hrhs_exp, hsqrt]
  have hsum_dual : Summable (fun m : ℤ => Real.exp (-(Real.pi ^ 2) / (4 * v) * (m : ℝ) ^ 2)) := by
    convert summable_exp_neg_int_sq (c := Real.pi ^ 2 / (4 * v)) (by positivity) using 1
    ext m; congr 1; ring
  have hdual_split := tsum_int_split_parity hsum_dual
  have heq_poisson : altGaussian v =
      Real.sqrt (Real.pi / v) *
        ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) := by
    rw [halt_split, hrew1, hrew2, hdual_split]
    have hev_eq : (∑' k : ℤ, Real.exp (-(Real.pi ^ 2) / (4 * v) * ((2 * k : ℤ) : ℝ) ^ 2)) =
        ∑' k : ℤ, Real.exp (-(Real.pi ^ 2) / v * (k : ℝ) ^ 2) := by
      congr 1; ext k; congr 1; push_cast; ring
    have hodd_eq : (∑' q : ℤ, Real.exp (-(Real.pi ^ 2) / (4 * v) * ((2 * q + 1 : ℤ) : ℝ) ^ 2)) =
        ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) := by
      congr 1; ext q; congr 1; push_cast; ring
    rw [hev_eq, hodd_eq]
    ring
  refine ⟨heq_poisson, ?_⟩
  rw [heq_poisson]
  have hsum_q : Summable (fun q : ℤ => Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v)) := by
    have h1 : Summable (fun q : ℤ => Real.exp (-(Real.pi ^ 2) / (4 * v) * ((2 * q + 1 : ℤ) : ℝ) ^ 2)) :=
      hsum_dual.comp_injective (show Function.Injective (fun q : ℤ => 2 * q + 1) from
        fun a b h => by dsimp only at h; omega)
    convert h1 using 1
    ext q; congr 1; push_cast; ring
  have hpos_q : 0 < ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) :=
    lt_of_lt_of_le (Real.exp_pos _) (hsum_q.le_tsum (0 : ℤ) (fun q _ => le_of_lt (Real.exp_pos _)))
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hpi hv)) hpos_q

private def natIntEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  invFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr ((-z - 1).toNat)
  left_inv x := by
    rcases x with n | n
    · simp
    · have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hlt, ↓reduceIte]
      congr 1; omega
  right_inv z := by
    by_cases h : 0 ≤ z
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma altGaussian_le_one (v : ℝ) (hv : 0 < v) : altGaussian v ≤ 1 := by
  have hsum_alt : Summable (fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v)) := by
    have hsum_all : Summable (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) * v)) := by
      convert summable_exp_neg_int_sq hv using 1; ext n; ring_nf
    refine Summable.of_norm_bounded (g := fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) * v)) hsum_all ?_
    intro n; rw [norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]; simp
  let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * v)
  have ha_sum : Summable a := by
    have h1 := (summable_int_iff_summable_nat_and_neg.mp hsum_alt).1
    have h2 : Summable (fun n : ℕ => (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ) * Real.exp (-((((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v)) :=
      h1.comp_injective Nat.succ_injective
    convert h2 using 1
    ext n
    simp only [a, Int.cast_natCast, zpow_natCast]
  have hsym : altGaussian v = 1 + 2 * ∑' n : ℕ, a n := by
    unfold altGaussian
    have hnat_sum : Summable (fun n : ℕ => (-1 : ℝ) ^ (n : ℤ) * Real.exp (-((n : ℝ) ^ 2) * v)) := by
      simpa only [Int.cast_natCast] using (summable_int_iff_summable_nat_and_neg.mp hsum_alt).1
    have hneg_pt : ∀ n : ℕ,
        (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v) = a n := by
      intro n
      have h1 : (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ (n + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have h2 : ((-((n + 1 : ℕ) : ℤ) : ℝ)) ^ 2 = (((n + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; ring
      dsimp only [a]; rw [h1, h2]
    have hneg1 : Summable (fun n : ℕ =>
        (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v)) := by
      simpa only [hneg_pt] using ha_sum
    have hsplit_int :
        ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v) =
          (∑' n : ℕ, (-1 : ℝ) ^ (n : ℤ) * Real.exp (-((n : ℝ) ^ 2) * v)) +
          (∑' n : ℕ, (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v)) := by
      have hhs1 : HasSum (((fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v)) ∘ natIntEquiv) ∘ Sum.inl)
          (∑' n : ℕ, (-1 : ℝ) ^ (n : ℤ) * Real.exp (-((n : ℝ) ^ 2) * v)) := by
        simpa only [Function.comp_def, natIntEquiv, Equiv.coe_fn_mk, Int.cast_natCast] using hnat_sum.hasSum
      have hhs2 : HasSum (((fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2) * v)) ∘ natIntEquiv) ∘ Sum.inr)
          (∑' n : ℕ, (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v)) := by
        simpa only [Function.comp_def, natIntEquiv, Equiv.coe_fn_mk, Int.cast_neg] using hneg1.hasSum
      have hhs := HasSum.sum hhs1 hhs2
      exact ((Equiv.hasSum_iff natIntEquiv).mp hhs).tsum_eq
    rw [hsplit_int, hnat_sum.tsum_eq_zero_add]
    have h0 : (-1 : ℝ) ^ ((0 : ℕ) : ℤ) * Real.exp (-(((0 : ℕ) : ℝ) ^ 2) * v) = 1 := by simp
    have hpos_eq : (∑' n : ℕ, (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * v)) =
        ∑' n : ℕ, a n := by
      simp only [a, zpow_natCast]
    have hneg_eq : (∑' n : ℕ, (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) * v)) =
        ∑' n : ℕ, a n := by
      congr 1; funext n; exact hneg_pt n
    rw [h0, hpos_eq, hneg_eq]; ring
  have ha_le : ∑' n : ℕ, a n ≤ 0 := by
    have hpair : ∑' n : ℕ, a n = ∑' k : ℕ, (a (2 * k) + a (2 * k + 1)) := by
      have hev : Summable (fun k : ℕ => a (2 * k)) := ha_sum.comp_injective (fun x y h => by omega)
      have hodd : Summable (fun k : ℕ => a (2 * k + 1)) := ha_sum.comp_injective (fun x y h => by omega)
      rw [hev.tsum_add hodd]
      have hhs : HasSum (a ∘ natSumEquiv) ((∑' k : ℕ, a (2 * k)) + (∑' k : ℕ, a (2 * k + 1))) :=
        HasSum.sum hev.hasSum hodd.hasSum
      exact ((Equiv.hasSum_iff natSumEquiv).mp hhs).tsum_eq
    rw [hpair]
    have hsum_pair : Summable (fun k : ℕ => a (2 * k) + a (2 * k + 1)) :=
      (ha_sum.comp_injective (fun x y h => by omega)).add
        (ha_sum.comp_injective (fun x y h => by omega))
    refine tsum_nonpos (fun k => ?_)
    dsimp only [a]
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [h1, h2]
    have hexp : Real.exp (-(((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2) * v) ≤
        Real.exp (-(((2 * k + 1 : ℕ) : ℝ) ^ 2) * v) := by
      apply Real.exp_le_exp.mpr
      have hle : (((2 * k + 1 : ℕ) : ℝ)) ^ 2 ≤ (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2 := by
        have : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 1 + 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
      nlinarith
    linarith
  linarith

private lemma betaIntegral_pos_and_lower (h : ℝ) (hh : 0 < h) :
    0 < betaIntegral h ∧
    Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h) ≤ betaIntegral h := by
  let g : ℝ → ℝ := fun v =>
    (Real.exp (-(h ^ 2) * v) / v) *
      ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v)
  have hg_nn : ∀ v ∈ Set.Ioi (0 : ℝ), 0 ≤ g v := by
    intro v hv
    have hv_pos : 0 < v := hv
    exact mul_nonneg (by positivity) (tsum_nonneg (fun q => le_of_lt (Real.exp_pos _)))
  have hg_le_maj : ∀ v ∈ Set.Ioi (0 : ℝ),
      g v ≤ Real.exp (-(h ^ 2) * v) / Real.sqrt (Real.pi * v) := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hpo := (altGaussian_poisson_and_pos v hv_pos).1
    have hle1 := altGaussian_le_one v hv_pos
    have hsum_eq : ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) =
        altGaussian v / Real.sqrt (Real.pi / v) := by
      have hs : 0 < Real.sqrt (Real.pi / v) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hv_pos)
      rw [hpo, mul_div_cancel_left₀ _ (ne_of_gt hs)]
    dsimp only [g]
    rw [hsum_eq]
    have hcoeff : Real.exp (-(h ^ 2) * v) / v / Real.sqrt (Real.pi / v) =
        Real.exp (-(h ^ 2) * v) / Real.sqrt (Real.pi * v) := by
      rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_mul (le_of_lt Real.pi_pos)]
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt (le_of_lt hv_pos)
      have hv_ne : v ≠ 0 := ne_of_gt hv_pos
      field_simp
      exact Real.sq_sqrt (le_of_lt hv_pos)
    have hrew : (Real.exp (-(h ^ 2) * v) / v) * (altGaussian v / Real.sqrt (Real.pi / v)) =
        (Real.exp (-(h ^ 2) * v) / Real.sqrt (Real.pi * v)) * altGaussian v := by
      rw [← hcoeff]; ring
    rw [hrew]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hmaj_int : MeasureTheory.IntegrableOn
      (fun v : ℝ => Real.exp (-(h ^ 2) * v) / Real.sqrt (Real.pi * v)) (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, MeasureTheory.integrableOn_union]
    constructor
    · -- On Ioc 0 1, bounded by (1/√π) * v^(-1/2)
      have hrpow : MeasureTheory.IntegrableOn (fun v : ℝ => (Real.sqrt Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)))
          (Set.Ioc (0 : ℝ) 1) := by
        have h1 : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        exact (h1.1).const_mul _
      refine hrpow.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
          (Continuous.continuousOn (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))) ?_
        intro v hv
        exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hv.1))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with v hv
        have hv_pos : 0 < v := hv.1
        rw [Real.norm_of_nonneg (by positivity)]
        rw [Real.sqrt_mul (le_of_lt Real.pi_pos), div_eq_mul_inv, mul_inv,
          Real.sqrt_eq_rpow v, ← Real.rpow_neg (le_of_lt hv_pos)]
        have hexp1 : Real.exp (-(h ^ 2) * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-(h ^ 2) * v) * ((Real.sqrt Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)))
            ≤ 1 * ((Real.sqrt Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp1 (by positivity)
          _ = (Real.sqrt Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)) := one_mul _
    · -- On Ioi 1, bounded by (1/√π) * exp(-h² * v)
      have hexp_int : MeasureTheory.IntegrableOn
          (fun v : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(h ^ 2) * v)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by nlinarith : -(h ^ 2) < 0) 1).const_mul _
      refine hexp_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
          (Continuous.continuousOn (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))) ?_
        intro v hv
        exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (lt_trans zero_lt_one hv)))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
        have hv1 : 1 < v := hv
        have hv_pos : 0 < v := lt_trans zero_lt_one hv1
        rw [Real.norm_of_nonneg (by positivity)]
        rw [Real.sqrt_mul (le_of_lt Real.pi_pos)]
        have hsv : 1 ≤ Real.sqrt v := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hv1)
        have h1 : Real.sqrt Real.pi ≤ Real.sqrt Real.pi * Real.sqrt v :=
          le_mul_of_one_le_right (le_of_lt (Real.sqrt_pos.mpr Real.pi_pos)) hsv
        have h2 : Real.exp (-(h ^ 2) * v) / (Real.sqrt Real.pi * Real.sqrt v) ≤
            Real.exp (-(h ^ 2) * v) / Real.sqrt Real.pi :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.sqrt_pos.mpr Real.pi_pos) h1
        simpa [div_eq_mul_inv, mul_comm] using h2
  have hg_meas : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Measurable (fun v : ℝ => Real.exp (-(h ^ 2) * v) / v) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div measurable_id
    have h2 : Measurable (fun v : ℝ =>
        ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v)) := by
      refine Measurable.tsum (fun q => ?_)
      exact Real.measurable_exp.comp (measurable_const.div measurable_id)
    exact (h1.mul h2).aestronglyMeasurable
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine hmaj_int.mono' hg_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (hg_nn v hv)]
    exact hg_le_maj v hv
  -- Lower bound via Icc (1/h) (2/h) ⊆ Ioi 0
  have hsub : Set.Icc (1 / h) (2 / h) ⊆ Set.Ioi (0 : ℝ) := by
    intro v hv; exact lt_of_lt_of_le (by positivity) hv.1
  have hmono_set : ∫ v in Set.Icc (1 / h) (2 / h), g v ≤ betaIntegral h :=
    MeasureTheory.setIntegral_mono_set hg_int
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)
      (Filter.Eventually.of_forall hsub)
  have hpoint_low : ∀ v ∈ Set.Icc (1 / h) (2 / h),
      Real.exp (-(2 + Real.pi ^ 2 / 4) * h) * v⁻¹ ≤ g v := by
    intro v hv
    have hv_pos : 0 < v := hsub hv
    have hsum_q : Summable (fun q : ℤ => Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v)) := by
      have h0 := summable_exp_neg_int_sq (c := Real.pi ^ 2 / (4 * v)) (by positivity)
      have h1 : Summable (fun q : ℤ => Real.exp (-(Real.pi ^ 2 / (4 * v)) * ((2 * q + 1 : ℤ) : ℝ) ^ 2)) :=
        h0.comp_injective (show Function.Injective (fun q : ℤ => 2 * q + 1) from
          fun a b hab => by dsimp only at hab; omega)
      convert h1 using 1
      ext q; congr 1; push_cast; ring
    have hq0 : Real.exp (-(Real.pi ^ 2) / (4 * v)) ≤
        ∑' q : ℤ, Real.exp (-(Real.pi ^ 2) * ((q : ℝ) + 1 / 2) ^ 2 / v) := by
      have h := hsum_q.le_tsum (0 : ℤ) (fun q _ => le_of_lt (Real.exp_pos _))
      convert h using 1
      congr 1; norm_num; ring
    have h1 : (Real.exp (-(h ^ 2) * v) / v) * Real.exp (-(Real.pi ^ 2) / (4 * v)) ≤ g v :=
      mul_le_mul_of_nonneg_left hq0 (by positivity)
    have hexp_ge : Real.exp (-(2 + Real.pi ^ 2 / 4) * h) ≤
        Real.exp (-(h ^ 2) * v) * Real.exp (-(Real.pi ^ 2) / (4 * v)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hv_hi : v ≤ 2 / h := hv.2
      have hv_lo : 1 / h ≤ v := hv.1
      have hterm1 : -(2 * h) ≤ -(h ^ 2) * v := by
        have : h ^ 2 * v ≤ h ^ 2 * (2 / h) := mul_le_mul_of_nonneg_left hv_hi (by positivity)
        have h2 : h ^ 2 * (2 / h) = 2 * h := by field_simp
        linarith
      have hterm2 : -(Real.pi ^ 2 / 4 * h) ≤ -(Real.pi ^ 2) / (4 * v) := by
        have hinv : v⁻¹ ≤ h := by
          rw [inv_le_comm₀ hv_pos hh]; simpa [one_div] using hv_lo
        have hpi4 : 0 ≤ Real.pi ^ 2 / 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hinv hpi4
        have hrew : -(Real.pi ^ 2) / (4 * v) = -(Real.pi ^ 2 / 4 * v⁻¹) := by ring
        rw [hrew]; linarith
      linarith
    have h2 : Real.exp (-(2 + Real.pi ^ 2 / 4) * h) * v⁻¹ ≤
        (Real.exp (-(h ^ 2) * v) / v) * Real.exp (-(Real.pi ^ 2) / (4 * v)) := by
      have : (Real.exp (-(h ^ 2) * v) / v) * Real.exp (-(Real.pi ^ 2) / (4 * v)) =
          (Real.exp (-(h ^ 2) * v) * Real.exp (-(Real.pi ^ 2) / (4 * v))) * v⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    exact le_trans h2 h1
  have hlow_int : MeasureTheory.IntegrableOn
      (fun v : ℝ => Real.exp (-(2 + Real.pi ^ 2 / 4) * h) * v⁻¹) (Set.Icc (1 / h) (2 / h)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_const.mul (continuousOn_inv₀.mono (fun v hv => ne_of_gt (hsub hv)))
  have hval_low :
      ∫ v in Set.Icc (1 / h) (2 / h), Real.exp (-(2 + Real.pi ^ 2 / 4) * h) * v⁻¹ =
        Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt hh))]
    rw [integral_inv_of_pos (by positivity) (by positivity)]
    have hdiv : (2 / h) / (1 / h) = 2 := by field_simp
    rw [hdiv, mul_comm]
  have hge : Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h) ≤ betaIntegral h := by
    calc Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h)
        = ∫ v in Set.Icc (1 / h) (2 / h), Real.exp (-(2 + Real.pi ^ 2 / 4) * h) * v⁻¹ :=
          hval_low.symm
      _ ≤ ∫ v in Set.Icc (1 / h) (2 / h), g v :=
          MeasureTheory.setIntegral_mono_on hlow_int (hg_int.mono_set hsub) measurableSet_Icc hpoint_low
      _ ≤ betaIntegral h := hmono_set
  have hpos : 0 < Real.log 2 * Real.exp (-(2 + Real.pi ^ 2 / 4) * h) :=
    mul_pos (Real.log_pos (by norm_num)) (Real.exp_pos _)
  exact ⟨lt_of_lt_of_le hpos hge, hge⟩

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
      0 ≤ Fbb + Fbs + Fss ∧ (1 ≤ W + Q → 0 < Fbb + Fbs + Fss)) := by
  refine ⟨altGaussian_poisson_and_pos, betaIntegral_pos_and_lower, ?_, ?_⟩
  · intro b s f t _hs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have href2 : bbRef i.1 * bbRef i.1 = 1 := by
      unfold bbRef; rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    unfold bbPhase
    calc s i * f ((i.1 : ℤ) - (t.1 : ℤ))
        = (bbRef i.1 * bbRef i.1) * s i * f ((i.1 : ℤ) - (t.1 : ℤ)) := by rw [href2, one_mul]
      _ = bbRef t.1 * s t * (bbRef i.1 * f ((i.1 : ℤ) - (t.1 : ℤ))) +
          bbRef i.1 * (bbRef i.1 * s i - bbRef t.1 * s t) * f ((i.1 : ℤ) - (t.1 : ℤ)) := by ring
  · intro γ β h ε₁ ε₂ η Fbb Fbs Fss W J Q _hγ _hβ _hh _h24 _hε1 _hε2 _hη hWcoeff hJcoeff hQcoeff
      hFbb hFbs hFss
    have hcW : 0 < γ / 6 - 2 / h - ε₁ - 2 * η := by linarith
    have hcJ : 0 < γ / 2 - ε₂ := by linarith
    have hcQ : 0 < β - 2 * η := by linarith
    have hsum_ge :
        (γ / 6 - 2 / h - ε₁ - 2 * η) * (W : ℝ) +
        (γ / 2 - ε₂) * (J : ℝ) +
        (β - 2 * η) * (Q : ℝ) ≤ Fbb + Fbs + Fss := by
      linarith
    have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    refine ⟨by nlinarith, ?_⟩
    intro hWQ
    have h1 : 1 ≤ W ∨ 1 ≤ Q := by omega
    rcases h1 with hW1 | hQ1
    · have hW1' : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      nlinarith
    · have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      nlinarith

/-! ### 5. Proportional-Thinning Smoothing and Asymptotic Regimes -/

private lemma nat_sub_one_le_choose_two' (k : ℕ) : k - 1 ≤ k * (k - 1) / 2 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have h : (k + 1) * 2 ≤ (k + 2) * (k + 1) := by nlinarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by simpa using h)

private lemma tendsto_satParamK_div_sqrt (ε δ : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    Filter.Tendsto
      (fun N : ℝ => (satParamK ε δ N : ℝ) / Real.sqrt (2 * N))
      Filter.atTop (nhds ((1 - 2 * ε) / Real.sqrt (1 + δ))) := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hs1δ_pos : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1δ_pos
  -- Bound (satParamK ε δ N : ℝ) between (1 - 2ε) M - 2 and (1 - 2ε) M for large N
  have hev_lo : ∀ᶠ N : ℝ in Filter.atTop,
      (1 - 2 * ε) / Real.sqrt (1 + δ) - 3 / Real.sqrt (2 * N) ≤
        (satParamK ε δ N : ℝ) / Real.sqrt (2 * N) := by
    filter_upwards [Filter.eventually_ge_atTop (100 * (1 + δ))] with N hN
    have hN_pos : 0 < N := by nlinarith
    have hs2N_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by linarith)
    set M := satParamM δ N
    have hsqrt_eq : Real.sqrt (2 * N / (1 + δ)) = Real.sqrt (2 * N) / Real.sqrt (1 + δ) :=
      Real.sqrt_div (by linarith) (1 + δ)
    have hM_def : M = Nat.floor (Real.sqrt (2 * N) / Real.sqrt (1 + δ)) := by
      dsimp only [M, satParamM]; rw [hsqrt_eq]
    have hM_ge : Real.sqrt (2 * N) / Real.sqrt (1 + δ) - 1 < (M : ℝ) := by
      rw [hM_def]
      linarith [Nat.lt_floor_add_one (Real.sqrt (2 * N) / Real.sqrt (1 + δ))]
    have hM_le : (M : ℝ) ≤ Real.sqrt (2 * N) / Real.sqrt (1 + δ) := by
      rw [hM_def]
      exact Nat.floor_le (by positivity)
    have hM_big : (10 : ℝ) ≤ (M : ℝ) := by
      have h1 : (14 : ℝ) ≤ Real.sqrt (2 * N / (1 + δ)) := by
        have hsq : (14 : ℝ) ^ 2 ≤ 2 * N / (1 + δ) := by
          rw [le_div_iff₀ h1δ_pos]; nlinarith
        exact Real.le_sqrt_of_sq_le hsq
      rw [hsqrt_eq] at h1
      linarith
    have hceil_lt : (Nat.ceil (ε * (M : ℝ)) : ℝ) < ε * (M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2ceil_le : 2 * Nat.ceil (ε * (M : ℝ)) ≤ M := by
      have : (2 * (Nat.ceil (ε * (M : ℝ)) : ℝ)) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hK_cast : (satParamK ε δ N : ℝ) = (M : ℝ) - 2 * (Nat.ceil (ε * (M : ℝ)) : ℝ) := by
      unfold satParamK
      rw [Nat.cast_sub h2ceil_le]; push_cast; rfl
    rw [hK_cast]
    have hK_ge : (1 - 2 * ε) * (Real.sqrt (2 * N) / Real.sqrt (1 + δ)) - 3 ≤
        (M : ℝ) - 2 * (Nat.ceil (ε * (M : ℝ)) : ℝ) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hK_ge (le_of_lt hs2N_pos)
    have hsimp : ((1 - 2 * ε) * (Real.sqrt (2 * N) / Real.sqrt (1 + δ)) - 3) / Real.sqrt (2 * N) =
        (1 - 2 * ε) / Real.sqrt (1 + δ) - 3 / Real.sqrt (2 * N) := by
      have hne1 : Real.sqrt (2 * N) ≠ 0 := ne_of_gt hs2N_pos
      have hne2 : Real.sqrt (1 + δ) ≠ 0 := ne_of_gt hs1δ_pos
      field_simp
    linarith
  have hev_hi : ∀ᶠ N : ℝ in Filter.atTop,
      (satParamK ε δ N : ℝ) / Real.sqrt (2 * N) ≤ (1 - 2 * ε) / Real.sqrt (1 + δ) := by
    filter_upwards [Filter.eventually_ge_atTop (100 * (1 + δ))] with N hN
    have hN_pos : 0 < N := by nlinarith
    have hs2N_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by linarith)
    set M := satParamM δ N
    have hsqrt_eq : Real.sqrt (2 * N / (1 + δ)) = Real.sqrt (2 * N) / Real.sqrt (1 + δ) :=
      Real.sqrt_div (by linarith) (1 + δ)
    have hM_def : M = Nat.floor (Real.sqrt (2 * N) / Real.sqrt (1 + δ)) := by
      dsimp only [M, satParamM]; rw [hsqrt_eq]
    have hM_le : (M : ℝ) ≤ Real.sqrt (2 * N) / Real.sqrt (1 + δ) := by
      rw [hM_def]
      exact Nat.floor_le (by positivity)
    have hceil_ge : ε * (M : ℝ) ≤ (Nat.ceil (ε * (M : ℝ)) : ℝ) := Nat.le_ceil _
    have hK_le : (satParamK ε δ N : ℝ) ≤ (1 - 2 * ε) * (Real.sqrt (2 * N) / Real.sqrt (1 + δ)) := by
      unfold satParamK
      by_cases hle : 2 * Nat.ceil (ε * (M : ℝ)) ≤ M
      · rw [Nat.cast_sub hle]; push_cast; nlinarith
      · have h0 : M - 2 * Nat.ceil (ε * (M : ℝ)) = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero]
        exact mul_nonneg (by linarith) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hK_le (le_of_lt hs2N_pos)
    have hsimp : ((1 - 2 * ε) * (Real.sqrt (2 * N) / Real.sqrt (1 + δ))) / Real.sqrt (2 * N) =
        (1 - 2 * ε) / Real.sqrt (1 + δ) := by
      have hne1 : Real.sqrt (2 * N) ≠ 0 := ne_of_gt hs2N_pos
      have hne2 : Real.sqrt (1 + δ) ≠ 0 := ne_of_gt hs1δ_pos
      field_simp
    linarith
  have hlow_lim : Filter.Tendsto
      (fun N : ℝ => (1 - 2 * ε) / Real.sqrt (1 + δ) - 3 / Real.sqrt (2 * N))
      Filter.atTop (nhds ((1 - 2 * ε) / Real.sqrt (1 + δ))) := by
    have h2N : Filter.Tendsto (fun N : ℝ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
    have hsq : Filter.Tendsto (fun N : ℝ => Real.sqrt (2 * N)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp h2N
    have hinv : Filter.Tendsto (fun N : ℝ => 3 / Real.sqrt (2 * N)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (3 : ℝ)
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hev_lo hev_hi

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
      (k : ℝ) ^ 2 / 4 - 1 / 4 ≤ θ * (1 - θ) * (k : ℝ) ^ 2) := by
  refine ⟨?_, ?_, tendsto_satParamK_div_sqrt, ?_⟩
  · intro mStar g θ τ pPlus pMinus _hg hθ0 hθ1 _hτ h2τ hp0 hp1 hm0 hm1
    dsimp only
    set t := min (pPlus / θ) (pMinus / (1 - θ))
    set q := 1 - t
    have h1θ : 0 < 1 - θ := by linarith
    have ht0 : 0 ≤ t := le_min (div_nonneg hp0 (le_of_lt hθ0)) (div_nonneg hm0 (le_of_lt h1θ))
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) ((div_le_one hθ0).mpr hp1)
    have hq0 : 0 ≤ q := by linarith
    have hident : q * (mStar + τ) - (q * (mStar - τ) + q * min θ (1 - θ) * g) =
        -q * (g * min θ (1 - θ) - 2 * τ) := by ring
    refine ⟨ht0, ht1, hq0, hident, ?_, ?_⟩
    · intro hqpos
      have hneg : -q * (g * min θ (1 - θ) - 2 * τ) < 0 := by nlinarith
      linarith
    · constructor
      · intro hq_zero
        have ht_eq1 : t = 1 := by linarith
        have hle1 : 1 ≤ pPlus / θ :=
          le_trans (le_of_eq ht_eq1.symm) (min_le_left (pPlus / θ) (pMinus / (1 - θ)))
        have hle2 : 1 ≤ pMinus / (1 - θ) :=
          le_trans (le_of_eq ht_eq1.symm) (min_le_right (pPlus / θ) (pMinus / (1 - θ)))
        have hp_ge : θ ≤ pPlus := (one_le_div hθ0).mp hle1
        have hm_ge : 1 - θ ≤ pMinus := (one_le_div h1θ).mp hle2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        dsimp only [q, t]
        rw [div_self (ne_of_gt hθ0), div_self (ne_of_gt h1θ), min_self, sub_self]
  · intro m n r Pmax hr _hP0 _hP1
    dsimp only
    set nEx : ℕ := ∑ i, (n i - 1)
    have hsum_le : (nEx : ℝ) ≤ ∑ i : Fin m, ((n i * (n i - 1) / 2 : ℕ) : ℝ) := by
      dsimp only [nEx]
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum (fun i _ => by exact_mod_cast nat_sub_one_le_choose_two' (n i))
    have hdiv_le : (nEx : ℝ) / (2 * r) ≤
        ∑ i : Fin m, ((n i * (n i - 1) / 2 : ℕ) : ℝ) / (2 * r) := by
      have h1 : (∑ i : Fin m, ((n i * (n i - 1) / 2 : ℕ) : ℝ) / (2 * r)) =
          (∑ i : Fin m, ((n i * (n i - 1) / 2 : ℕ) : ℝ)) / (2 * r) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [h1]
      exact div_le_div_of_nonneg_right hsum_le (by positivity)
    have heq : (1 / (2 * r) - Pmax) * (nEx : ℝ) - (m : ℝ) * Pmax =
        (nEx : ℝ) / (2 * r) - Pmax * ((m : ℝ) + (nEx : ℝ)) := by ring
    linarith
  · intro k θ hk habs
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsq : (θ - 1 / 2) ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by
      have hpos : 0 < 1 / (2 * (k : ℝ)) := by positivity
      have h1 : |θ - 1 / 2| ≤ |1 / (2 * (k : ℝ))| := by
        rwa [abs_of_pos hpos]
      exact sq_le_sq.mpr h1
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (k : ℝ))
    have hrhs : (1 / (2 * (k : ℝ))) ^ 2 * (k : ℝ) ^ 2 = 1 / 4 := by
      have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp
      ring
    have hident : θ * (1 - θ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 / 4 - (θ - 1 / 2) ^ 2 * (k : ℝ) ^ 2 := by
      ring
    linarith

end

end CoulombFluctuations.Proofs
