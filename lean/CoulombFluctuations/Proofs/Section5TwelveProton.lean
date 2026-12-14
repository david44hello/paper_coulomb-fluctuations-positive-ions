/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 5 Proofs: Explicit Twelve-Proton Positive-Ion Certificate and Duality

Proves `six_site_exact_weights_and_gap`, `twelve_proton_geometry_and_error_budget`,
`twelve_proton_sector_and_gap_certificate`, and `particle_vacancy_ten_proton_duality`
unconditionally in pure Mathlib.
-/

@[expose] public section

namespace CoulombFluctuations.Proofs

/-! ### Private Helpers for Priced Energy, Euclidean Triangle Inequality, and Six-Site Weights -/

private lemma pricedEnergy_eq_neg_half_cutWeight
    {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_diag : ∀ i, w i i = 0)
    (S : Finset (Fin m)) :
    pricedEnergy w (halfDegPrice w) S = -(cutWeight w S) / 2 := by
  dsimp only [pricedEnergy, halfDegPrice, cutWeight]
  have h2 :
      2 * (∑ i ∈ S, ∑ j ∈ S, if i.1 < j.1 then w i j else 0) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i j := by
    have hsplit :
        ∑ i ∈ S, ∑ j ∈ S, w i j =
          (∑ i ∈ S, ∑ j ∈ S, if i.1 < j.1 then w i j else 0) +
          (∑ i ∈ S, ∑ j ∈ S, if j.1 < i.1 then w i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hng : ¬ j.1 < i.1 := by omega
        simp [hlt, hng]
      · have hij : i = j := Fin.ext heq
        subst hij
        simp [hw_diag i]
      · have hnl : ¬ i.1 < j.1 := by omega
        simp [hnl, hgt]
    have hswap :
        ∑ i ∈ S, ∑ j ∈ S, (if j.1 < i.1 then w i j else 0) =
          ∑ i ∈ S, ∑ j ∈ S, (if i.1 < j.1 then w i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hw_sym j i]
    have herase :
        ∑ i ∈ S, ∑ j ∈ S, w i j = ∑ i ∈ S, ∑ j ∈ S.erase i, w i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase _ _ hi, hw_diag i, zero_add]
    linarith
  have hdeg :
      ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, w i j =
        (∑ i ∈ S, ∑ j ∈ S.erase i, w i j) + ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hunion : Finset.univ.erase i = S.erase i ∪ (Finset.univ \ S) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff, true_and]
      constructor
      · intro hji
        by_cases hjS : j ∈ S
        · exact Or.inl ⟨hji, hjS⟩
        · exact Or.inr hjS
      · rintro (⟨hji, _⟩ | hjS)
        · exact hji
        · intro h; subst h; exact hjS hi
    have hdisj : Disjoint (S.erase i) (Finset.univ \ S) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_erase.mp hj1).2
    rw [hunion, Finset.sum_union hdisj]
  have hsum_div :
      ∑ i ∈ S, (∑ j ∈ Finset.univ.erase i, w i j) / 2 =
        (∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, w i j) / 2 := by
    rw [Finset.sum_div]
  rw [hsum_div]
  linarith

private lemma cutWeight_compl
    {m : ℕ} (w : Fin m → Fin m → ℝ) (hw_sym : ∀ i j, w i j = w j i)
    (S : Finset (Fin m)) :
    cutWeight w (Finset.univ \ S) = cutWeight w S := by
  dsimp only [cutWeight]
  have hcc : Finset.univ \ (Finset.univ \ S) = S := by
    ext i; simp
  rw [hcc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hw_sym j i

private lemma sixDist_symm (i j : Fin 6) : sixDist i j = sixDist j i := by
  dsimp only [sixDist]
  congr 1; ring

private lemma sixWeight_symm (i j : Fin 6) : sixWeight i j = sixWeight j i := by
  dsimp only [sixWeight]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sixDist_symm]

private lemma sixWeight_diag (i : Fin 6) : sixWeight i i = 0 := by
  simp [sixWeight]

private lemma sixDist_val_01 : sixDist 0 1 = 7 / 5 := by
  dsimp only [sixDist, sixSite]
  have : (-(7 : ℝ) / 10 - 7 / 10) ^ 2 + (0 - 0) ^ 2 = (7 / 5) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_23 : sixDist 2 3 = 17 / 5 := by
  dsimp only [sixDist, sixSite]
  have : (-(17 : ℝ) / 10 - 17 / 10) ^ 2 + (0 - 0) ^ 2 = (17 / 5) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_45 : sixDist 4 5 = Real.sqrt 51 / 5 := by
  dsimp only [sixDist, sixSite]
  have : (0 - 0 : ℝ) ^ 2 + (-Real.sqrt 51 / 10 - Real.sqrt 51 / 10) ^ 2 =
      (Real.sqrt 51 / 5) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by positivity)]

private lemma sixDist_val_02 : sixDist 0 2 = 1 := by
  dsimp only [sixDist, sixSite]
  have : (-(7 : ℝ) / 10 - -(17 : ℝ) / 10) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_13 : sixDist 1 3 = 1 := by
  dsimp only [sixDist, sixSite]
  have : ((7 : ℝ) / 10 - 17 / 10) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_03 : sixDist 0 3 = 12 / 5 := by
  dsimp only [sixDist, sixSite]
  have : (-(7 : ℝ) / 10 - 17 / 10) ^ 2 + (0 - 0) ^ 2 = (12 / 5) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_12 : sixDist 1 2 = 12 / 5 := by
  dsimp only [sixDist, sixSite]
  have : ((7 : ℝ) / 10 - -(17 : ℝ) / 10) ^ 2 + (0 - 0) ^ 2 = (12 / 5) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_04 : sixDist 0 4 = 1 := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  have : (-(7 : ℝ) / 10 - 0) ^ 2 + (0 - -Real.sqrt 51 / 10) ^ 2 = 1 ^ 2 := by nlinarith [hsq]
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_05 : sixDist 0 5 = 1 := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  have : (-(7 : ℝ) / 10 - 0) ^ 2 + (0 - Real.sqrt 51 / 10) ^ 2 = 1 ^ 2 := by nlinarith [hsq]
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_14 : sixDist 1 4 = 1 := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  have : ((7 : ℝ) / 10 - 0) ^ 2 + (0 - -Real.sqrt 51 / 10) ^ 2 = 1 ^ 2 := by nlinarith [hsq]
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_15 : sixDist 1 5 = 1 := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  have : ((7 : ℝ) / 10 - 0) ^ 2 + (0 - Real.sqrt 51 / 10) ^ 2 = 1 ^ 2 := by nlinarith [hsq]
  rw [this, Real.sqrt_sq (by norm_num)]

private lemma sixDist_val_24 : sixDist 2 4 = Real.sqrt (17 / 5) := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  congr 1; nlinarith [hsq]

private lemma sixDist_val_25 : sixDist 2 5 = Real.sqrt (17 / 5) := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  congr 1; nlinarith [hsq]

private lemma sixDist_val_34 : sixDist 3 4 = Real.sqrt (17 / 5) := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  congr 1; nlinarith [hsq]

private lemma sixDist_val_35 : sixDist 3 5 = Real.sqrt (17 / 5) := by
  dsimp only [sixDist, sixSite]
  have hsq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  congr 1; nlinarith [hsq]

private lemma sixWeight_01 : sixWeight 0 1 = 5 / 7 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_01]; norm_num

private lemma sixWeight_23 : sixWeight 2 3 = 5 / 17 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_23]; norm_num

private lemma sixWeight_45 : sixWeight 4 5 = 5 / Real.sqrt 51 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_45]; field_simp

private lemma sixWeight_02 : sixWeight 0 2 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_02]; norm_num

private lemma sixWeight_13 : sixWeight 1 3 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_13]; norm_num

private lemma sixWeight_03 : sixWeight 0 3 = 5 / 12 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_03]; norm_num

private lemma sixWeight_12 : sixWeight 1 2 = 5 / 12 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_12]; norm_num

private lemma sixWeight_04 : sixWeight 0 4 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_04]; norm_num

private lemma sixWeight_05 : sixWeight 0 5 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_05]; norm_num

private lemma sixWeight_14 : sixWeight 1 4 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_14]; norm_num

private lemma sixWeight_15 : sixWeight 1 5 = 1 := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_15]; norm_num

private lemma inv_sqrt_17_5 : (Real.sqrt (17 / 5 : ℝ))⁻¹ = Real.sqrt (5 / 17) := by
  rw [← Real.sqrt_inv]; norm_num

private lemma sixWeight_24 : sixWeight 2 4 = Real.sqrt (5 / 17) := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_24, inv_sqrt_17_5]

private lemma sixWeight_25 : sixWeight 2 5 = Real.sqrt (5 / 17) := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_25, inv_sqrt_17_5]

private lemma sixWeight_34 : sixWeight 3 4 = Real.sqrt (5 / 17) := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_34, inv_sqrt_17_5]

private lemma sixWeight_35 : sixWeight 3 5 = Real.sqrt (5 / 17) := by
  rw [sixWeight, ite_eq_right (by decide), sixDist_val_35, inv_sqrt_17_5]

private lemma sixWeight_45_lt : sixWeight 4 5 < 7002 / 10000 := by
  rw [sixWeight_45, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (5 : ℝ) ^ 2 < (7002 / 10000 * Real.sqrt 51) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 51]

private lemma sixWeight_24_lt : sixWeight 2 4 < 5424 / 10000 := by
  rw [sixWeight_24]
  have h : (Real.sqrt (5 / 17)) ^ 2 < (5424 / 10000 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (5 / 17 : ℝ)]

private lemma sixWeight_nonneg (i j : Fin 6) : 0 ≤ sixWeight i j := by
  dsimp only [sixWeight]
  split_ifs
  · exact le_refl 0
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Express `cutWeight sixWeight S` explicitly in terms of the 15 unordered edge indicators. -/
private lemma six_cutWeight_explicit (S : Finset (Fin 6)) :
    let e (i j : Fin 6) : ℝ := if (i ∈ S) ≠ (j ∈ S) then sixWeight i j else 0
    cutWeight sixWeight S =
      e 0 1 + e 2 3 + e 4 5 +
      e 0 2 + e 0 3 + e 1 2 + e 1 3 +
      e 0 4 + e 0 5 + e 1 4 + e 1 5 +
      e 2 4 + e 2 5 + e 3 4 + e 3 5 := by
  dsimp only
  have hsum :
      cutWeight sixWeight S =
        ∑ i : Fin 6, ∑ j : Fin 6,
          if i.1 < j.1 ∧ ((i ∈ S) ≠ (j ∈ S)) then sixWeight i j else 0 := by
    dsimp only [cutWeight]
    have h1 :
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, sixWeight i j =
          ∑ i : Fin 6, ∑ j : Fin 6, if i ∈ S ∧ j ∉ S then sixWeight i j else 0 := by
      have houter :
          ∑ i : Fin 6, (∑ j : Fin 6, if i ∈ S ∧ j ∉ S then sixWeight i j else 0) =
            ∑ i : Fin 6, if i ∈ S then (∑ j : Fin 6, if j ∉ S then sixWeight i j else 0) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      rw [houter, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin 6 => i ∈ S) = S := by ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      have hf2 : Finset.univ.filter (fun j : Fin 6 => j ∉ S) = Finset.univ \ S := by ext j; simp
      rw [hf2]
    rw [h1]
    have hsplit :
        ∑ i : Fin 6, ∑ j : Fin 6, (if i ∈ S ∧ j ∉ S then sixWeight i j else 0) =
          (∑ i : Fin 6, ∑ j : Fin 6, if i.1 < j.1 ∧ i ∈ S ∧ j ∉ S then sixWeight i j else 0) +
          (∑ i : Fin 6, ∑ j : Fin 6, if j.1 < i.1 ∧ i ∈ S ∧ j ∉ S then sixWeight i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hng : ¬ j.1 < i.1 := by omega
        by_cases h : i ∈ S ∧ j ∉ S <;> simp [hlt, hng, h]
      · have hij : i = j := Fin.ext heq
        subst hij
        simp
      · have hnl : ¬ i.1 < j.1 := by omega
        by_cases h : i ∈ S ∧ j ∉ S <;> simp [hnl, hgt, h]
    have hswap :
        ∑ i : Fin 6, ∑ j : Fin 6, (if j.1 < i.1 ∧ i ∈ S ∧ j ∉ S then sixWeight i j else 0) =
          ∑ i : Fin 6, ∑ j : Fin 6, (if i.1 < j.1 ∧ j ∈ S ∧ i ∉ S then sixWeight i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sixWeight_symm j i]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i.1 < j.1
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hlt, hi, hj]
    · simp [hlt]
  rw [hsum]
  simp only [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  ring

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
    (∀ S : Finset (Fin 6), -(41 : ℝ) / 12 ≤ sixU S ∧ sixU S ≤ 0) := by
  have hdist_ge : ∀ i j : Fin 6, i ≠ j → 1 ≤ sixDist i j := by
    have hsq51 : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
    intro i j hij
    apply Real.le_sqrt_of_sq_le
    fin_cases i <;> fin_cases j <;> dsimp only [sixSite] at hij ⊢ <;>
      first | exact absurd rfl hij | nlinarith [hsq51]
  have hdeg_le : ∀ i : Fin 6, sixDeg i ≤ 5 := by
    intro i
    dsimp only [sixDeg]
    have hle1 : ∀ j ∈ Finset.univ.erase i, sixWeight i j ≤ 1 := by
      intro j hj
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [sixWeight, ite_eq_right hji]
      exact inv_le_one_of_one_le₀ (hdist_ge i j hji)
    calc ∑ j ∈ Finset.univ.erase i, sixWeight i j
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = ((Finset.univ.erase i).card : ℝ) := by simp
      _ = 5 := by simp
  have ha_lt : sixWeight 0 1 < 7143 / 10000 := by rw [sixWeight_01]; norm_num
  have hb_lt : sixWeight 2 3 < 2942 / 10000 := by rw [sixWeight_23]; norm_num
  have hcutA : cutWeight sixWeight sixSetA = 41 / 6 := by
    rw [six_cutWeight_explicit]
    have h0 : (0 : Fin 6) ∈ sixSetA := by decide
    have h1 : (1 : Fin 6) ∈ sixSetA := by decide
    have h2 : (2 : Fin 6) ∉ sixSetA := by decide
    have h3 : (3 : Fin 6) ∉ sixSetA := by decide
    have h4 : (4 : Fin 6) ∉ sixSetA := by decide
    have h5 : (5 : Fin 6) ∉ sixSetA := by decide
    simp only [h0, h1, h2, h3, h4, h5, ne_eq,
      sixWeight_02, sixWeight_03, sixWeight_12, sixWeight_13,
      sixWeight_04, sixWeight_05, sixWeight_14, sixWeight_15]
    norm_num
  have hUA : sixU sixSetA = -(41 : ℝ) / 12 := by
    dsimp only [sixU]
    rw [pricedEnergy_eq_neg_half_cutWeight sixWeight sixWeight_symm sixWeight_diag, hcutA]
    norm_num
  have hBC_compl : sixSetBC = Finset.univ \ sixSetA := by decide
  have hUBC : sixU sixSetBC = -(41 : ℝ) / 12 := by
    dsimp only [sixU]
    rw [pricedEnergy_eq_neg_half_cutWeight sixWeight sixWeight_symm sixWeight_diag,
      hBC_compl, cutWeight_compl sixWeight sixWeight_symm, hcutA]
    norm_num
  -- Strict cut gap for every S ∉ {sixSetA, sixSetBC}
  have hcut_lt : ∀ S : Finset (Fin 6), S ≠ sixSetA → S ≠ sixSetBC →
      cutWeight sixWeight S < 41 / 6 - 36 / 1000 := by
    -- Helper when 0 ∈ S
    have hwith0 : ∀ S : Finset (Fin 6), (0 : Fin 6) ∈ S → S ≠ sixSetA →
        cutWeight sixWeight S < 41 / 6 - 36 / 1000 := by
      intro S h0 hneA
      rw [six_cutWeight_explicit]
      dsimp only
      rw [sixWeight_01, sixWeight_23, sixWeight_02, sixWeight_03, sixWeight_12, sixWeight_13,
        sixWeight_04, sixWeight_05, sixWeight_14, sixWeight_15,
        sixWeight_24, sixWeight_25, sixWeight_34, sixWeight_35]
      have hc := sixWeight_45_lt
      have hw := sixWeight_24_lt
      have hc0 := sixWeight_nonneg 4 5
      have hw0 := sixWeight_nonneg 2 4
      rw [sixWeight_24] at hw hw0
      have hw' : Real.sqrt 5 / Real.sqrt 17 < 5424 / 10000 := by
        rwa [← Real.sqrt_div (by norm_num)]
      have hw0' : 0 ≤ Real.sqrt 5 / Real.sqrt 17 := by positivity
      by_cases h1 : (1 : Fin 6) ∈ S
      · -- Case 1: A = {0, 1} stays on the side of S
        by_cases h2 : (2 : Fin 6) ∈ S <;> by_cases h3 : (3 : Fin 6) ∈ S <;>
        by_cases h4 : (4 : Fin 6) ∈ S <;> by_cases h5 : (5 : Fin 6) ∈ S
        · simp [h0, h1, h2, h3, h4, h5]; norm_num
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · simp [h0, h1, h2, h3, h4, h5]; linarith
        · exfalso; apply hneA; ext k; fin_cases k <;> simp [sixSetA, h0, h1, h2, h3, h4, h5]
      · -- Case 2: A splits (0 ∈ S, 1 ∉ S)
        by_cases h2 : (2 : Fin 6) ∈ S <;> by_cases h3 : (3 : Fin 6) ∈ S <;>
        by_cases h4 : (4 : Fin 6) ∈ S <;> by_cases h5 : (5 : Fin 6) ∈ S <;>
        (simp [h0, h1, h2, h3, h4, h5]; linarith)
    intro S hneA hneBC
    by_cases h0 : (0 : Fin 6) ∈ S
    · exact hwith0 S h0 hneA
    · have h0c : (0 : Fin 6) ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
      have hneAc : Finset.univ \ S ≠ sixSetA := by
        intro h
        apply hneBC
        rw [hBC_compl, ← h]
        ext k; simp
      rw [← cutWeight_compl sixWeight sixWeight_symm S]
      exact hwith0 (Finset.univ \ S) h0c hneAc
  have hU_gap : ∀ S : Finset (Fin 6), S ≠ sixSetA → S ≠ sixSetBC →
      -(41 : ℝ) / 12 + 18 / 1000 < sixU S := by
    intro S hneA hneBC
    dsimp only [sixU]
    rw [pricedEnergy_eq_neg_half_cutWeight sixWeight sixWeight_symm sixWeight_diag]
    linarith [hcut_lt S hneA hneBC]
  have hU_range : ∀ S : Finset (Fin 6), -(41 : ℝ) / 12 ≤ sixU S ∧ sixU S ≤ 0 := by
    intro S
    refine ⟨?_, ?_⟩
    · by_cases hA : S = sixSetA
      · rw [hA, hUA]
      · by_cases hBC : S = sixSetBC
        · rw [hBC, hUBC]
        · linarith [hU_gap S hA hBC]
    · dsimp only [sixU]
      rw [pricedEnergy_eq_neg_half_cutWeight sixWeight sixWeight_symm sixWeight_diag]
      have hnn : 0 ≤ cutWeight sixWeight S :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sixWeight_nonneg i j
      linarith
  exact ⟨hdist_ge,
    ⟨sixWeight_01, sixWeight_23, sixWeight_45, sixWeight_02, sixWeight_03, sixWeight_04, sixWeight_24⟩,
    ⟨ha_lt, hb_lt, sixWeight_45_lt, sixWeight_24_lt⟩,
    hdeg_le, ⟨hUA, hUBC⟩, hU_gap, hU_range⟩

/-! ### Twelve-Proton Geometry and Error Budget -/

private lemma vecDist3_nonneg (u v : Fin 3 → ℝ) : 0 ≤ vecDist u v :=
  Real.sqrt_nonneg _

private lemma vecDist3_symm (u v : Fin 3 → ℝ) : vecDist u v = vecDist v u := by
  dsimp only [vecDist, vecDistSq]
  congr 1; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma vecDist3_triangle (u v w : Fin 3 → ℝ) :
    vecDist u w ≤ vecDist u v + vecDist v w := by
  dsimp only [vecDist, vecDistSq]
  have ha : 0 ≤ ∑ k : Fin 3, (u k - v k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ k : Fin 3, (v k - w k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs :
      (∑ k : Fin 3, (u k - v k) * (v k - w k)) ^ 2 ≤
        (∑ k : Fin 3, (u k - v k) ^ 2) * (∑ k : Fin 3, (v k - w k) ^ 2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg ((u 0 - v 0) * (v 1 - w 1) - (u 1 - v 1) * (v 0 - w 0)),
      sq_nonneg ((u 0 - v 0) * (v 2 - w 2) - (u 2 - v 2) * (v 0 - w 0)),
      sq_nonneg ((u 1 - v 1) * (v 2 - w 2) - (u 2 - v 2) * (v 1 - w 1))]
  have hdot :
      ∑ k : Fin 3, (u k - v k) * (v k - w k) ≤
        Real.sqrt (∑ k : Fin 3, (u k - v k) ^ 2) * Real.sqrt (∑ k : Fin 3, (v k - w k) ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq :
      ∑ k : Fin 3, (u k - w k) ^ 2 ≤
        (Real.sqrt (∑ k : Fin 3, (u k - v k) ^ 2) + Real.sqrt (∑ k : Fin 3, (v k - w k) ^ 2)) ^ 2 := by
    have hexp :
        ∑ k : Fin 3, (u k - w k) ^ 2 =
          (∑ k : Fin 3, (u k - v k) ^ 2) + (∑ k : Fin 3, (v k - w k) ^ 2) +
            2 * ∑ k : Fin 3, (u k - v k) * (v k - w k) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma vecDist3_sub_shift (a b c d : Fin 3 → ℝ) :
    vecDist (fun k => a k + b k) (fun k => c k + d k) ≤
      vecDist a c + vecDist b 0 + vecDist d 0 := by
  have h1 : vecDist (fun k => a k + b k) (fun k => c k + d k) ≤
      vecDist (fun k => a k + b k) a + vecDist a (fun k => c k + d k) :=
    vecDist3_triangle _ _ _
  have h2 : vecDist a (fun k => c k + d k) ≤
      vecDist a c + vecDist c (fun k => c k + d k) :=
    vecDist3_triangle _ _ _
  have hb : vecDist (fun k => a k + b k) a = vecDist b 0 := by
    dsimp only [vecDist, vecDistSq]; congr 1; refine Finset.sum_congr rfl fun k _ => by simp
  have hd : vecDist c (fun k => c k + d k) = vecDist d 0 := by
    dsimp only [vecDist, vecDistSq]; congr 1
    refine Finset.sum_congr rfl fun k _ => by simp
  linarith

private lemma vecDist3_abs_sub_le (a b c d : Fin 3 → ℝ) :
    |vecDist (fun k => a k + b k) (fun k => c k + d k) - vecDist a c| ≤
      vecDist b 0 + vecDist d 0 := by
  have hupper := vecDist3_sub_shift a b c d
  have hlower : vecDist a c ≤
      vecDist (fun k => a k + b k) (fun k => c k + d k) + vecDist b 0 + vecDist d 0 := by
    have h1 := vecDist3_sub_shift (fun k => a k + b k) (fun k => -b k)
      (fun k => c k + d k) (fun k => -d k)
    have ha : (fun k => a k + b k + -b k) = a := funext fun k => by ring
    have hc : (fun k => c k + d k + -d k) = c := funext fun k => by ring
    have hb : vecDist (fun k => -b k) 0 = vecDist b 0 := by
      dsimp only [vecDist, vecDistSq]; congr 1; refine Finset.sum_congr rfl fun k _ => by simp
    have hd : vecDist (fun k => -d k) 0 = vecDist d 0 := by
      dsimp only [vecDist, vecDistSq]; congr 1; refine Finset.sum_congr rfl fun k _ => by simp
    rw [ha, hc, hb, hd] at h1
    linarith
  rw [abs_le]; constructor <;> linarith

private lemma vecDist_sixSite3 (L : ℝ) (hL : 0 < L) (i j : Fin 6) :
    vecDist (fun k => L * sixSite3 i k) (fun k => L * sixSite3 j k) = L * sixDist i j := by
  dsimp only [vecDist, vecDistSq, sixDist]
  simp only [Fin.sum_univ_three, sixSite3]
  have h : (L * (sixSite i).1 - L * (sixSite j).1) ^ 2 +
      (L * (sixSite i).2 - L * (sixSite j).2) ^ 2 + (L * 0 - L * 0) ^ 2 =
      L ^ 2 * (((sixSite i).1 - (sixSite j).1) ^ 2 + ((sixSite i).2 - (sixSite j).2) ^ 2) := by
    ring
  rw [h, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (le_of_lt hL)]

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
      6 * (5 * (10 : ℝ) ^ (-5 : ℤ)) + 15 * (4 * (10 : ℝ) ^ (-6 : ℤ)) < (1 : ℝ) / 1000) := by
  dsimp only
  set T : ℝ := L ^ (2 / 3 : ℝ)
  set B0 : ℝ := 10 ^ 6
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hL_pos _
  have hL_13 : (10 ^ 20 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
    have hpow : ((10 ^ 20 : ℝ)) ^ (3 : ℝ) ≤ L := by
      have : ((10 ^ 20 : ℝ)) ^ (3 : ℝ) = (10 ^ 60 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith
    calc (10 ^ 20 : ℝ) = ((10 ^ 20 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hT_div_L_eq : T / L = (L ^ (1 / 3 : ℝ))⁻¹ := by
    dsimp only [T]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one L, ← Real.rpow_add hL_pos]
    norm_num
    rw [Real.rpow_neg (le_of_lt hL_pos)]
  have hL_div_T2_eq : L / T ^ 2 = (L ^ (1 / 3 : ℝ))⁻¹ := by
    dsimp only [T]
    have hT2 : (L ^ (2 / 3 : ℝ)) ^ 2 = L ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    rw [hT2, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hL_pos)]
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]
    norm_num
    rw [Real.rpow_neg (le_of_lt hL_pos)]
  have hratio : T / L ≤ (10 : ℝ) ^ (-20 : ℤ) := by
    rw [hT_div_L_eq, show ((10 : ℝ) ^ (-20 : ℤ)) = (10 ^ 20 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) hL_13
  have hratio2 : L / T ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) := by
    rw [hL_div_T2_eq, ← hT_div_L_eq]; exact hratio
  have hT_le : T ≤ (10 : ℝ) ^ (-20 : ℤ) * L := (div_le_iff₀ hL_pos).mp hratio
  have hL_big : (10 ^ 10 : ℝ) ≤ L := le_trans (by norm_num) hL
  have hT_ge : (10 ^ 10 : ℝ) ≤ T := by
    have h1 : (10 ^ 10 : ℝ) ≤ (10 ^ 20 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h2 : (10 ^ 20 : ℝ) ^ (2 : ℝ) ≤ (L ^ (1 / 3 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL_13 (by norm_num)
    have h3 : (L ^ (1 / 3 : ℝ)) ^ (2 : ℝ) = T := by
      dsimp only [T]; rw [← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    linarith
  clear hL hL_13
  -- Dimer separation bounds using 0 ≤ sixDeg i ≤ 5
  have hsix := six_site_exact_weights_and_gap
  have hdeg_nonneg : ∀ i : Fin 6, 0 ≤ sixDeg i := fun i =>
    Finset.sum_nonneg fun j _ => sixWeight_nonneg i j
  have hdeg_le5 : ∀ i : Fin 6, sixDeg i ≤ 5 := hsix.2.2.2.1
  have hR_bounds : ∀ i : Fin 6, L / B0 ≤ twelveDimerSep L i ∧ twelveDimerSep L i < 2 * L / B0 := by
    intro i
    have hdi0 := hdeg_nonneg i
    have hdi5 := hdeg_le5 i
    have hden_pos : 0 < B0 - 3 * sixDeg i / 2 := by dsimp only [B0]; linarith
    have hden_le : B0 - 3 * sixDeg i / 2 ≤ B0 := by linarith
    have hden_gt : B0 / 2 < B0 - 3 * sixDeg i / 2 := by dsimp only [B0]; linarith
    dsimp only [twelveDimerSep]
    constructor
    · exact div_le_div_of_nonneg_left (le_of_lt hL_pos) hden_pos hden_le
    · rw [div_lt_div_iff₀ hden_pos (by positivity : (0 : ℝ) < B0)]
      nlinarith
  -- Helper: norm of dimer offset `± (R_i / 2) e_3`
  have hoff_norm : ∀ (i : Fin 6) (s : ℝ), (s = 1 ∨ s = -1) →
      vecDist (fun k : Fin 3 => if k.1 = 2 then s * twelveDimerSep L i / 2 else 0) 0 =
        twelveDimerSep L i / 2 := by
    intro i s hs
    have hRi_pos : 0 < twelveDimerSep L i := lt_of_lt_of_le (by positivity) (hR_bounds i).1
    dsimp only [vecDist, vecDistSq]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.zero_apply, sub_zero]
    have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have : (0 : ℝ) ^ 2 + 0 ^ 2 + (s * twelveDimerSep L i / 2) ^ 2 =
        (twelveDimerSep L i / 2) ^ 2 := by
      calc (0 : ℝ) ^ 2 + 0 ^ 2 + (s * twelveDimerSep L i / 2) ^ 2
          = s ^ 2 * (twelveDimerSep L i / 2) ^ 2 := by ring
        _ = (twelveDimerSep L i / 2) ^ 2 := by rw [hsq, one_mul]
    norm_num at this ⊢
    rw [this, Real.sqrt_sq (by linarith)]
  -- Pairwise disjointness of the twelve 2T-balls
  have hdisj : ∀ (i j : Fin 6) (s₁ s₂ : ℝ) (η₁ η₂ : Fin 3 → ℝ),
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      (i ≠ j ∨ s₁ ≠ s₂) →
      4 * T < vecDist (twelveProtonPos L i s₁ η₁) (twelveProtonPos L j s₂ η₂) := by
    intro i j s₁ s₂ η₁ η₂ hs₁ hs₂ hη₁ hη₂ hne
    by_cases hij : i = j
    · subst hij
      have hss : s₁ ≠ s₂ := hne.resolve_left (fun h => h rfl)
      have hdiff_s : |s₁ - s₂| = 2 := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp at hss ⊢ <;> norm_num
      -- Base centers differ by R_i e_3
      let base1 : Fin 3 → ℝ := fun k => L * sixSite3 i k +
        (if k.1 = 2 then s₁ * twelveDimerSep L i / 2 else 0)
      let base2 : Fin 3 → ℝ := fun k => L * sixSite3 i k +
        (if k.1 = 2 then s₂ * twelveDimerSep L i / 2 else 0)
      have hbase_dist : vecDist base1 base2 = twelveDimerSep L i := by
        have hRi_pos : 0 < twelveDimerSep L i := lt_of_lt_of_le (by positivity) (hR_bounds i).1
        dsimp only [vecDist, vecDistSq, base1, base2]
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        have hsq : (s₁ - s₂) ^ 2 = 4 := by
          have := congrArg (fun z => z ^ 2) hdiff_s
          rw [sq_abs] at this; norm_num at this; exact this
        have : (L * sixSite3 i 0 + 0 - (L * sixSite3 i 0 + 0)) ^ 2 +
            (L * sixSite3 i 1 + 0 - (L * sixSite3 i 1 + 0)) ^ 2 +
            (L * sixSite3 i 2 + s₁ * twelveDimerSep L i / 2 -
              (L * sixSite3 i 2 + s₂ * twelveDimerSep L i / 2)) ^ 2 =
            twelveDimerSep L i ^ 2 := by
          have h1 : (s₁ * twelveDimerSep L i / 2 - s₂ * twelveDimerSep L i / 2) ^ 2 =
              ((s₁ - s₂) ^ 2 / 4) * twelveDimerSep L i ^ 2 := by ring
          have h2 : (L * sixSite3 i 0 + 0 - (L * sixSite3 i 0 + 0)) ^ 2 +
              (L * sixSite3 i 1 + 0 - (L * sixSite3 i 1 + 0)) ^ 2 +
              (L * sixSite3 i 2 + s₁ * twelveDimerSep L i / 2 -
                (L * sixSite3 i 2 + s₂ * twelveDimerSep L i / 2)) ^ 2 =
              (s₁ * twelveDimerSep L i / 2 - s₂ * twelveDimerSep L i / 2) ^ 2 := by ring
          rw [h2, h1, hsq]; ring
        norm_num at this ⊢
        rw [this, Real.sqrt_sq (le_of_lt hRi_pos)]
      have habs := vecDist3_abs_sub_le base1 η₁ base2 η₂
      have hpos1 : (fun k => base1 k + η₁ k) = twelveProtonPos L i s₁ η₁ := rfl
      have hpos2 : (fun k => base2 k + η₂ k) = twelveProtonPos L i s₂ η₂ := rfl
      rw [hpos1, hpos2, hbase_dist] at habs
      have hlow := (abs_le.mp habs).1
      have hRi_lo := (hR_bounds i).1
      have h10 : (10 : ℝ) ^ (-20 : ℤ) = 1 / 10 ^ 20 := by norm_num
      dsimp only [B0] at hRi_lo
      rw [h10] at hT_le
      linarith only [hlow, hRi_lo, hT_le, hη₁, hη₂, hL_big]
    · -- Distinct sites i ≠ j: distance ≥ L * sixDist i j - R_i/2 - R_j/2 - 2 > 4 T
      let off1 : Fin 3 → ℝ := fun k => (if k.1 = 2 then s₁ * twelveDimerSep L i / 2 else 0) + η₁ k
      let off2 : Fin 3 → ℝ := fun k => (if k.1 = 2 then s₂ * twelveDimerSep L j / 2 else 0) + η₂ k
      have hoff1 : vecDist off1 0 ≤ twelveDimerSep L i / 2 + 1 := by
        have h := vecDist3_sub_shift
          (fun k : Fin 3 => if k.1 = 2 then s₁ * twelveDimerSep L i / 2 else 0) η₁ 0 0
        have h0 : (fun k : Fin 3 => (0 : Fin 3 → ℝ) k + (0 : Fin 3 → ℝ) k) = 0 := funext fun _ => by simp
        rw [h0, hoff_norm i s₁ hs₁] at h
        have h00 : vecDist (0 : Fin 3 → ℝ) 0 = 0 := by simp [vecDist, vecDistSq]
        rw [h00] at h
        linarith
      have hoff2 : vecDist off2 0 ≤ twelveDimerSep L j / 2 + 1 := by
        have h := vecDist3_sub_shift
          (fun k : Fin 3 => if k.1 = 2 then s₂ * twelveDimerSep L j / 2 else 0) η₂ 0 0
        have h0 : (fun k : Fin 3 => (0 : Fin 3 → ℝ) k + (0 : Fin 3 → ℝ) k) = 0 := funext fun _ => by simp
        rw [h0, hoff_norm j s₂ hs₂] at h
        have h00 : vecDist (0 : Fin 3 → ℝ) 0 = 0 := by simp [vecDist, vecDistSq]
        rw [h00] at h
        linarith
      have habs := vecDist3_abs_sub_le (fun k => L * sixSite3 i k) off1
        (fun k => L * sixSite3 j k) off2
      have hpos1 : (fun k => L * sixSite3 i k + off1 k) = twelveProtonPos L i s₁ η₁ :=
        funext fun k => by dsimp only [off1, twelveProtonPos]; ring
      have hpos2 : (fun k => L * sixSite3 j k + off2 k) = twelveProtonPos L j s₂ η₂ :=
        funext fun k => by dsimp only [off2, twelveProtonPos]; ring
      rw [hpos1, hpos2, vecDist_sixSite3 L hL_pos i j] at habs
      have hlow := (abs_le.mp habs).1
      have hd1 : 1 ≤ sixDist i j := hsix.1 i j hij
      have hRi := (hR_bounds i).2
      have hRj := (hR_bounds j).2
      have h10 : (10 : ℝ) ^ (-20 : ℤ) = 1 / 10 ^ 20 := by norm_num
      dsimp only [B0] at hRi hRj
      rw [h10] at hT_le
      have hLd : L ≤ L * sixDist i j := le_mul_of_one_le_right (le_of_lt hL_pos) hd1
      linarith only [hlow, hLd, hoff1, hoff2, hRi, hRj, hT_le, hL_big]
  -- Partner proton reciprocal error
  have hpartner : ∀ (i : Fin 6) (s : ℝ) (η₁ η₂ y : Fin 3 → ℝ),
      (s = 1 ∨ s = -1) → vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      vecDist y (twelveProtonPos L i s η₁) ≤ 2 * T →
      |1 / vecDist y (twelveProtonPos L i (-s) η₂) - 1 / twelveDimerSep L i| ≤
        6 * (10 : ℝ) ^ (-8 : ℤ) / L := by
    intro i s η₁ η₂ y hs hη₁ hη₂ hy
    have hneg_s : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> [right; left] <;> norm_num
    have hdiff_s : |s - -s| = 2 := by rcases hs with rfl | rfl <;> norm_num
    let base1 : Fin 3 → ℝ := fun k => L * sixSite3 i k +
      (if k.1 = 2 then s * twelveDimerSep L i / 2 else 0)
    let base2 : Fin 3 → ℝ := fun k => L * sixSite3 i k +
      (if k.1 = 2 then (-s) * twelveDimerSep L i / 2 else 0)
    have hRi_pos : 0 < twelveDimerSep L i := lt_of_lt_of_le (by positivity) (hR_bounds i).1
    have hbase_dist : vecDist base1 base2 = twelveDimerSep L i := by
      dsimp only [vecDist, vecDistSq, base1, base2]
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have : (L * sixSite3 i 0 + 0 - (L * sixSite3 i 0 + 0)) ^ 2 +
          (L * sixSite3 i 1 + 0 - (L * sixSite3 i 1 + 0)) ^ 2 +
          (L * sixSite3 i 2 + s * twelveDimerSep L i / 2 -
            (L * sixSite3 i 2 + -s * twelveDimerSep L i / 2)) ^ 2 =
          twelveDimerSep L i ^ 2 := by
        have h1 : (s * twelveDimerSep L i / 2 - -s * twelveDimerSep L i / 2) ^ 2 =
            s ^ 2 * twelveDimerSep L i ^ 2 := by ring
        have h2 : (L * sixSite3 i 0 + 0 - (L * sixSite3 i 0 + 0)) ^ 2 +
            (L * sixSite3 i 1 + 0 - (L * sixSite3 i 1 + 0)) ^ 2 +
            (L * sixSite3 i 2 + s * twelveDimerSep L i / 2 -
              (L * sixSite3 i 2 + -s * twelveDimerSep L i / 2)) ^ 2 =
            (s * twelveDimerSep L i / 2 - -s * twelveDimerSep L i / 2) ^ 2 := by ring
        rw [h2, h1, hsq, one_mul]
      norm_num at this ⊢
      rw [this, Real.sqrt_sq (le_of_lt hRi_pos)]
    -- |vecDist y Y_{i,-s} - R_i| ≤ 2T + 2 ≤ 3T
    have hdist_diff : |vecDist y (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i| ≤ 3 * T := by
      have h1 : |vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i| ≤ 2 := by
        have habs := vecDist3_abs_sub_le base1 η₁ base2 η₂
        have hpos1 : (fun k => base1 k + η₁ k) = twelveProtonPos L i s η₁ := rfl
        have hpos2 : (fun k => base2 k + η₂ k) = twelveProtonPos L i (-s) η₂ := rfl
        rw [hpos1, hpos2, hbase_dist] at habs
        linarith only [habs, hη₁, hη₂]
      have htri1 := vecDist3_triangle y (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂)
      have htri2 := vecDist3_triangle (twelveProtonPos L i s η₁) y (twelveProtonPos L i (-s) η₂)
      rw [vecDist3_symm (twelveProtonPos L i s η₁) y] at htri2
      have h2 : |vecDist y (twelveProtonPos L i (-s) η₂) -
          vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂)| ≤ 2 * T := by
        rw [abs_le]; constructor <;> linarith only [htri1, htri2, hy]
      have h3 : |vecDist y (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i| ≤ 2 * T + 2 := by
        have := abs_add_le
          (vecDist y (twelveProtonPos L i (-s) η₂) -
            vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂))
          (vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i)
        have hsum :
            (vecDist y (twelveProtonPos L i (-s) η₂) -
              vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂)) +
            (vecDist (twelveProtonPos L i s η₁) (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i) =
            vecDist y (twelveProtonPos L i (-s) η₂) - twelveDimerSep L i := by ring
        rw [hsum] at this
        linarith only [this, h1, h2]
      linarith only [h3, hT_ge]
    set D : ℝ := vecDist y (twelveProtonPos L i (-s) η₂)
    set R : ℝ := twelveDimerSep L i
    have hR_lo : L / B0 ≤ R := (hR_bounds i).1
    have h10 : (10 : ℝ) ^ (-20 : ℤ) = 1 / 10 ^ 20 := by norm_num
    rw [h10] at hT_le
    have hR3T_pos : 0 < R - 3 * T := by
      dsimp only [B0] at hR_lo
      linarith only [hR_lo, hT_le, hL_big]
    have hD_lo : R - 3 * T ≤ D := by linarith only [(abs_le.mp hdist_diff).1]
    have hD_pos : 0 < D := lt_of_lt_of_le hR3T_pos hD_lo
    have hstep1 : |1 / D - 1 / R| ≤ 3 * T / (R * (R - 3 * T)) := by
      have hid : 1 / D - 1 / R = (R - D) / (D * R) := by field_simp [ne_of_gt hD_pos, ne_of_gt hRi_pos]
      rw [hid, abs_div, abs_of_pos (mul_pos hD_pos hRi_pos), abs_sub_comm]
      calc |D - R| / (D * R) ≤ (3 * T) / (D * R) :=
            div_le_div_of_nonneg_right hdist_diff (by positivity)
        _ ≤ (3 * T) / (R * (R - 3 * T)) := by
            refine div_le_div_of_nonneg_left (by positivity) (mul_pos hRi_pos hR3T_pos) ?_
            have := mul_le_mul_of_nonneg_left hD_lo (le_of_lt hRi_pos)
            linarith only [this]
    refine le_trans hstep1 ?_
    rw [div_le_div_iff₀ (mul_pos hRi_pos hR3T_pos) hL_pos]
    have h10_8 : (10 : ℝ) ^ (-8 : ℤ) = 1 / 10 ^ 8 := by norm_num
    rw [h10_8]
    have hR_lo' : L / 10 ^ 6 ≤ R := hR_lo
    have hR3T_lo : L / (2 * 10 ^ 6) ≤ R - 3 * T := by linarith only [hR_lo', hT_le, hL_big]
    have hprod : (L / 10 ^ 6) * (L / (2 * 10 ^ 6)) ≤ R * (R - 3 * T) :=
      mul_le_mul hR_lo' hR3T_lo (by positivity) (le_of_lt hRi_pos)
    have hL2 : 3 * T * L ≤ 6 * (1 / 10 ^ 8) * ((L / 10 ^ 6) * (L / (2 * 10 ^ 6))) := by
      have h1 : 3 * T * L ≤ 3 * (1 / 10 ^ 20 * L) * L := by
        have := mul_le_mul_of_nonneg_right hT_le (le_of_lt hL_pos)
        linarith only [this]
      have h2 : 3 * (1 / 10 ^ 20 * L) * L = (3 / 10 ^ 20) * L ^ 2 := by ring
      have h3 : 6 * (1 / 10 ^ 8) * ((L / 10 ^ 6) * (L / (2 * 10 ^ 6))) = (3 / 10 ^ 20) * L ^ 2 := by ring
      linarith only [h1, h2, h3]
    have hprod2 : 6 * (1 / 10 ^ 8) * ((L / 10 ^ 6) * (L / (2 * 10 ^ 6))) ≤
        6 * (1 / 10 ^ 8) * (R * (R - 3 * T)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    linarith only [hL2, hprod2]
  -- Remote separation error for i ≠ j
  have hremote : ∀ (i j : Fin 6) (s₁ s₂ : ℝ) (η₁ η₂ y₁ y₂ : Fin 3 → ℝ),
      i ≠ j → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      vecDist η₁ 0 ≤ 1 → vecDist η₂ 0 ≤ 1 →
      vecDist y₁ (twelveProtonPos L i s₁ η₁) ≤ 2 * T →
      vecDist y₂ (twelveProtonPos L j s₂ η₂) ≤ 2 * T →
      |1 / vecDist y₁ y₂ - sixWeight i j / L| < 4 * (10 : ℝ) ^ (-6 : ℤ) / L := by
    intro i j s₁ s₂ η₁ η₂ y₁ y₂ hij hs₁ hs₂ hη₁ hη₂ hy₁ hy₂
    have hdist_ge1 : 1 ≤ sixDist i j := hsix.1 i j hij
    have hsix_pos : 0 < sixDist i j := lt_of_lt_of_le zero_lt_one hdist_ge1
    have hw_eq : sixWeight i j / L = 1 / (L * sixDist i j) := by
      rw [sixWeight, ite_eq_right hij]; field_simp [ne_of_gt hL_pos, ne_of_gt hsix_pos]
    rw [hw_eq]
    -- Bound |vecDist y1 y2 - L * sixDist i j| < 3e-6 * L
    have hshift1 : vecDist y₁ (fun k => L * sixSite3 i k) < L / B0 + 2 * T + 1 := by
      have h1 := vecDist3_triangle y₁ (twelveProtonPos L i s₁ η₁) (fun k => L * sixSite3 i k)
      have h2 : vecDist (twelveProtonPos L i s₁ η₁) (fun k => L * sixSite3 i k) ≤
          twelveDimerSep L i / 2 + 1 := by
        let off1 : Fin 3 → ℝ := fun k => (if k.1 = 2 then s₁ * twelveDimerSep L i / 2 else 0) + η₁ k
        have heq : vecDist (twelveProtonPos L i s₁ η₁) (fun k => L * sixSite3 i k) = vecDist off1 0 := by
          dsimp only [vecDist, vecDistSq, twelveProtonPos, off1]
          congr 1; refine Finset.sum_congr rfl fun k _ => by simp; ring
        rw [heq]
        have h := vecDist3_sub_shift
          (fun k : Fin 3 => if k.1 = 2 then s₁ * twelveDimerSep L i / 2 else 0) η₁ 0 0
        have h0 : (fun k : Fin 3 => (0 : Fin 3 → ℝ) k + (0 : Fin 3 → ℝ) k) = 0 := funext fun _ => by simp
        have h00 : vecDist (0 : Fin 3 → ℝ) 0 = 0 := by simp [vecDist, vecDistSq]
        rw [h0, hoff_norm i s₁ hs₁, h00] at h
        linarith only [h, hη₁]
      linarith only [h1, h2, hy₁, (hR_bounds i).2]
    have hshift2 : vecDist y₂ (fun k => L * sixSite3 j k) < L / B0 + 2 * T + 1 := by
      have h1 := vecDist3_triangle y₂ (twelveProtonPos L j s₂ η₂) (fun k => L * sixSite3 j k)
      have h2 : vecDist (twelveProtonPos L j s₂ η₂) (fun k => L * sixSite3 j k) ≤
          twelveDimerSep L j / 2 + 1 := by
        let off2 : Fin 3 → ℝ := fun k => (if k.1 = 2 then s₂ * twelveDimerSep L j / 2 else 0) + η₂ k
        have heq : vecDist (twelveProtonPos L j s₂ η₂) (fun k => L * sixSite3 j k) = vecDist off2 0 := by
          dsimp only [vecDist, vecDistSq, twelveProtonPos, off2]
          congr 1; refine Finset.sum_congr rfl fun k _ => by simp; ring
        rw [heq]
        have h := vecDist3_sub_shift
          (fun k : Fin 3 => if k.1 = 2 then s₂ * twelveDimerSep L j / 2 else 0) η₂ 0 0
        have h0 : (fun k : Fin 3 => (0 : Fin 3 → ℝ) k + (0 : Fin 3 → ℝ) k) = 0 := funext fun _ => by simp
        have h00 : vecDist (0 : Fin 3 → ℝ) 0 = 0 := by simp [vecDist, vecDistSq]
        rw [h0, hoff_norm j s₂ hs₂, h00] at h
        linarith only [h, hη₂]
      linarith only [h1, h2, hy₂, (hR_bounds j).2]
    have hdiff_lt : |vecDist y₁ y₂ - L * sixDist i j| < 3 * (10 : ℝ) ^ (-6 : ℤ) * L := by
      have ht1 : vecDist y₁ y₂ ≤
          vecDist y₁ (fun k => L * sixSite3 i k) +
          vecDist (fun k => L * sixSite3 i k) (fun k => L * sixSite3 j k) +
          vecDist (fun k => L * sixSite3 j k) y₂ := by
        linarith [vecDist3_triangle y₁ (fun k => L * sixSite3 i k) y₂,
          vecDist3_triangle (fun k => L * sixSite3 i k) (fun k => L * sixSite3 j k) y₂]
      have ht2 : vecDist (fun k => L * sixSite3 i k) (fun k => L * sixSite3 j k) ≤
          vecDist (fun k => L * sixSite3 i k) y₁ + vecDist y₁ y₂ +
          vecDist y₂ (fun k => L * sixSite3 j k) := by
        linarith [vecDist3_triangle (fun k => L * sixSite3 i k) y₁ (fun k => L * sixSite3 j k),
          vecDist3_triangle y₁ y₂ (fun k => L * sixSite3 j k)]
      rw [vecDist_sixSite3 L hL_pos i j, vecDist3_symm (fun k => L * sixSite3 j k) y₂] at ht1
      rw [vecDist_sixSite3 L hL_pos i j, vecDist3_symm (fun k => L * sixSite3 i k) y₁] at ht2
      have h10 : (10 : ℝ) ^ (-20 : ℤ) = 1 / 10 ^ 20 := by norm_num
      have h10_6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 := by norm_num
      rw [h10] at hT_le
      rw [h10_6, abs_lt]
      dsimp only [B0] at hshift1 hshift2
      constructor <;> linarith only [ht1, ht2, hshift1, hshift2, hT_le, hL_big]
    set D : ℝ := vecDist y₁ y₂
    set D0 : ℝ := L * sixDist i j
    have hD0_ge : L ≤ D0 := le_mul_of_one_le_right (le_of_lt hL_pos) hdist_ge1
    have h10_6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 := by norm_num
    rw [h10_6] at hdiff_lt ⊢
    have hD_lo : (1 - 3 / 10 ^ 6) * D0 < D := by
      have h1 := (abs_lt.mp hdiff_lt).1
      linarith only [h1, hD0_ge]
    have hD_pos : 0 < D := by linarith only [hD_lo, hD0_ge, hL_pos]
    have hD0_pos : 0 < D0 := by linarith only [hD0_ge, hL_pos]
    have hid : 1 / D - 1 / D0 = (D0 - D) / (D * D0) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hD0_pos]
    rw [hid, abs_div, abs_of_pos (mul_pos hD_pos hD0_pos), abs_sub_comm]
    rw [div_lt_div_iff₀ (mul_pos hD_pos hD0_pos) hL_pos]
    have hprod : (1 - 3 / 10 ^ 6) * L ^ 2 < D * D0 := by
      have hsq_le : L ^ 2 ≤ D0 ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hD0_ge hD0_ge (le_of_lt hL_pos) (le_of_lt hD0_pos)
      calc (1 - 3 / 10 ^ 6) * L ^ 2 ≤ (1 - 3 / 10 ^ 6) * D0 ^ 2 := by linarith only [hsq_le]
        _ = ((1 - 3 / 10 ^ 6) * D0) * D0 := by ring
        _ < D * D0 := mul_lt_mul_of_pos_right hD_lo hD0_pos
    have hnum_lt : |D - D0| * L < (3 / 10 ^ 6) * L ^ 2 := by
      have := mul_lt_mul_of_pos_right hdiff_lt hL_pos
      linarith only [this]
    have hcoeff : (3 / 10 ^ 6) * L ^ 2 < (4 * (1 / 10 ^ 6)) * ((1 - 3 / 10 ^ 6) * L ^ 2) := by
      have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      have hc : (3 / 10 ^ 6 : ℝ) < (4 * (1 / 10 ^ 6)) * (1 - 3 / 10 ^ 6) := by norm_num
      have := mul_lt_mul_of_pos_right hc hL2_pos
      linarith only [this]
    have hprod2 : (4 * (1 / 10 ^ 6)) * ((1 - 3 / 10 ^ 6) * L ^ 2) <
        (4 * (1 / 10 ^ 6)) * (D * D0) :=
      mul_lt_mul_of_pos_left hprod (by norm_num)
    linarith only [hnum_lt, hcoeff, hprod2]
  -- Localization constant, hydrogen tail, and good-sector budget
  have hpi : Real.pi ^ 2 / 8 < 2 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    have h0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hexp : 13 * Real.exp (-4) < 1 / 2 := by
    have he1 : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (8 / 3 : ℝ) ^ 4 < Real.exp 4 := by
      have h : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 4 := Real.exp_pos 4
    have hinv : (Real.exp 4)⁻¹ < (26 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith [he4])
    linarith
  have hbud : 6 * (5 * (10 : ℝ) ^ (-5 : ℤ)) + 15 * (4 * (10 : ℝ) ^ (-6 : ℤ)) < (1 : ℝ) / 1000 := by
    norm_num
  exact ⟨⟨hratio, hratio2⟩, hR_bounds, hdisj, hpartner, hremote, ⟨hpi, hexp, hbud⟩⟩

/-! ### Twelve-Proton Sector and Gap Certificate -/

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
    (∀ n : ℕ, 1 ≤ n → n ≤ 6 → E n < E (n - 1)) := by
  dsimp only
  set eL : ℝ := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
  set μStar : ℝ := (E 4 - E 2) / 2
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsix := six_site_exact_weights_and_gap
  have hUA : sixU sixSetA = -(41 : ℝ) / 12 := hsix.2.2.2.2.1.1
  have hUBC : sixU sixSetBC = -(41 : ℝ) / 12 := hsix.2.2.2.2.1.2
  have hU_gap := hsix.2.2.2.2.2.1
  have hU_range := hsix.2.2.2.2.2.2
  have hcardA : sixSetA.card = 2 := by decide
  have hcardBC : sixSetBC.card = 4 := by decide
  -- Sharp bounds on E 2 and E 4
  have hE2_up : E 2 ≤ 2 * eL + (-(41 : ℝ) / 12 + 1 / 1000) / L := by
    simpa [hUA] using hGoodUpper 2 (by omega) sixSetA hcardA
  have hE4_up : E 4 ≤ 4 * eL + (-(41 : ℝ) / 12 + 1 / 1000) / L := by
    simpa [hUBC] using hGoodUpper 4 (by omega) sixSetBC hcardBC
  have hE2_lo : 2 * eL + (-(41 : ℝ) / 12 - 1 / 1000) / L ≤ E 2 := by
    obtain ⟨S, _, hS⟩ := hGoodLower 2 (by omega)
    have hge := (hU_range S).1
    have : (-(41 : ℝ) / 12 - 1 / 1000) / L ≤ (sixU S - 1 / 1000) / L :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    linarith
  have hE4_lo : 4 * eL + (-(41 : ℝ) / 12 - 1 / 1000) / L ≤ E 4 := by
    obtain ⟨S, _, hS⟩ := hGoodLower 4 (by omega)
    have hge := (hU_range S).1
    have : (-(41 : ℝ) / 12 - 1 / 1000) / L ≤ (sixU S - 1 / 1000) / L :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    linarith
  -- Strict lower bound on E n for 0 ≤ n ≤ 6, n ∉ {2, 4}
  have hE_other_lo : ∀ (n : ℕ), n ≤ 6 → n ≠ 2 → n ≠ 4 →
      (n : ℝ) * eL + (-(41 : ℝ) / 12 + 18 / 1000 - 1 / 1000) / L < E n := by
    intro n hn hn2 hn4
    obtain ⟨S, hScard, hS⟩ := hGoodLower n hn
    have hneA : S ≠ sixSetA := fun h => hn2 (by rw [← hScard, h, hcardA])
    have hneBC : S ≠ sixSetBC := fun h => hn4 (by rw [← hScard, h, hcardBC])
    have hgt := hU_gap S hneA hneBC
    have hdiv : (-(41 : ℝ) / 12 + 18 / 1000 - 1 / 1000) / L < (sixU S - 1 / 1000) / L :=
      div_lt_div_of_pos_right (by linarith) hL_pos
    linarith
  -- 1. Gap at n = 3
  have hgap3 : E 3 - (E 2 + E 4) / 2 > 16 / (1000 * L) := by
    have h3 := hE_other_lo 3 (by omega) (by omega) (by omega)
    have h16 : 16 / (1000 * L) = (16 / 1000 : ℝ) / L := by ring
    have hnorm : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hnorm] at h3
    rw [h16]
    have hsum : (-(41 : ℝ) / 12 + 18 / 1000 - 1 / 1000) / L -
        (-(41 : ℝ) / 12 + 1 / 1000) / L = (16 / 1000 : ℝ) / L := by ring
    linarith
  -- 2. Tying slope bound |μStar - eL| ≤ 1 / (1000 * L)
  have hμ_bound : |μStar - eL| ≤ 1 / (1000 * L) := by
    rw [abs_le]
    have hdiv : 1 / (1000 * L) = (1 / 1000 : ℝ) / L := by ring
    rw [hdiv]
    dsimp only [μStar]
    have hhi : (E 4 - E 2) / 2 - eL ≤ (1 / 1000 : ℝ) / L := by
      have : (-(41 : ℝ) / 12 + 1 / 1000) / L - (-(41 : ℝ) / 12 - 1 / 1000) / L =
          2 * ((1 / 1000 : ℝ) / L) := by ring
      linarith
    have hlo : -((1 / 1000 : ℝ) / L) ≤ (E 4 - E 2) / 2 - eL := by
      have : (-(41 : ℝ) / 12 - 1 / 1000) / L - (-(41 : ℝ) / 12 + 1 / 1000) / L =
          -(2 * ((1 / 1000 : ℝ) / L)) := by ring
      linarith
    exact ⟨hlo, hhi⟩
  -- 3. Exact tie at n = 2 and n = 4
  have htie : E 2 - μStar * 2 = E 4 - μStar * 4 := by
    dsimp only [μStar]; ring
  -- 4. Strict minimality over all n ≠ 2, 4
  have hmin : ∀ n : ℕ, n ≠ 2 → n ≠ 4 → E 2 - μStar * 2 < E n - μStar * (n : ℝ) := by
    intro n hn2 hn4
    have hμ_1 : |μStar - eL| ≤ 1 / L := by
      refine le_trans hμ_bound ?_
      rw [div_le_div_iff₀ (by positivity) hL_pos]; linarith
    have hμ_lo := (abs_le.mp hμ_bound).1
    have hμ_hi := (abs_le.mp hμ_bound).2
    have htie_up : E 2 - μStar * 2 ≤ (-(41 : ℝ) / 12 + 3 / 1000) / L := by
      have h1 : E 2 - μStar * 2 = (E 2 - 2 * eL) - 2 * (μStar - eL) := by ring
      rw [h1]
      have hdiv : 2 * (1 / (1000 * L)) = (2 / 1000 : ℝ) / L := by ring
      have hsum : (-(41 : ℝ) / 12 + 1 / 1000) / L + (2 / 1000 : ℝ) / L =
          (-(41 : ℝ) / 12 + 3 / 1000) / L := by ring
      linarith
    by_cases hn6 : n ≤ 6
    · have hEn := hE_other_lo n hn6 hn2 hn4
      have hshift : |((n : ℝ) - 2) * (μStar - eL)| ≤ (4 / 1000 : ℝ) / L := by
        rw [abs_mul]
        have hn_dist : |(n : ℝ) - 2| ≤ 4 := by
          have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rw [abs_le]; constructor <;> linarith
        calc |(n : ℝ) - 2| * |μStar - eL| ≤ 4 * (1 / (1000 * L)) :=
              mul_le_mul hn_dist hμ_bound (abs_nonneg _) (by norm_num)
          _ = (4 / 1000 : ℝ) / L := by ring
      have hshift_hi := (abs_le.mp hshift).2
      have hdecomp : (E n - μStar * (n : ℝ)) - (E 2 - μStar * 2) =
          (E n - (n : ℝ) * eL) - (E 2 - 2 * eL) - ((n : ℝ) - 2) * (μStar - eL) := by ring
      have hnum : (-(41 : ℝ) / 12 + 18 / 1000 - 1 / 1000) / L -
          (-(41 : ℝ) / 12 + 1 / 1000) / L - (4 / 1000 : ℝ) / L =
          (12 / 1000 : ℝ) / L := by ring
      have hpos : (0 : ℝ) < (12 / 1000 : ℝ) / L := by positivity
      linarith
    · have hn_gt : 6 < n := by omega
      have hbad := hBad μStar hμ_1 n hn_gt
      have h100 : (100 : ℝ) < -24 + min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4) := by
        have hmin_gt : (124 : ℝ) < min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4) :=
          lt_min (by linarith) (by norm_num)
        linarith
      have h100L : (100 : ℝ) / L < (-24 + min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4)) / L :=
        div_lt_div_of_pos_right h100 hL_pos
      have htie_lt : (-(41 : ℝ) / 12 + 3 / 1000) / L < 100 / L :=
        div_lt_div_of_pos_right (by norm_num) hL_pos
      linarith
  -- 5. Strictly decreasing energies E(n) < E(n - 1) for 1 ≤ n ≤ 6
  have hdec : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → E n < E (n - 1) := by
    intro n hn1 hn6
    obtain ⟨S1, _, hS1⟩ := hGoodLower (n - 1) (by omega)
    -- There exists a subset S2 of size n (since n ≤ 6)
    have hex : ∃ S2 : Finset (Fin 6), S2.card = n := by
      obtain ⟨S2, _, hS2⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 6))) (n := n) (by simpa using hn6)
      exact ⟨S2, hS2⟩
    obtain ⟨S2, hS2card⟩ := hex
    have hS2 := hGoodUpper n hn6 S2 hS2card
    have hU2_le : sixU S2 ≤ 0 := (hU_range S2).2
    have hU1_ge : -(41 : ℝ) / 12 ≤ sixU S1 := (hU_range S1).1
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast] at hS1
    have hdiv1 : (-(41 : ℝ) / 12 - 1 / 1000) / L ≤ (sixU S1 - 1 / 1000) / L :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    have hdiv2 : (sixU S2 + 1 / 1000) / L ≤ (1 / 1000 : ℝ) / L :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    have hdiff : E n - E (n - 1) ≤ eL + (41 / 12 + 2 / 1000) / L := by
      have hsum : (1 / 1000 : ℝ) / L - (-(41 : ℝ) / 12 - 1 / 1000) / L =
          (41 / 12 + 2 / 1000) / L := by ring
      linarith
    have hneg : eL + (41 / 12 + 2 / 1000) / L < 0 := by
      dsimp only [eL]
      have hsmall : (41 / 12 + 2 / 1000 : ℝ) / L < 1 / 2 := by
        rw [div_lt_iff₀ hL_pos]; linarith
      have hB : 0 < (10 ^ 6 : ℝ) / L := by positivity
      linarith
    linarith
  exact ⟨hgap3, hμ_bound, htie, hmin, hdec⟩

/-! ### Particle-Vacancy Duality -/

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
      ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * (1 - n i) * (1 - n j) else 0 := by
  dsimp only
  set n : Fin m → ℝ := fun i => if i ∈ S then 1 else 0
  set D : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, w i j
  refine ⟨fun i j => by ring, ?_⟩
  have hdeg_sum :
      ∑ i : Fin m, D i * n i =
        ∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * (n i + n j) else 0 := by
    have h1 :
        ∑ i : Fin m, D i * n i = ∑ i : Fin m, ∑ j : Fin m, w i j * n i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [D]
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw_diag i, zero_mul, zero_add]
    rw [h1]
    have hsplit :
        ∑ i : Fin m, ∑ j : Fin m, w i j * n i =
          (∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then w i j * n i else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if j.1 < i.1 then w i j * n i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hng : ¬ j.1 < i.1 := by omega
        simp [hlt, hng]
      · have hij : i = j := Fin.ext heq; subst hij; simp [hw_diag i]
      · have hnl : ¬ i.1 < j.1 := by omega
        simp [hnl, hgt]
    have hswap :
        ∑ i : Fin m, ∑ j : Fin m, (if j.1 < i.1 then w i j * n i else 0) =
          ∑ i : Fin m, ∑ j : Fin m, (if i.1 < j.1 then w i j * n j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hw_sym j i]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i.1 < j.1
    · simp only [hlt, ↓reduceIte]; ring
    · simp [hlt]
  rw [hdeg_sum]
  dsimp only [totalPairWeight]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.1 < j.1
  · simp only [hlt, ↓reduceIte]; ring
  · simp [hlt]

end CoulombFluctuations.Proofs
