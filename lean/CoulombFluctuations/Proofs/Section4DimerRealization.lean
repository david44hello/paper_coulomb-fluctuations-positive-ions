/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Programmable Proton-Dimer Realization and Quantitative Coordinate Scaling

Pure Mathlib proofs of the dimer Taylor expansion, remote dipole cancellation,
extra-occupation exclusion, macro-jump chord/binding criterion, and quantitative
integer-coordinate scaling bounds.
-/

@[expose] public section

namespace CoulombFluctuations.Proofs

noncomputable section

private lemma vecDistSq_zero_eq_dot (u : Fin 3 → ℝ) :
    vecDistSq u 0 = vecDot u u := by
  simp only [vecDistSq, vecDot, Pi.zero_apply, sub_zero, sq]

private lemma vecDot_sq_le_mul (z v : Fin 3 → ℝ) :
    (vecDot z v) ^ 2 ≤ vecDot z z * vecDot v v := by
  simp only [vecDot, Fin.sum_univ_three]
  nlinarith [sq_nonneg (z 0 * v 1 - z 1 * v 0),
    sq_nonneg (z 0 * v 2 - z 2 * v 0),
    sq_nonneg (z 1 * v 2 - z 2 * v 1)]

private lemma vecDistSq_sub_zero (z v : Fin 3 → ℝ) :
    vecDistSq (fun k => z k - v k) 0 = vecDot z z - 2 * vecDot z v + vecDot v v := by
  simp only [vecDistSq, vecDot, Pi.zero_apply, sub_zero, Fin.sum_univ_three]
  ring

private lemma vecDistSq_add_zero (z v : Fin 3 → ℝ) :
    vecDistSq (fun k => z k + v k) 0 = vecDot z z + 2 * vecDot z v + vecDot v v := by
  simp only [vecDistSq, vecDot, Pi.zero_apply, sub_zero, Fin.sum_univ_three]
  ring

private lemma remote_dipole_cancellation (z v : Fin 3 → ℝ)
    (hz : 0 < vecDist z 0) (hv : vecDist v 0 ≤ vecDist z 0 / 2) :
    |1 / vecDist (fun k => z k - v k) 0 +
     1 / vecDist (fun k => z k + v k) 0 -
     2 / vecDist z 0| ≤
      16 * vecDist v 0 ^ 2 / vecDist z 0 ^ 3 := by
  set r : ℝ := vecDist z 0
  set ρ : ℝ := vecDist v 0
  set u : ℝ := ρ / r
  set c : ℝ := vecDot z v / r ^ 2
  set a : ℝ := vecDist (fun k => z k - v k) 0 / r
  set b : ℝ := vecDist (fun k => z k + v k) 0 / r
  have hr_pos : 0 < r := hz
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hu_nn : 0 ≤ u := div_nonneg hρ_nn (le_of_lt hr_pos)
  have hu_le : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hr_pos]
    linarith
  have hzz_nn : 0 ≤ vecDot z z := by
    rw [← vecDistSq_zero_eq_dot]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hvv_nn : 0 ≤ vecDot v v := by
    rw [← vecDistSq_zero_eq_dot]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hr_sq : r ^ 2 = vecDot z z := by
    simpa only [r, vecDist, vecDistSq_zero_eq_dot] using Real.sq_sqrt hzz_nn
  have hρ_sq : ρ ^ 2 = vecDot v v := by
    simpa only [ρ, vecDist, vecDistSq_zero_eq_dot] using Real.sq_sqrt hvv_nn
  have hc_sq : c ^ 2 ≤ u ^ 2 := by
    have hcs := vecDot_sq_le_mul z v
    have hcs' : (vecDot z v) ^ 2 ≤ r ^ 2 * ρ ^ 2 := by
      rwa [hr_sq, hρ_sq]
    have hr4 : 0 < r ^ 4 := by positivity
    have h1 : (vecDot z v / r ^ 2) ^ 2 = (vecDot z v) ^ 2 / r ^ 4 := by ring
    have h2 : (ρ / r) ^ 2 = (r ^ 2 * ρ ^ 2) / r ^ 4 := by field_simp
    rw [show c ^ 2 = (vecDot z v / r ^ 2) ^ 2 from rfl, h1,
      show u ^ 2 = (ρ / r) ^ 2 from rfl, h2]
    exact div_le_div_of_nonneg_right hcs' (le_of_lt hr4)
  have habs_c : |c| ≤ u := by
    have h1 : |c| ^ 2 ≤ u ^ 2 := by simpa [sq_abs] using hc_sq
    nlinarith [abs_nonneg c]
  have hc_lo : -u ≤ c := (abs_le.mp habs_c).1
  have hc_hi : c ≤ u := (abs_le.mp habs_c).2
  have ha_nn : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hr_pos)
  have hb_nn : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hr_pos)
  have ha_sq : a ^ 2 = 1 - 2 * c + u ^ 2 := by
    have hsub_nn : 0 ≤ vecDistSq (fun k => z k - v k) 0 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hsq : vecDist (fun k => z k - v k) 0 ^ 2 = vecDot z z - 2 * vecDot z v + vecDot v v := by
      rw [vecDist, Real.sq_sqrt hsub_nn, vecDistSq_sub_zero]
    have h1 : a ^ 2 = vecDist (fun k => z k - v k) 0 ^ 2 / r ^ 2 := by ring
    rw [h1, hsq, ← hr_sq, ← hρ_sq]
    have hdot : vecDot z v = c * r ^ 2 := by
      dsimp only [c]; field_simp
    have hrho : ρ = u * r := by
      dsimp only [u]; field_simp
    rw [hdot, hrho]
    field_simp
  have hb_sq : b ^ 2 = 1 + 2 * c + u ^ 2 := by
    have hadd_nn : 0 ≤ vecDistSq (fun k => z k + v k) 0 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hsq : vecDist (fun k => z k + v k) 0 ^ 2 = vecDot z z + 2 * vecDot z v + vecDot v v := by
      rw [vecDist, Real.sq_sqrt hadd_nn, vecDistSq_add_zero]
    have h1 : b ^ 2 = vecDist (fun k => z k + v k) 0 ^ 2 / r ^ 2 := by ring
    rw [h1, hsq, ← hr_sq, ← hρ_sq]
    have hdot : vecDot z v = c * r ^ 2 := by
      dsimp only [c]; field_simp
    have hrho : ρ = u * r := by
      dsimp only [u]; field_simp
    rw [hdot, hrho]
    field_simp
  have ha_ge : 1 / 2 ≤ a := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith only [ha_sq, hc_hi, hu_le, hu_nn]
    nlinarith only [hsq, ha_nn]
  have hb_ge : 1 / 2 ≤ b := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith only [hb_sq, hc_lo, hu_le, hu_nn]
    nlinarith only [hsq, hb_nn]
  have ha_le : a ≤ 3 / 2 := by
    have hsq : a ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [ha_sq, hc_lo, hu_le, hu_nn]
    nlinarith only [hsq, ha_nn]
  have hb_le : b ≤ 3 / 2 := by
    have hsq : b ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [hb_sq, hc_hi, hu_le, hu_nn]
    nlinarith only [hsq, hb_nn]
  have hab_ge_u : 1 - u ^ 2 ≤ a * b := by
    have hprod : (a * b) ^ 2 = (1 + u ^ 2) ^ 2 - 4 * c ^ 2 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = (1 - 2 * c + u ^ 2) * (1 + 2 * c + u ^ 2) := by rw [ha_sq, hb_sq]
        _ = (1 + u ^ 2) ^ 2 - 4 * c ^ 2 := by ring
    have hsq : (1 - u ^ 2) ^ 2 ≤ (a * b) ^ 2 := by nlinarith only [hprod, hc_sq]
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu_le, hu_nn]
    have hab_nn : 0 ≤ a * b := mul_nonneg ha_nn hb_nn
    nlinarith only [hsq, h1u, hab_nn]
  have hab_ge : 3 / 4 ≤ a * b := by nlinarith only [hab_ge_u, hu_le, hu_nn]
  have hapb_ge : 2 ≤ a + b := by
    have h1 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    have hsq : (2 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [h1, ha_sq, hb_sq, hab_ge_u]
    nlinarith only [hsq, ha_nn, hb_nn]
  have hdenom_ge : 45 / 16 ≤ a * (1 + a) * (b * (1 + b)) := by
    have h1 : a * (1 + a) * (b * (1 + b)) = (a * b) * (1 + (a + b) + a * b) := by ring
    nlinarith only [h1, hab_ge, hapb_ge]
  have hdenom_pos : 0 < a * (1 + a) * (b * (1 + b)) := by linarith
  have hapb_pos : 0 < a + b := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1a_pos : 0 < 1 + a := by linarith
  have h1b_pos : 0 < 1 + b := by linarith
  have hident : 1 / a + 1 / b - 2 =
      8 * c ^ 2 * (1 + a + b) / ((a + b) * (a * (1 + a) * (b * (1 + b)))) -
      u ^ 2 * (a * (1 + a) + b * (1 + b)) / (a * (1 + a) * (b * (1 + b))) := by
    have hnum_a : 1 - a ^ 2 = 2 * c - u ^ 2 := by linarith
    have hnum_b : 1 - b ^ 2 = -2 * c - u ^ 2 := by linarith
    have hba : b ^ 2 - a ^ 2 = 4 * c := by linarith
    have hstep1 : 1 / a - 1 = (2 * c - u ^ 2) / (a * (1 + a)) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have h1a_ne : 1 + a ≠ 0 := ne_of_gt h1a_pos
      field_simp
      linarith
    have hstep2 : 1 / b - 1 = (-2 * c - u ^ 2) / (b * (1 + b)) := by
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have h1b_ne : 1 + b ≠ 0 := ne_of_gt h1b_pos
      field_simp
      linarith
    have hdiff : b * (1 + b) - a * (1 + a) = 4 * c * (1 + a + b) / (a + b) := by
      have hapb_ne : a + b ≠ 0 := ne_of_gt hapb_pos
      field_simp
      nlinarith
    calc 1 / a + 1 / b - 2 = (1 / a - 1) + (1 / b - 1) := by ring
      _ = (2 * c - u ^ 2) / (a * (1 + a)) + (-2 * c - u ^ 2) / (b * (1 + b)) := by
          rw [hstep1, hstep2]
      _ = (2 * c * (b * (1 + b) - a * (1 + a)) -
            u ^ 2 * (a * (1 + a) + b * (1 + b))) / (a * (1 + a) * (b * (1 + b))) := by
          have h1 : a * (1 + a) ≠ 0 := ne_of_gt (mul_pos ha_pos h1a_pos)
          have h2 : b * (1 + b) ≠ 0 := ne_of_gt (mul_pos hb_pos h1b_pos)
          field_simp
          ring
      _ = 2 * c * (4 * c * (1 + a + b) / (a + b)) / (a * (1 + a) * (b * (1 + b))) -
            u ^ 2 * (a * (1 + a) + b * (1 + b)) / (a * (1 + a) * (b * (1 + b))) := by
          rw [hdiff, sub_div]
      _ = 8 * c ^ 2 * (1 + a + b) / ((a + b) * (a * (1 + a) * (b * (1 + b)))) -
            u ^ 2 * (a * (1 + a) + b * (1 + b)) / (a * (1 + a) * (b * (1 + b))) := by
          have hapb_ne : a + b ≠ 0 := ne_of_gt hapb_pos
          have hd_ne : a * (1 + a) * (b * (1 + b)) ≠ 0 := ne_of_gt hdenom_pos
          field_simp
          ring
  have hterm1 : 8 * c ^ 2 * (1 + a + b) / ((a + b) * (a * (1 + a) * (b * (1 + b)))) ≤
      8 * u ^ 2 := by
    have h1 : 1 + a + b ≤ 4 := by linarith only [ha_le, hb_le]
    have h2 : 45 / 8 ≤ (a + b) * (a * (1 + a) * (b * (1 + b))) := by
      nlinarith only [hapb_ge, hdenom_ge]
    have hnum : 8 * c ^ 2 * (1 + a + b) ≤
        8 * u ^ 2 * ((a + b) * (a * (1 + a) * (b * (1 + b)))) := by
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith only [hc_sq, h1, h2, hc2_nn, hu2_nn]
    exact (div_le_iff₀ (mul_pos hapb_pos hdenom_pos)).mpr hnum
  have hterm1_nn : 0 ≤ 8 * c ^ 2 * (1 + a + b) / ((a + b) * (a * (1 + a) * (b * (1 + b)))) := by
    positivity
  have hterm2 : u ^ 2 * (a * (1 + a) + b * (1 + b)) / (a * (1 + a) * (b * (1 + b))) ≤
      8 * u ^ 2 := by
    have hsum : a * (1 + a) + b * (1 + b) ≤ 15 / 2 := by
      nlinarith only [ha_le, hb_le, ha_nn, hb_nn]
    have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
    have hnum : u ^ 2 * (a * (1 + a) + b * (1 + b)) ≤
        8 * u ^ 2 * (a * (1 + a) * (b * (1 + b))) := by
      nlinarith only [hsum, hdenom_ge, hu2_nn]
    exact (div_le_iff₀ hdenom_pos).mpr hnum
  have hterm2_nn : 0 ≤ u ^ 2 * (a * (1 + a) + b * (1 + b)) / (a * (1 + a) * (b * (1 + b))) := by
    positivity
  have hscaled : |1 / a + 1 / b - 2| ≤ 16 * u ^ 2 := by
    rw [hident]
    rw [abs_le]
    constructor <;> linarith
  have hlhs : 1 / vecDist (fun k => z k - v k) 0 +
      1 / vecDist (fun k => z k + v k) 0 - 2 / vecDist z 0 =
      (1 / a + 1 / b - 2) / r := by
    have h1 : vecDist (fun k => z k - v k) 0 = a * r := by
      dsimp only [a]; field_simp
    have h2 : vecDist (fun k => z k + v k) 0 = b * r := by
      dsimp only [b]; field_simp
    rw [h1, h2, show vecDist z 0 = r from rfl]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    field_simp
  rw [hlhs, abs_div, abs_of_pos hr_pos]
  have hrhs : 16 * ρ ^ 2 / r ^ 3 = (16 * u ^ 2) / r := by
    dsimp only [u]; field_simp
  rw [show 16 * vecDist v 0 ^ 2 / vecDist z 0 ^ 3 = 16 * ρ ^ 2 / r ^ 3 from rfl, hrhs]
  exact div_le_div_of_nonneg_right hscaled (le_of_lt hr_pos)

private lemma nat_sub_one_le_choose_two (k : ℕ) : k - 1 ≤ k * (k - 1) / 2 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have h : (k + 1) * 2 ≤ (k + 2) * (k + 1) := by nlinarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by simpa using h)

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
              (nSite i : ℝ) * (C' / L))) := by
  refine ⟨?_, ?_, remote_dipole_cancellation, ?_⟩
  · intro T r hT
    set φ := (Real.pi / 2) * ((r - T) / T)
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    refine ⟨hcs, ?_⟩
    have h1 : (1 / 2 : ℝ) * ((Real.pi / (2 * T) * Real.sin φ) ^ 2 +
        (Real.pi / (2 * T) * Real.cos φ) ^ 2) =
        (Real.pi ^ 2 / (8 * T ^ 2)) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      have hTne : T ≠ 0 := ne_of_gt hT
      field_simp
      ring
    rw [h1, hcs, mul_one]
  · intro L D_i P_i hL d_i R_i e_L hRi
    set x : ℝ := L ^ (1 / 5 : ℝ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hL _
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hL_eq : L = x ^ 5 := by
      rw [show x ^ 5 = (L ^ (1 / 5 : ℝ)) ^ (5 : ℝ) by norm_cast]
      rw [← Real.rpow_mul (le_of_lt hL)]
      norm_num
    have hL45 : L ^ (4 / 5 : ℝ) = x ^ 4 := by
      rw [show x ^ 4 = (L ^ (1 / 5 : ℝ)) ^ (4 : ℝ) by norm_cast]
      rw [← Real.rpow_mul (le_of_lt hL)]
      norm_num
    have hL35 : L ^ (3 / 5 : ℝ) = x ^ 3 := by
      rw [show x ^ 3 = (L ^ (1 / 5 : ℝ)) ^ (3 : ℝ) by norm_cast]
      rw [← Real.rpow_mul (le_of_lt hL)]
      norm_num
    have hL65 : L ^ (6 / 5 : ℝ) = x ^ 6 := by
      rw [show x ^ 6 = (L ^ (1 / 5 : ℝ)) ^ (6 : ℝ) by norm_cast]
      rw [← Real.rpow_mul (le_of_lt hL)]
      norm_num
    have hLm45 : L ^ (-(4 / 5 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hL), hL45]
    have hLm15 : L ^ (-(1 / 5 : ℝ)) = x⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hL)]
    have hRi_eq : R_i = x ^ 3 * (x + d_i) := by
      dsimp only [R_i]
      rw [hL45, hL35]
      ring
    have hxd_pos : 0 < x + d_i := by
      rw [hRi_eq] at hRi
      have hx3 : 0 < x ^ 3 := by positivity
      nlinarith
    have hxd_ne : x + d_i ≠ 0 := ne_of_gt hxd_pos
    have h1d_ne : 1 + d_i * x⁻¹ ≠ 0 := by
      have : 1 + d_i * x⁻¹ = (x + d_i) / x := by field_simp
      rw [this]
      exact div_ne_zero hxd_ne hx_ne
    have hRi_ne : R_i ≠ 0 := ne_of_gt hRi
    dsimp only [e_L]
    rw [hRi_eq, hLm45, hL65, hLm15, hL_eq]
    dsimp only [d_i] at hxd_ne h1d_ne ⊢
    field_simp
    ring
  · intro m nSite nExt L C' hL hC' hA hExcess
    set A : ℝ := L ^ (-(4 / 5 : ℝ)) / 2 - C' / L
    set B : ℝ := L ^ (-(4 / 5 : ℝ)) / 2
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have : 0 < L ^ (-(4 / 5 : ℝ)) := Real.rpow_pos_of_pos hL _
      linarith
    have hCL_nn : 0 ≤ C' / L := div_nonneg hC' (le_of_lt hL)
    have hterm : ∀ i : Fin m,
        ((nSite i - 1 : ℕ) : ℝ) * A - C' / L ≤
          ((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) * B - (nSite i : ℝ) * (C' / L) := by
      intro i
      rcases Nat.eq_zero_or_pos (nSite i) with h0 | hpos
      · simp only [h0, Nat.zero_sub, Nat.cast_zero, zero_mul, Nat.zero_div,
          sub_zero, zero_sub]
        linarith
      · have hch : ((nSite i - 1 : ℕ) : ℝ) ≤ ((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast nat_sub_one_le_choose_two (nSite i)
        have hns : (nSite i : ℝ) = ((nSite i - 1 : ℕ) : ℝ) + 1 := by
          have : nSite i = (nSite i - 1) + 1 := (Nat.sub_add_cancel hpos).symm
          exact_mod_cast this
        have h1 : ((nSite i - 1 : ℕ) : ℝ) * B ≤
            ((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) * B :=
          mul_le_mul_of_nonneg_right hch hB_nn
        dsimp only [A, B] at h1 ⊢
        rw [hns]
        linarith
    have hsum_le :
        (∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ)) * A - (m : ℝ) * (C' / L) ≤
          ∑ i : Fin m,
            (((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) * B - (nSite i : ℝ) * (C' / L)) := by
      calc (∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ)) * A - (m : ℝ) * (C' / L)
          = ∑ i : Fin m, (((nSite i - 1 : ℕ) : ℝ) * A - C' / L) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin m,
              (((nSite i * (nSite i - 1) / 2 : ℕ) : ℝ) * B - (nSite i : ℝ) * (C' / L)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
    have hcase : 1 ≤ nExt ∨ 1 ≤ ∑ i : Fin m, (nSite i - 1) := by
      by_cases hne : 1 ≤ nExt
      · exact Or.inl hne
      · right
        have hne0 : nExt = 0 := by omega
        rw [hne0, zero_add] at hExcess
        by_contra hlt
        have hzero : ∑ i : Fin m, (nSite i - 1) = 0 := by omega
        have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), nSite i - 1 = 0 :=
          Finset.sum_eq_zero_iff.mp hzero
        have hle1 : ∀ i : Fin m, nSite i ≤ 1 := by
          intro i
          have := hall i (Finset.mem_univ i)
          omega
        have hsum_m : ∑ i : Fin m, nSite i ≤ m := by
          calc ∑ i : Fin m, nSite i ≤ ∑ _i : Fin m, 1 :=
                Finset.sum_le_sum (fun i _ => hle1 i)
            _ = m := by simp
        omega
    have hmin_le : min (1 / 3 : ℝ) A ≤
        (nExt : ℝ) * (1 / 3 : ℝ) + (∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ)) * A := by
      have h1_nn : 0 ≤ (nExt : ℝ) * (1 / 3 : ℝ) := by positivity
      have h2_nn : 0 ≤ (∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ)) * A :=
        mul_nonneg (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)) hA
      rcases hcase with hne | hns
      · have hne' : (1 : ℝ) ≤ (nExt : ℝ) := by exact_mod_cast hne
        have h3 : min (1 / 3 : ℝ) A ≤ 1 / 3 := min_le_left _ _
        linarith
      · have hns' : (1 : ℝ) ≤ ∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ) := by
          exact_mod_cast hns
        have h3 : min (1 / 3 : ℝ) A ≤ A := min_le_right _ _
        have h4 : A ≤ (∑ i : Fin m, ((nSite i - 1 : ℕ) : ℝ)) * A := by
          nlinarith
        linarith
    have hmul : -(m : ℝ) * C' / L = -((m : ℝ) * (C' / L)) := by ring
    rw [hmul]
    linarith

theorem macro_jump_chord_and_binding_criterion
    (m ℓ u : ℕ) (L eL mStar g err badFloor : ℝ) (E U : ℕ → ℝ)
    (hℓu : ℓ < u) (hum : u ≤ m) (hL : 0 < L) (_hg : 0 < g) (herr : 0 < err)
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
    (∀ n : ℕ, 1 ≤ n → n ≤ m → E n < E (n - 1)) := by
  dsimp only
  set μL : ℝ := (E u - E ℓ) / ((u - ℓ : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((u - ℓ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hℓu
  have hk_ne : ((u - ℓ : ℕ) : ℝ) ≠ 0 := ne_of_gt hk_pos
  have huℓ_cast : ((u - ℓ : ℕ) : ℝ) = (u : ℝ) - (ℓ : ℝ) :=
    Nat.cast_sub (le_of_lt hℓu)
  have hℓm : ℓ ≤ m := le_trans (le_of_lt hℓu) hum
  have hGℓ := hGood ℓ hℓm
  have hGu := hGood u hum
  rw [hU_tie.1] at hGℓ
  rw [hU_tie.2] at hGu
  have hSlope : |μL - eL| ≤ 2 * err / (((u - ℓ : ℕ) : ℝ) * L) := by
    have hdiff : μL - eL =
        ((E u - (u : ℝ) * eL - mStar / L) - (E ℓ - (ℓ : ℝ) * eL - mStar / L)) /
          ((u - ℓ : ℕ) : ℝ) := by
      dsimp only [μL]
      rw [huℓ_cast] at hk_ne ⊢
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hk_pos]
    have htri : |(E u - (u : ℝ) * eL - mStar / L) - (E ℓ - (ℓ : ℝ) * eL - mStar / L)| ≤
        2 * err / L := by
      have h1 := abs_sub (E u - (u : ℝ) * eL - mStar / L) (E ℓ - (ℓ : ℝ) * eL - mStar / L)
      have h2 : err / L + err / L = 2 * err / L := by ring
      linarith
    have hrhs : (2 * err / L) / ((u - ℓ : ℕ) : ℝ) = 2 * err / (((u - ℓ : ℕ) : ℝ) * L) := by
      field_simp
    rw [← hrhs]
    exact div_le_div_of_nonneg_right htri (le_of_lt hk_pos)
  have hTie : E ℓ - μL * (ℓ : ℝ) = E u - μL * (u : ℝ) := by
    dsimp only [μL]
    rw [huℓ_cast] at hk_ne ⊢
    field_simp
    ring
  refine ⟨hSlope, hTie, ?_, ?_⟩
  · intro n hnℓ hnu
    by_cases hnm : n ≤ m
    · have hGn := hGood n hnm
      have hGap := hU_gap n hnm hnℓ hnu
      have hAℓ := abs_le.mp hGℓ
      have hAn := abs_le.mp hGn
      have hdiff_n : |(n : ℝ) - (ℓ : ℝ)| ≤ (m : ℝ) := by
        have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
        have hℓ_le : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ℓ]
      have hprod : |(eL - μL) * ((n : ℝ) - (ℓ : ℝ))| ≤
          (2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ) := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul hSlope hdiff_n (abs_nonneg _) (by positivity)
      have hprod_lo : -((2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ)) ≤
          (eL - μL) * ((n : ℝ) - (ℓ : ℝ)) := (abs_le.mp hprod).1
      have hdecomp : (E n - μL * (n : ℝ)) - (E ℓ - μL * (ℓ : ℝ)) =
          (E n - (n : ℝ) * eL - U n / L) - (E ℓ - (ℓ : ℝ) * eL - mStar / L) +
            (U n - mStar) / L + (eL - μL) * ((n : ℝ) - (ℓ : ℝ)) := by
        ring
      have hUdiv : g / L ≤ (U n - mStar) / L :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hL)
      have hpos_margin : 0 < (g - 2 * err * (1 + (m : ℝ) / ((u - ℓ : ℕ) : ℝ))) / L :=
        div_pos (by linarith) hL
      have hsimp : (g - 2 * err * (1 + (m : ℝ) / ((u - ℓ : ℕ) : ℝ))) / L =
          g / L - 2 * err / L - (2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ) := by
        field_simp
        ring
      have h2err : err / L + err / L = 2 * err / L := by ring
      linarith
    · have hgt : m < n := Nat.lt_of_not_ge hnm
      have hB := hBad μL hSlope n hgt
      have hAℓ := abs_le.mp hGℓ
      have hℓ_le : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      have hprod : (eL - μL) * (ℓ : ℝ) ≤ (2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ) := by
        have h1 : (eL - μL) * (ℓ : ℝ) ≤ |eL - μL| * (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hℓ_nn
        have h2 : |eL - μL| * (ℓ : ℝ) ≤ (2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ) := by
          rw [abs_sub_comm]
          exact mul_le_mul hSlope hℓ_le hℓ_nn (by positivity)
        linarith
      have hdecomp : E ℓ - μL * (ℓ : ℝ) =
          (E ℓ - (ℓ : ℝ) * eL - mStar / L) + mStar / L + (eL - μL) * (ℓ : ℝ) := by
        ring
      have hlt : (mStar + err + (m : ℝ) * (2 * err / ((u - ℓ : ℕ) : ℝ))) / L < badFloor / L :=
        div_lt_div_of_pos_right hMarginBad hL
      have hsimp : (mStar + err + (m : ℝ) * (2 * err / ((u - ℓ : ℕ) : ℝ))) / L =
          err / L + mStar / L + (2 * err / (((u - ℓ : ℕ) : ℝ) * L)) * (m : ℝ) := by
        field_simp
        ring
      linarith
  · intro n hn1 hnm
    have hGn := abs_le.mp (hGood n hnm)
    have hGn1 := abs_le.mp (hGood (n - 1) (by omega))
    have hRn := hU_range n hnm
    have hRn1 := hU_range (n - 1) (by omega)
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
    rw [hn_cast] at hGn1
    have hUdiff : (U n - U (n - 1)) / L ≤ (-mStar) / L :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hL)
    have hstep : E n - E (n - 1) ≤ eL + (-mStar + 2 * err) / L := by
      have h1 : (U n - U (n - 1)) / L + 2 * err / L ≤ (-mStar + 2 * err) / L := by
        have h2 : (-mStar) / L + 2 * err / L = (-mStar + 2 * err) / L := by ring
        linarith
      have h3 : U n / L - U (n - 1) / L = (U n - U (n - 1)) / L := by ring
      have h4 : err / L + err / L = 2 * err / L := by ring
      linarith
    linarith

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
      L ^ (1 / 5 : ℝ) / 2 = m ^ (9 : ℝ) / 2) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hexp : (2 + Real.pi ^ 2 / 4) / 20 < 1 / 4 := by
    have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    norm_num at hsq
    linarith
  refine ⟨hexp, ?_, ?_, ?_⟩
  · intro N hN
    have hN_pos : 0 < N := by linarith
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Real.rpow_def_of_pos hN_pos]
    apply mul_le_mul_of_nonneg_left _ hlog2_nn
    apply Real.exp_le_exp.mpr
    have h1 : Real.log N * -(1 / 4 : ℝ) = -(1 / 4 : ℝ) * Real.log N := by ring
    have h2 : -(2 + Real.pi ^ 2 / 4) * (Real.log N / 20) =
        -((2 + Real.pi ^ 2 / 4) / 20) * Real.log N := by ring
    rw [h1, h2]
    nlinarith
  · intro lam hlam
    dsimp only
    have hlam_pos : 0 < lam := by linarith
    have h1 : 0 < 1 + 2048 / lam := by positivity
    rw [div_lt_div_iff₀ (by linarith : 0 < lam / 20) (by norm_num : (0 : ℝ) < 6)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1]
    have h2 : 2 * 6 * (1 + 2048 / lam) = 12 + 24576 / lam := by ring
    have h3 : 2048 / lam * (lam / 20) = 2048 / 20 := by
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
    rw [h2, h3]
    have h4 : 24576 / lam ≤ 24576 / 280 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
    linarith
  · intro m hm
    have hm_pos : 0 < m := by linarith
    have hm_nn : 0 ≤ m := le_of_lt hm_pos
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Real.rpow_mul hm_nn]
      conv_lhs => arg 1; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm_pos]
      norm_num
    · rw [← Real.rpow_mul hm_nn, ← Real.rpow_add hm_pos]
      norm_num
    · conv_lhs => arg 1; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm_pos]
      norm_num
    · rw [← Real.rpow_mul hm_nn]
      norm_num

end

end CoulombFluctuations.Proofs
