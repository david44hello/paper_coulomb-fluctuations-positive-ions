/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
public import CoulombFluctuations.Defs.Inputs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import CoulombFluctuations.Proofs.Section2StrictBound
import CoulombFluctuations.Proofs.Section5TwelveProton
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Non-Vacuity Consistency Witnesses and Conditional Headline Theorems (Theorems 1–4)

Proves all four `nv_*` consistency witnesses and all four conditional headline
applications (`thm_1`–`thm_4`).
-/

@[expose] public section

namespace CoulombFluctuations.Proofs

/-! ### Non-Vacuity Consistency Witnesses -/

/-- Consistency witness inhabiting `StrictFluctuationInput` with `d = 2`, `N = 3`,
support `{2, 4}`, and sharp variance `Var X = 1 = (N - 1)/2`. -/
theorem nv_strict_fluctuation_input : Nonempty StrictFluctuationInput := by
  refine ⟨{
    d := 2
    hd := by omega
    N := 3
    hN := by norm_num
    supp := {2, 4}
    hSuppNonempty := ⟨2, by decide⟩
    ℓ := 2
    u := 4
    hℓ_mem := by decide
    hu_mem := by decide
    hℓ_le := by intro n hn; simp at hn; rcases hn with rfl | rfl <;> omega
    hu_ge := by intro n hn; simp at hn; rcases hn with rfl | rfl <;> omega
    hMeanBounds := by norm_num
    varX := 1
    hVarLe := by norm_num
    hExchange := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      by_cases hab : a = b
      · subst hab
        refine ⟨0, Fin.elim0, Fin.elim0, by omega, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          by simp, fun _ h2 => by omega⟩
        rcases ha with rfl | rfl <;> omega
      · refine ⟨6, fun i k => if k.1 = 0 then (i.1 : ℝ) else 0, fun _ => 1, ?_, ?_, ?_,
          fun _ => Or.inl rfl, ?_, ?_⟩
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab <;> omega
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab <;> omega
        · intro i j hij
          have h0 := congrFun hij ⟨0, by omega⟩
          simp only [↓reduceIte, Nat.cast_inj] at h0
          exact Fin.ext h0
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab <;> norm_num
        · intro heq
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab <;> norm_num at heq
  }⟩

/-- Consistency witness inhabiting `SharpAsymptoticInput` in dimension `d = 2`. -/
theorem nv_sharp_asymptotic_input : Nonempty SharpAsymptoticInput := by
  refine ⟨{
    d := 2
    hd := by omega
    supDiam := fun N => min (Real.sqrt (2 * N)) ((1 + Real.sqrt (8 * N - 7)) / 2)
    supUpperExc := fun N => min (Real.sqrt (2 * N)) ((1 + Real.sqrt (8 * N - 7)) / 2)
    supLowerExc := fun N => min (Real.sqrt (2 * N)) ((1 + Real.sqrt (8 * N - 7)) / 2)
    supVar := fun N => N / 2 - 1
    hUpperBounds := fun N _ =>
      ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _, by linarith⟩
    hLowerPlan := by
      intro ε δ hε0 _ hδ0 _
      refine ⟨max 10 (4 / δ), fun N hN => ?_⟩
      dsimp only
      have hN10 : 10 ≤ N := le_trans (le_max_left _ _) hN
      have hNδ : 4 / δ ≤ N := le_trans (le_max_right _ _) hN
      have h2N_pos : 0 < 2 * N := by linarith
      have hsqrt_le : Real.sqrt (2 * N) ≤ (1 + Real.sqrt (8 * N - 7)) / 2 := by
        have h1 : 4 * Real.sqrt (2 * N) ≥ 8 := by
          have : (2 : ℝ) ≤ Real.sqrt (2 * N) :=
            Real.le_sqrt_of_sq_le (by linarith)
          linarith
        have hsq : (2 * Real.sqrt (2 * N) - 1) ^ 2 ≤ 8 * N - 7 := by
          have h2 : Real.sqrt (2 * N) ^ 2 = 2 * N := Real.sq_sqrt (le_of_lt h2N_pos)
          nlinarith
        have h3 : 2 * Real.sqrt (2 * N) - 1 ≤ Real.sqrt (8 * N - 7) := by
          calc 2 * Real.sqrt (2 * N) - 1 ≤ |2 * Real.sqrt (2 * N) - 1| := le_abs_self _
            _ = Real.sqrt ((2 * Real.sqrt (2 * N) - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (8 * N - 7) := Real.sqrt_le_sqrt hsq
        linarith
      have hmin_eq : min (Real.sqrt (2 * N)) ((1 + Real.sqrt (8 * N - 7)) / 2) = Real.sqrt (2 * N) :=
        min_eq_left hsqrt_le
      set k := satParamK ε δ N
      have hk_le_M : (k : ℝ) ≤ (satParamM δ N : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have hM_le : (satParamM δ N : ℝ) ≤ Real.sqrt (2 * N / (1 + δ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hk_le_sq : (k : ℝ) ≤ Real.sqrt (2 * N / (1 + δ)) := le_trans hk_le_M hM_le
      have hsq_lt : Real.sqrt (2 * N / (1 + δ)) ≤ Real.sqrt (2 * N) := by
        apply Real.sqrt_le_sqrt
        exact div_le_self (le_of_lt h2N_pos) (by linarith)
      have hk_le : (k : ℝ) ≤ Real.sqrt (2 * N) := le_trans hk_le_sq hsq_lt
      intro ℓ hℓN hNu _
      rw [hmin_eq]
      have hcast : ((ℓ + k : ℕ) : ℝ) = (ℓ : ℝ) + (k : ℝ) := Nat.cast_add ℓ k
      rw [hcast] at hNu ⊢
      have hk_pos : 0 < (k : ℝ) := by linarith
      refine ⟨hk_le, ?_, by linarith, by linarith⟩
      -- Variance ≤ k² / 4 ≤ N / (2(1 + δ)) ≤ N / 2 - 1
      have hvar_k : ((N - (ℓ : ℝ)) / (k : ℝ)) * (1 - (N - (ℓ : ℝ)) / (k : ℝ)) * (k : ℝ) ^ 2 ≤
          (k : ℝ) ^ 2 / 4 := by
        set θ := (N - (ℓ : ℝ)) / (k : ℝ)
        have hθ : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
        nlinarith [sq_nonneg (k : ℝ)]
      have hk2 : (k : ℝ) ^ 2 ≤ 2 * N / (1 + δ) := by
        calc (k : ℝ) ^ 2 ≤ Real.sqrt (2 * N / (1 + δ)) ^ 2 := by nlinarith
          _ = 2 * N / (1 + δ) := Real.sq_sqrt (by positivity)
      have hN_gap : 2 * N / (1 + δ) / 4 ≤ N / 2 - 1 := by
        have h1δ : 0 < 1 + δ := by linarith
        have hδN : 4 ≤ δ * N := (div_le_iff₀ hδ0).mp hNδ |> fun h => by linarith
        have hdiff : N / 2 - 1 - 2 * N / (1 + δ) / 4 = (δ * N - 2 - 2 * δ) / (2 * (1 + δ)) := by
          field_simp [ne_of_gt h1δ]; ring
        have hnum : 0 ≤ δ * N - 2 - 2 * δ := by linarith
        have : 0 ≤ (δ * N - 2 - 2 * δ) / (2 * (1 + δ)) := div_nonneg hnum (by positivity)
        linarith
      linarith
  }⟩

/-- Consistency witness inhabiting `MacroJumpInput`. -/
theorem nv_macro_jump_input : Nonempty MacroJumpInput := by
  let ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 10)
  let δ : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 10)
  let M : ℕ → ℕ := fun N => 2 * Nat.floor (Real.sqrt (2 * (N : ℝ) / (1 + δ N)) / 2)
  let k : ℕ → ℕ := fun N => M N - 2 * Nat.ceil (ε N * (M N : ℝ))
  let L : ℕ → ℝ := fun N => ((N : ℝ) + 10) ^ (5 : ℝ)
  let eL : ℕ → ℝ := fun N => -(1 / 2 : ℝ) - (L N) ^ (-(4 / 5 : ℝ))
  let U : ℕ → ℕ → ℝ := fun N n => if n = N - k N / 2 ∨ n = N + k N / 2 then -1 else 0
  let E : ℕ → ℕ → ℝ := fun N n =>
    if n ≤ 2 * N then (n : ℝ) * eL N + U N n / L N
    else (n : ℝ) * (eL N + 1 / L N) + 10 / L N
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 10) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have hK_good : ∀ N ≥ 100, 2 ≤ k N ∧ k N ≤ 2 * N := by
    intro N hN
    have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1δ : 1 + δ N ≤ 2 := by
      dsimp only [δ]
      have : (1 : ℝ) / ((N : ℝ) + 10) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hrad : (100 : ℝ) ≤ 2 * (N : ℝ) / (1 + δ N) := by
      rw [le_div_iff₀ (by dsimp only [δ]; positivity)]
      nlinarith
    have hsq_ge : (10 : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / (1 + δ N)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hfl_ge : 5 ≤ Nat.floor (Real.sqrt (2 * (N : ℝ) / (1 + δ N)) / 2) :=
      Nat.le_floor (by linarith)
    have hM_ge : 10 ≤ M N := by dsimp only [M]; omega
    have hM_le_sq : (M N : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / (1 + δ N)) := by
      dsimp only [M]
      push_cast
      have hfl : (Nat.floor (Real.sqrt (2 * (N : ℝ) / (1 + δ N)) / 2) : ℝ) ≤
          Real.sqrt (2 * (N : ℝ) / (1 + δ N)) / 2 := Nat.floor_le (by positivity)
      linarith
    have hsq_le : Real.sqrt (2 * (N : ℝ) / (1 + δ N)) ≤ (N : ℝ) := by
      have hle : 2 * (N : ℝ) / (1 + δ N) ≤ (N : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by dsimp only [δ]; positivity)]
        have hδ0 : 0 ≤ δ N := by dsimp only [δ]; positivity
        nlinarith
      calc Real.sqrt (2 * (N : ℝ) / (1 + δ N)) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = (N : ℝ) := Real.sqrt_sq (by linarith)
    have hM_le_N : (M N : ℝ) ≤ (N : ℝ) := le_trans hM_le_sq hsq_le
    have hεM : ε N * (M N : ℝ) ≤ 1 := by
      dsimp only [ε]
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith
    have hceil : Nat.ceil (ε N * (M N : ℝ)) ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hεM)
    have hMN_nat : M N ≤ N := by exact_mod_cast hM_le_N
    dsimp only [k]
    omega
  refine ⟨{
    N0 := 100
    ε := ε
    δ := δ
    hε_bounds := fun N hN => by
      have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [ε]
      exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    hδ_bounds := fun N hN => by
      have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [δ]
      exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    hε_tendsto := hε_tend
    hδ_tendsto := hε_tend
    k := k
    hK_def := fun N hN => ⟨rfl, (hK_good N hN).1, (hK_good N hN).2⟩
    L := L
    E := E
    U := U
    mStar := fun _ => -1
    gap := fun _ => 1
    err := fun N => 1 / (8 * (N : ℝ) + 8)
    badFloor := fun _ => 10
    hL_pos := fun N _ => Real.rpow_pos_of_pos (by positivity) _
    hGap_pos := fun _ _ => zero_lt_one
    hErr_pos := fun N _ => by positivity
    hMStar_nonpos := fun _ _ => by norm_num
    hU_tie := fun N _ => by
      refine ⟨by simp [U], by simp [U], ?_, ?_⟩
      · intro n _ h1 h2; simp [U, h1, h2]
      · intro n _; by_cases h : n = N - k N / 2 ∨ n = N + k N / 2 <;> simp [U, h]
    hGoodExpansion := fun N _ n hn => by
      dsimp only [E, eL, L]
      rw [ite_eq_left hn]
      have h0 : (n : ℝ) * (-(1 / 2 : ℝ) - (((N : ℝ) + 10) ^ (5 : ℝ)) ^ (-(4 / 5 : ℝ))) +
          U N n / ((N : ℝ) + 10) ^ (5 : ℝ) -
          (n : ℝ) * (-(1 / 2 : ℝ) - (((N : ℝ) + 10) ^ (5 : ℝ)) ^ (-(4 / 5 : ℝ))) -
          U N n / ((N : ℝ) + 10) ^ (5 : ℝ) = 0 := by ring
      rw [h0, abs_zero]
      exact div_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos (by positivity) _))
    hBadExclusion := fun N hN μ hμ n hn => by
      have hμ' : |μ - eL N| ≤ 2 * (1 / (8 * (N : ℝ) + 8)) / ((k N : ℝ) * L N) := hμ
      dsimp only [E]
      have hnot : ¬ n ≤ 2 * N := by omega
      rw [ite_eq_right hnot]
      have hL_pos : 0 < L N := Real.rpow_pos_of_pos (by positivity) _
      have hk2 : (2 : ℝ) ≤ (k N : ℝ) := by exact_mod_cast (hK_good N hN).1
      have hμ_le : μ - eL N ≤ 1 / L N := by
        have hhi := (abs_le.mp hμ').2
        have h1 : 2 * (1 / (8 * (N : ℝ) + 8)) / ((k N : ℝ) * L N) ≤ 1 / L N := by
          rw [div_le_div_iff₀ (by positivity) hL_pos]
          have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hsmall : 2 * (1 / (8 * (N : ℝ) + 8)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          nlinarith
        linarith
      have hterm : 0 ≤ (n : ℝ) * (eL N + 1 / L N - μ) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    hMargins := fun N hN => by
      have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hk2 : (2 : ℝ) ≤ (k N : ℝ) := by exact_mod_cast (hK_good N hN).1
      have h2N_k : (2 * (N : ℝ)) / (k N : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have herr_pos : 0 < 1 / (8 * (N : ℝ) + 8) := by positivity
      have herr_mul : 2 * (1 / (8 * (N : ℝ) + 8)) * (1 + (N : ℝ)) = 1 / 4 := by
        field_simp [show (8 * (N : ℝ) + 8) ≠ 0 by linarith]; ring
      refine ⟨?_, ?_, ?_⟩
      · have : 2 * (1 / (8 * (N : ℝ) + 8)) * (1 + 2 * (N : ℝ) / (k N : ℝ)) ≤
            2 * (1 / (8 * (N : ℝ) + 8)) * (1 + (N : ℝ)) := by nlinarith
        linarith
      · have h1 : (2 * (N : ℝ)) * (2 * (1 / (8 * (N : ℝ) + 8)) / (k N : ℝ)) ≤ 1 / 4 := by
          have : (2 * (N : ℝ)) * (2 * (1 / (8 * (N : ℝ) + 8)) / (k N : ℝ)) =
              2 * (1 / (8 * (N : ℝ) + 8)) * (2 * (N : ℝ) / (k N : ℝ)) := by ring
          rw [this]
          nlinarith
        have h2 : 1 / (8 * (N : ℝ) + 8) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · have hL_ge : (100 : ℝ) ≤ L N := by
          dsimp only [L]
          calc (100 : ℝ) ≤ (N : ℝ) + 10 := by linarith
            _ = ((N : ℝ) + 10) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((N : ℝ) + 10) ^ (5 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hL_pos : 0 < L N := by linarith
        have hpow_pos : 0 < (L N) ^ (-(4 / 5 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
        have hnum : -(-1 : ℝ) + 2 * (1 / (8 * (N : ℝ) + 8)) ≤ 2 := by
          have : 1 / (8 * (N : ℝ) + 8) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hdiv : (-(-1 : ℝ) + 2 * (1 / (8 * (N : ℝ) + 8))) / L N < 1 / 2 := by
          rw [div_lt_iff₀ hL_pos]; linarith
        linarith
  }⟩

/-- Consistency witness inhabiting `TwelveProtonQuantumInput` at `L = 10⁶⁰`. -/
theorem nv_twelve_proton_quantum_input : Nonempty TwelveProtonQuantumInput := by
  let L : ℝ := 10 ^ 60
  let eL : ℝ := -(1 / 2 : ℝ) - (10 ^ 6 : ℝ) / L
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hne : ∀ n ≤ 6, (Finset.univ.filter (fun S : Finset (Fin 6) => S.card = n)).Nonempty := by
    intro n hn
    obtain ⟨S, _, hS⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 6))) (n := n) (by simpa using hn)
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  let uMin : ℕ → ℝ := fun n =>
    if h : n ≤ 6 then
      (Finset.univ.filter (fun S : Finset (Fin 6) => S.card = n)).inf' (hne n h) sixU
    else 0
  let E : ℕ → ℝ := fun n =>
    if n ≤ 6 then (n : ℝ) * eL + uMin n / L
    else (n : ℝ) * (eL + 1 / L) + (10 ^ 6 : ℝ) / L
  refine ⟨{
    L := L
    hL := le_refl _
    E := E
    hGoodUpper := fun n hn S hS => by
      dsimp only [E, eL, uMin]
      rw [ite_eq_left hn, dite_eq_left hn]
      have hle : (Finset.univ.filter (fun T : Finset (Fin 6) => T.card = n)).inf' (hne n hn) sixU ≤
          sixU S :=
        Finset.inf'_le sixU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      have hdiv :
          (Finset.univ.filter (fun T : Finset (Fin 6) => T.card = n)).inf' (hne n hn) sixU / L ≤
            (sixU S + 1 / 1000) / L :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
      linarith
    hGoodLower := fun n hn => by
      obtain ⟨S, hSmem, hSeq⟩ :=
        Finset.exists_mem_eq_inf' (hne n hn) sixU
      refine ⟨S, (Finset.mem_filter.mp hSmem).2, ?_⟩
      dsimp only [E, eL, uMin]
      rw [ite_eq_left hn, dite_eq_left hn, ← hSeq]
      have hdiv : (sixU S - 1 / 1000) / L ≤ sixU S / L :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hL_pos)
      linarith
    hBadExclusion := fun μ hμ n hn => by
      dsimp only [E, eL]
      have hnot : ¬ n ≤ 6 := by omega
      rw [ite_eq_right hnot]
      have hμ_hi : μ - eL ≤ 1 / L := (abs_le.mp hμ).2
      have hterm : 0 ≤ (n : ℝ) * (eL + 1 / L - μ) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      have hfloor : (-24 + min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4)) / L ≤ (10 ^ 6 : ℝ) / L := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hL_pos)
        have : min (L / 3) ((10 ^ 6 : ℝ) / 3 - 4) ≤ (10 ^ 6 : ℝ) / 3 - 4 := min_le_right _ _
        linarith
      linarith
  }⟩

/-! ### Conditional Headline Applications (Theorems 1–4) -/

/-- Theorem 1 (conditional on `StrictFluctuationInput`). -/
theorem thm_1_strict_fluctuation_and_variance (I : StrictFluctuationInput) :
    (∀ n ∈ I.supp, 1 ≤ n) ∧
    (∀ a ∈ I.supp, ∀ b ∈ I.supp, ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) - 2) ∧
    (∀ j : ℕ, 2 ≤ j → ¬ (j * (j - 1) / 2 ∈ I.supp ∧ (j + 1) * j / 2 ∈ I.supp)) ∧
    ((I.u : ℝ) - (I.ℓ : ℝ) ≤ (1 + Real.sqrt (8 * I.N - 7)) / 2) ∧
    I.varX ≤ I.N / 2 - 7 / 16 ∧
    ((∃ n : ℤ, (n : ℝ) = I.N) → I.varX ≤ (I.N - 1) / 2) := by
  have hstrict_thm := strict_bound_and_triangular_exclusion
  have hvar_thm := sharp_variance_bounds_and_attainment
  -- 1. Every supported count is positive: since N > 1 and N ≤ u, u ≥ 2; pairing with 0 violates (u-0)² ≤ u
  have hpos : ∀ n ∈ I.supp, 1 ≤ n := by
    intro n hn
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hu_gt1 : (1 : ℝ) < (I.u : ℝ) := lt_of_lt_of_le I.hN I.hMeanBounds.2
    have hu2 : 2 ≤ I.u := by
      have : (1 : ℕ) < I.u := by exact_mod_cast hu_gt1
      omega
    obtain ⟨m, _, _, hm_le, _, _, _, hsq_le, _⟩ := I.hExchange 0 hn I.u I.hu_mem
    have h1 : (I.u : ℤ) ^ 2 ≤ (I.u : ℤ) := by
      have : ((I.u : ℤ) - (0 : ℕ)) ^ 2 ≤ (m : ℤ) := hsq_le
      have : (m : ℤ) ≤ (0 + I.u : ℕ) := by exact_mod_cast hm_le
      push_cast at *
      linarith
    have hu2Z : (2 : ℤ) ≤ (I.u : ℤ) := by exact_mod_cast hu2
    nlinarith
  -- 2. Strict bound (b - a)² ≤ a + b - 2 across all supported counts
  have hstrict : ∀ a ∈ I.supp, ∀ b ∈ I.supp, ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) - 2 := by
    intro a ha b hb
    have ha1 := hpos a ha
    have hb1 := hpos b hb
    have hab2 : 2 ≤ a + b := by omega
    obtain ⟨m, x, s, hm_le, hm_mod, hx_inj, hs, hsq_le, hnoeq⟩ := I.hExchange a ha b hb
    by_cases hlt : m < a + b
    · have hm2 : (m : ℤ) ≤ (a + b : ℤ) - 2 := by omega
      linarith
    · have hm_eq : m = a + b := by omega
      have hsq_lt : ((b : ℤ) - (a : ℤ)) ^ 2 < (a + b : ℤ) := by
        have hle_ab : ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (a + b : ℤ) := by
          have : (m : ℤ) = (a + b : ℤ) := by exact_mod_cast hm_eq
          linarith
        rcases lt_or_eq_of_le hle_ab with hlt' | heq'
        · exact hlt'
        · exfalso
          have hmeqZ : ((b : ℤ) - (a : ℤ)) ^ 2 = (m : ℤ) := by
            have : (m : ℤ) = (a + b : ℤ) := by exact_mod_cast hm_eq
            linarith
          have hm2 : 2 ≤ m := by omega
          exact (hyperplane_sweep_to_collinear_cancel I.hd hm2 x s hx_inj hs (hnoeq hmeqZ hm2)).2
      exact hstrict_thm.1 a b hab2 hsq_lt
  -- 3. Triangular pair exclusion
  have htri : ∀ j : ℕ, 2 ≤ j → ¬ (j * (j - 1) / 2 ∈ I.supp ∧ (j + 1) * j / 2 ∈ I.supp) := by
    intro j hj ⟨ha, hb⟩
    exact (hstrict_thm.2.1 j hj).2 (hstrict _ ha _ hb)
  -- 4. Diameter and variance bounds
  have hℓu : I.ℓ ≤ I.u := I.hℓ_le I.u I.hu_mem
  have hstrict_ℓu : ((I.u : ℝ) - (I.ℓ : ℝ)) ^ 2 ≤ (I.u : ℝ) + (I.ℓ : ℝ) - 2 := by
    have hZ := hstrict I.ℓ I.hℓ_mem I.u I.hu_mem
    have hR : (((I.u : ℤ) - (I.ℓ : ℤ)) ^ 2 : ℝ) ≤ (((I.ℓ : ℤ) + (I.u : ℤ) - 2 : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    linarith
  have hdiam : (I.u : ℝ) - (I.ℓ : ℝ) ≤ (1 + Real.sqrt (8 * I.N - 7)) / 2 :=
    (hstrict_thm.2.2 I.ℓ I.u I.N hℓu I.hMeanBounds.1 I.hMeanBounds.2 I.hN hstrict_ℓu).1
  have hvar := hvar_thm.2.1 (I.ℓ : ℤ) (I.u : ℤ) I.N I.varX
    (by exact_mod_cast I.hMeanBounds.1) (by exact_mod_cast I.hMeanBounds.2) I.hN
    (by exact_mod_cast hstrict_ℓu) (by exact_mod_cast I.hVarLe)
  exact ⟨hpos, hstrict, htri, hdiam, hvar.1, hvar.2⟩

/-! ### Helper Asymptotics for Theorems 2 and 3 -/

private lemma satParamK_div_sqrt_tendsto (ε δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Filter.Tendsto
      (fun N : ℝ => (satParamK ε δ N : ℝ) / Real.sqrt (2 * N))
      Filter.atTop (nhds ((1 - 2 * ε) / Real.sqrt (1 + δ))) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hsq1δ : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1δ
  rw [Metric.tendsto_atTop]
  intro η hη
  let C : ℝ := 4 / Real.sqrt (1 + δ) + 4
  refine ⟨max 100 ((C / η) ^ 2), fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN
  have hNη : (C / η) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have h2N_pos : 0 < 2 * N := by linarith
  have hsq2N_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr h2N_pos
  set X : ℝ := Real.sqrt (2 * N / (1 + δ))
  have hX_eq : X = Real.sqrt (2 * N) / Real.sqrt (1 + δ) := Real.sqrt_div (le_of_lt h2N_pos) _
  set M := satParamM δ N
  have hM_le : (M : ℝ) ≤ X := Nat.floor_le (Real.sqrt_nonneg _)
  have hM_gt : X - 1 < (M : ℝ) := by
    have hfl : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
    linarith
  have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  set c := Nat.ceil (ε * (M : ℝ))
  have hc_ge : ε * (M : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < ε * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2c_le_M : 2 * c ≤ M := by
    have hX_ge : 10 ≤ X := by
      have : (100 : ℝ) ≤ 2 * N / (1 + δ) := by
        rw [le_div_iff₀ h1δ]
        nlinarith
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by linarith
    have hlt : (2 * c : ℝ) < (M : ℝ) + 1 := by nlinarith
    have hnat : 2 * c < M + 1 := by exact_mod_cast hlt
    omega
  have hk_cast : (satParamK ε δ N : ℝ) = (M : ℝ) - 2 * (c : ℝ) := by
    dsimp only [satParamK]
    rw [Nat.cast_sub h2c_le_M]
    push_cast; rfl
  rw [Real.dist_eq, hk_cast]
  have hupper : (M : ℝ) - 2 * (c : ℝ) ≤ (1 - 2 * ε) * X + 2 * ε := by nlinarith
  have hlower : (1 - 2 * ε) * X - (1 - 2 * ε) - 2 ≤ (M : ℝ) - 2 * (c : ℝ) := by nlinarith
  have hdiv_hi : ((M : ℝ) - 2 * (c : ℝ)) / Real.sqrt (2 * N) - (1 - 2 * ε) / Real.sqrt (1 + δ) ≤
      3 / Real.sqrt (2 * N) := by
    have h1 : (1 - 2 * ε) * X / Real.sqrt (2 * N) = (1 - 2 * ε) / Real.sqrt (1 + δ) := by
      rw [hX_eq]; field_simp [ne_of_gt hsq2N_pos, ne_of_gt hsq1δ]
    have h2 : ((M : ℝ) - 2 * (c : ℝ)) / Real.sqrt (2 * N) ≤
        ((1 - 2 * ε) * X + 2 * ε) / Real.sqrt (2 * N) :=
      div_le_div_of_nonneg_right hupper (le_of_lt hsq2N_pos)
    rw [add_div, h1] at h2
    have h3 : 2 * ε / Real.sqrt (2 * N) ≤ 3 / Real.sqrt (2 * N) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq2N_pos)
    linarith
  have hdiv_lo : -(3 / Real.sqrt (2 * N)) ≤
      ((M : ℝ) - 2 * (c : ℝ)) / Real.sqrt (2 * N) - (1 - 2 * ε) / Real.sqrt (1 + δ) := by
    have h1 : (1 - 2 * ε) * X / Real.sqrt (2 * N) = (1 - 2 * ε) / Real.sqrt (1 + δ) := by
      rw [hX_eq]; field_simp [ne_of_gt hsq2N_pos, ne_of_gt hsq1δ]
    have h2 : ((1 - 2 * ε) * X - 3) / Real.sqrt (2 * N) ≤
        ((M : ℝ) - 2 * (c : ℝ)) / Real.sqrt (2 * N) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq2N_pos)
    rw [sub_div, h1] at h2
    linarith
  have hsmall : 3 / Real.sqrt (2 * N) < η := by
    have hsq_ge : C / η ≤ Real.sqrt N := by
      have : 0 ≤ C / η := by dsimp only [C]; positivity
      calc C / η = Real.sqrt ((C / η) ^ 2) := (Real.sqrt_sq this).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hNη
    have hsq2 : Real.sqrt N ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (by linarith)
    have hC4 : 4 ≤ C := by dsimp only [C]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hsq1δ]
    rw [div_lt_iff₀ hsq2N_pos]
    have hCη : C ≤ η * Real.sqrt (2 * N) := by
      have := (div_le_iff₀ hη).mp (le_trans hsq_ge hsq2)
      linarith
    linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Theorem 2 (conditional on `SharpAsymptoticInput`): constructs balanced and
separate one-sided count choices and deduces all four sharp asymptotic limits. -/
theorem thm_2_sharp_asymptotic_constants (I : SharpAsymptoticInput) :
    Filter.Tendsto (fun N : ℝ => I.supDiam N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supUpperExc N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supLowerExc N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℝ => I.supVar N / (N / 2)) Filter.atTop (nhds 1) := by
  -- Upper bound limit: ((1 + √(8N - 7))/2) / √(2N) → 1
  have hup_ratio :
      Filter.Tendsto (fun N : ℝ => ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N))
        Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    refine ⟨max 2 (2 / η ^ 2), fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hNη : 2 / η ^ 2 ≤ N := le_trans (le_max_right _ _) hN
    have hsq_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by linarith)
    have h8_le : Real.sqrt (8 * N - 7) ≤ 2 * Real.sqrt (2 * N) := by
      have : 8 * N - 7 ≤ (2 * Real.sqrt (2 * N)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, this⟩
    have h8_ge : 2 * Real.sqrt (2 * N) - 2 ≤ Real.sqrt (8 * N - 7) := by
      have hsq : (2 * Real.sqrt (2 * N) - 2) ^ 2 ≤ 8 * N - 7 := by
        have h2 : Real.sqrt (2 * N) ^ 2 = 2 * N := Real.sq_sqrt (by linarith)
        have hge2 : (2 : ℝ) ≤ Real.sqrt (2 * N) := Real.le_sqrt_of_sq_le (by linarith)
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    have hhi : ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N) - 1 ≤ 1 / Real.sqrt (2 * N) := by
      have h1 : (1 + 2 * Real.sqrt (2 * N)) / 2 / Real.sqrt (2 * N) - 1 = 1 / (2 * Real.sqrt (2 * N)) := by
        field_simp [ne_of_gt hsq_pos]; ring
      have h2 : ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N) ≤
          ((1 + 2 * Real.sqrt (2 * N)) / 2) / Real.sqrt (2 * N) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_pos)
      have h3 : 1 / (2 * Real.sqrt (2 * N)) ≤ 1 / Real.sqrt (2 * N) := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]; linarith
      linarith
    have hlo : -(1 / Real.sqrt (2 * N)) ≤ ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N) - 1 := by
      have h1 : (1 + (2 * Real.sqrt (2 * N) - 2)) / 2 / Real.sqrt (2 * N) - 1 =
          -(1 / (2 * Real.sqrt (2 * N))) := by
        field_simp [ne_of_gt hsq_pos]; ring
      have h2 : ((1 + (2 * Real.sqrt (2 * N) - 2)) / 2) / Real.sqrt (2 * N) ≤
          ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_pos)
      have h3 : 1 / (2 * Real.sqrt (2 * N)) ≤ 1 / Real.sqrt (2 * N) := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]; linarith
      linarith
    have hsmall : 1 / Real.sqrt (2 * N) < η := by
      have h1 : 4 / η ^ 2 ≤ 2 * N := by
        have : 4 / η ^ 2 = 2 * (2 / η ^ 2) := by ring
        linarith
      have h2 : 2 / η ≤ Real.sqrt (2 * N) := by
        calc 2 / η = Real.sqrt ((2 / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt (4 / η ^ 2) := by ring_nf
          _ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt h1
      rw [div_lt_iff₀ hsq_pos]
      have := (div_le_iff₀ hη).mp h2
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- For any η > 0, pick small ε, δ so (1 - 2ε)/√(1 + δ) > 1 - η/2 and (1 - 2ε)²/(1 + δ) > 1 - η/2
  have hchoose_param : ∀ η : ℝ, 0 < η →
      ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧
        1 - η / 2 < (1 - 2 * ε) / Real.sqrt (1 + δ) ∧
        1 - η / 2 < (1 - 2 * ε) ^ 2 / (1 + δ) := by
    intro η hη
    let α : ℝ := min (1 / 8) (η / 16)
    have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
    have hα_le1 : α ≤ 1 / 8 := min_le_left _ _
    have hα_le2 : α ≤ η / 16 := min_le_right _ _
    refine ⟨α, α, hα_pos, by linarith, hα_pos, by linarith, ?_, ?_⟩
    · have hsq_le : Real.sqrt (1 + α) ≤ 1 + α := by
        calc Real.sqrt (1 + α) ≤ Real.sqrt ((1 + α) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = 1 + α := Real.sqrt_sq (by linarith)
      have h1 : (1 - 2 * α) / (1 + α) ≤ (1 - 2 * α) / Real.sqrt (1 + α) :=
        div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by linarith)) hsq_le
      have h2 : 1 - η / 2 < (1 - 2 * α) / (1 + α) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      linarith
    · rw [lt_div_iff₀ (by linarith)]
      nlinarith
  -- Construct balanced, upper-excursion, and lower-excursion lower bounds from I.hLowerPlan
  have hregimes : ∀ ε δ : ℝ, 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 →
      ∃ N1 : ℝ, ∀ N : ℝ, N1 ≤ N →
        let k := satParamK ε δ N
        (k : ℝ) ≤ I.supDiam N ∧
        (k : ℝ) ^ 2 / 4 - 1 / 4 ≤ I.supVar N ∧
        (k : ℝ) - 2 ≤ I.supUpperExc N ∧
        (k : ℝ) - 2 ≤ I.supLowerExc N := by
    intro ε δ hε0 hε1 hδ0 hδ1
    obtain ⟨N0, hN0⟩ := I.hLowerPlan ε δ hε0 hε1 hδ0 hδ1
    -- Ensure satParamK ε δ N ≥ 10 and satParamK ε δ N ≤ N / 2 for large N
    have htend := satParamK_div_sqrt_tendsto ε δ hε0 hε1 hδ0 hδ1
    have hL_pos : 0 < (1 - 2 * ε) / Real.sqrt (1 + δ) :=
      div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    let c0 : ℝ := (1 - 2 * ε) / (2 * Real.sqrt (1 + δ))
    have hc0_pos : 0 < c0 := div_pos (by linarith) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htend) c0 hc0_pos
    let N1 : ℝ := max (max N0 N2) (max 100 ((20 / c0) ^ 2))
    refine ⟨N1, fun N hN => ?_⟩
    dsimp only
    have hN_N0 : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_N2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN_100 : 100 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_c0 : (20 / c0) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    set k := satParamK ε δ N
    have hsq2N_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by linarith)
    have hdist := hN2 N hN_N2
    rw [Real.dist_eq, abs_lt] at hdist
    have hk_ge_c0 : c0 * Real.sqrt (2 * N) < (k : ℝ) := by
      have h1 : c0 < (k : ℝ) / Real.sqrt (2 * N) := by
        have : (1 - 2 * ε) / Real.sqrt (1 + δ) - c0 = c0 := by dsimp only [c0]; ring
        linarith
      exact (lt_div_iff₀ hsq2N_pos).mp h1
    have hsq_ge : 20 / c0 ≤ Real.sqrt (2 * N) := by
      calc 20 / c0 = Real.sqrt ((20 / c0) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN_c0
        _ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (by linarith)
    have hk_ge10 : (10 : ℝ) < (k : ℝ) := by
      have : 20 ≤ c0 * Real.sqrt (2 * N) := (div_le_iff₀ hc0_pos).mp hsq_ge |> fun h => by linarith
      linarith
    have hk_le_sq : (k : ℝ) ≤ Real.sqrt (2 * N) := by
      have h1 : (k : ℝ) ≤ (satParamM δ N : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h2 : (satParamM δ N : ℝ) ≤ Real.sqrt (2 * N / (1 + δ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have h3 : Real.sqrt (2 * N / (1 + δ)) ≤ Real.sqrt (2 * N) :=
        Real.sqrt_le_sqrt (div_le_self (by linarith) (by linarith))
      linarith
    have hk_le_halfN : (k : ℝ) ≤ N / 2 := by
      have : Real.sqrt (2 * N) ≤ N / 2 := by
        calc Real.sqrt (2 * N) ≤ Real.sqrt ((N / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = N / 2 := Real.sqrt_sq (by linarith)
      linarith
    -- 1. Balanced choice: ℓ_bal = ⌊N - k/2 + 1/2⌋
    let ℓ_bal : ℕ := Nat.floor (N - (k : ℝ) / 2 + 1 / 2)
    have hbal_nonneg : 0 ≤ N - (k : ℝ) / 2 + 1 / 2 := by linarith
    have hbal_le : (ℓ_bal : ℝ) ≤ N - (k : ℝ) / 2 + 1 / 2 := Nat.floor_le hbal_nonneg
    have hbal_gt : N - (k : ℝ) / 2 - 1 / 2 < (ℓ_bal : ℝ) := by
      have := Nat.lt_floor_add_one (N - (k : ℝ) / 2 + 1 / 2)
      linarith
    have hbal_abs : |(ℓ_bal : ℝ) - (N - (k : ℝ) / 2)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hbal_in := hN0 N hN_N0 ℓ_bal (by linarith) (by rw [Nat.cast_add]; linarith)
      (Or.inl hbal_abs)
    have hvar_bal : (k : ℝ) ^ 2 / 4 - 1 / 4 ≤ I.supVar N := by
      set θ : ℝ := (N - (ℓ_bal : ℝ)) / (k : ℝ)
      have hθ_abs : |θ - 1 / 2| ≤ 1 / (2 * (k : ℝ)) := by
        have h1 : θ - 1 / 2 = (N - (k : ℝ) / 2 - (ℓ_bal : ℝ)) / (k : ℝ) := by
          dsimp only [θ]; field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
        rw [h1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ)), abs_sub_comm]
        calc |(ℓ_bal : ℝ) - (N - (k : ℝ) / 2)| / (k : ℝ) ≤ (1 / 2) / (k : ℝ) :=
              div_le_div_of_nonneg_right hbal_abs (by linarith)
          _ = 1 / (2 * (k : ℝ)) := by ring
      have hθ_sq : (θ - 1 / 2) ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
        calc (θ - 1 / 2) ^ 2 = |θ - 1 / 2| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / (2 * (k : ℝ))) ^ 2 := by nlinarith [abs_nonneg (θ - 1 / 2)]
          _ = 1 / (4 * (k : ℝ) ^ 2) := by ring
      have hquad : θ * (1 - θ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 / 4 - (θ - 1 / 2) ^ 2 * (k : ℝ) ^ 2 := by
        ring
      have hprod : (θ - 1 / 2) ^ 2 * (k : ℝ) ^ 2 ≤ 1 / 4 := by
        calc (θ - 1 / 2) ^ 2 * (k : ℝ) ^ 2 ≤ (1 / (4 * (k : ℝ) ^ 2)) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hθ_sq (sq_nonneg _)
          _ = 1 / 4 := by field_simp [show (k : ℝ) ≠ 0 by linarith]
      linarith [hbal_in.2.1]
    -- 2. Upper excursion choice: ℓ_up = ⌊N⌋ - 1
    have hflN_ge : 1 ≤ Nat.floor N := Nat.le_floor (by norm_num; linarith)
    let ℓ_up : ℕ := Nat.floor N - 1
    have hup_cast : (ℓ_up : ℝ) = (Nat.floor N : ℝ) - 1 := by
      rw [Nat.cast_sub hflN_ge, Nat.cast_one]
    have hflN_le : (Nat.floor N : ℝ) ≤ N := Nat.floor_le (by linarith)
    have hflN_gt : N - 1 < (Nat.floor N : ℝ) := by linarith [Nat.lt_floor_add_one N]
    have hup_in := hN0 N hN_N0 ℓ_up (by linarith) (by rw [Nat.cast_add]; linarith)
      (Or.inr (Or.inl hup_cast))
    have hup_bound : (k : ℝ) - 2 ≤ I.supUpperExc N := by
      have := hup_in.2.2.1
      rw [Nat.cast_add] at this
      linarith
    -- 3. Lower excursion choice: ℓ_lo = ⌈N⌉ + 1 - k
    have hceil_le : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil N
    have hceil_lt : (Nat.ceil N : ℝ) < N + 1 := Nat.ceil_lt_add_one (by linarith)
    have hk_le_ceil : k ≤ Nat.ceil N + 1 := by
      have : (k : ℝ) ≤ (Nat.ceil N : ℝ) + 1 := by linarith
      exact_mod_cast this
    let ℓ_lo : ℕ := Nat.ceil N + 1 - k
    have hlo_add : ℓ_lo + k = Nat.ceil N + 1 := Nat.sub_add_cancel hk_le_ceil
    have hlo_cast : ((ℓ_lo + k : ℕ) : ℝ) = (Nat.ceil N : ℝ) + 1 := by
      rw [hlo_add]; push_cast; rfl
    have hlo_val : (ℓ_lo : ℝ) = (Nat.ceil N : ℝ) + 1 - (k : ℝ) := by
      have : (ℓ_lo : ℝ) + (k : ℝ) = (Nat.ceil N : ℝ) + 1 := by
        rw [← Nat.cast_add]; exact hlo_cast
      linarith
    have hlo_in := hN0 N hN_N0 ℓ_lo (by linarith) (by rw [hlo_cast]; linarith)
      (Or.inr (Or.inr hlo_cast))
    have hlo_bound : (k : ℝ) - 2 ≤ I.supLowerExc N := by
      have := hlo_in.2.2.2
      linarith
    exact ⟨hbal_in.1, hvar_bal, hup_bound, hlo_bound⟩
  -- Helper: squeeze any f with upper bound ≤ (1 + √(8N-7))/2 and lower bound ≥ k - c
  have hsqueeze_sqrt :
      ∀ (f : ℝ → ℝ) (c : ℝ),
        (∀ N : ℝ, 1 < N → f N ≤ (1 + Real.sqrt (8 * N - 7)) / 2) →
        (∀ ε δ : ℝ, 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 →
          ∃ N1 : ℝ, ∀ N : ℝ, N1 ≤ N → (satParamK ε δ N : ℝ) - c ≤ f N) →
        Filter.Tendsto (fun N : ℝ => f N / Real.sqrt (2 * N)) Filter.atTop (nhds 1) := by
    intro f c hup hlo
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨ε, δ, hε0, hε1, hδ0, hδ1, hlim_gt, _⟩ := hchoose_param η hη
    obtain ⟨N1, hN1⟩ := hlo ε δ hε0 hε1 hδ0 hδ1
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hup_ratio) η hη
    obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp (satParamK_div_sqrt_tendsto ε δ hε0 hε1 hδ0 hδ1))
      (η / 4) (by linarith)
    let N4 : ℝ := max (max 2 (max N1 N2)) (max N3 (((4 * (|c| + 1)) / η) ^ 2))
    refine ⟨N4, fun N hN => ?_⟩
    have hN2' : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_N1 : N1 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hN_N2 : N2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hN_N3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_c : ((4 * (|c| + 1)) / η) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hsq_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by linarith)
    have hhi1 := hup N (by linarith)
    have hhi2 := hN2 N hN_N2
    rw [Real.dist_eq, abs_lt] at hhi2
    have hhi : f N / Real.sqrt (2 * N) - 1 < η := by
      have : f N / Real.sqrt (2 * N) ≤ ((1 + Real.sqrt (8 * N - 7)) / 2) / Real.sqrt (2 * N) :=
        div_le_div_of_nonneg_right hhi1 (le_of_lt hsq_pos)
      linarith [hhi2.2]
    have hlo1 := hN1 N hN_N1
    have hlo2 := hN3 N hN_N3
    rw [Real.dist_eq, abs_lt] at hlo2
    have hc_small : |c| / Real.sqrt (2 * N) < η / 4 := by
      have hsq_ge : 4 * (|c| + 1) / η ≤ Real.sqrt (2 * N) := by
        calc 4 * (|c| + 1) / η = Real.sqrt ((4 * (|c| + 1) / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN_c
          _ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (by linarith)
      rw [div_lt_iff₀ hsq_pos]
      have := (div_le_iff₀ hη).mp hsq_ge
      nlinarith [abs_nonneg c]
    have hlo' : -η < f N / Real.sqrt (2 * N) - 1 := by
      have hdiv : ((satParamK ε δ N : ℝ) - c) / Real.sqrt (2 * N) ≤ f N / Real.sqrt (2 * N) :=
        div_le_div_of_nonneg_right hlo1 (le_of_lt hsq_pos)
      rw [sub_div] at hdiv
      have hc_le : c / Real.sqrt (2 * N) ≤ |c| / Real.sqrt (2 * N) :=
        div_le_div_of_nonneg_right (le_abs_self c) (le_of_lt hsq_pos)
      linarith [hlo2.1]
    rw [Real.dist_eq, abs_lt]
    exact ⟨hlo', hhi⟩
  -- Variance squeeze
  have hvar_tendsto : Filter.Tendsto (fun N : ℝ => I.supVar N / (N / 2)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨ε, δ, hε0, hε1, hδ0, hδ1, _, hsq_gt⟩ := hchoose_param η hη
    obtain ⟨N1, hN1⟩ := hregimes ε δ hε0 hε1 hδ0 hδ1
    -- (k / √(2N))² → (1 - 2ε)² / (1 + δ)
    have hksq_tend :
        Filter.Tendsto (fun N : ℝ => ((satParamK ε δ N : ℝ) / Real.sqrt (2 * N)) ^ 2)
          Filter.atTop (nhds ((1 - 2 * ε) ^ 2 / (1 + δ))) := by
      have h1 := (satParamK_div_sqrt_tendsto ε δ hε0 hε1 hδ0 hδ1).pow 2
      have h2 : ((1 - 2 * ε) / Real.sqrt (1 + δ)) ^ 2 = (1 - 2 * ε) ^ 2 / (1 + δ) := by
        rw [div_pow, Real.sq_sqrt (by linarith)]
      rwa [h2] at h1
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hksq_tend) (η / 4) (by linarith)
    let N3 : ℝ := max (max 2 N1) (max N2 (4 / η))
    refine ⟨N3, fun N hN => ?_⟩
    have hN2' : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_N1 : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN_N2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_η : 4 / η ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hhi1 : I.supVar N ≤ N / 2 - 7 / 16 := (I.hUpperBounds N (by linarith)).2.2.2
    have hhi : I.supVar N / (N / 2) - 1 < η := by
      have : I.supVar N / (N / 2) ≤ (N / 2 - 7 / 16) / (N / 2) :=
        div_le_div_of_nonneg_right hhi1 (by linarith)
      have h1 : (N / 2 - 7 / 16) / (N / 2) = 1 - 7 / (8 * N) := by
        field_simp [show N ≠ 0 by linarith]; ring
      have hpos : 0 < 7 / (8 * N) := by positivity
      linarith
    have hlo1 : (satParamK ε δ N : ℝ) ^ 2 / 4 - 1 / 4 ≤ I.supVar N := (hN1 N hN_N1).2.1
    have hlo2 := hN2 N hN_N2
    rw [Real.dist_eq, abs_lt] at hlo2
    have hident : ((satParamK ε δ N : ℝ) ^ 2 / 4) / (N / 2) =
        ((satParamK ε δ N : ℝ) / Real.sqrt (2 * N)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      field_simp [show N ≠ 0 by linarith]
      ring
    have hsmall : (1 / 4 : ℝ) / (N / 2) < η / 4 := by
      have : (1 / 4 : ℝ) / (N / 2) = 1 / (2 * N) := by field_simp [show N ≠ 0 by linarith]; ring
      rw [this, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * N)]
      have := (div_le_iff₀ hη).mp hN_η
      linarith
    have hlo : -η < I.supVar N / (N / 2) - 1 := by
      have hdiv : ((satParamK ε δ N : ℝ) ^ 2 / 4 - 1 / 4) / (N / 2) ≤ I.supVar N / (N / 2) :=
        div_le_div_of_nonneg_right hlo1 (by linarith)
      rw [sub_div, hident] at hdiv
      linarith [hlo2.1]
    rw [Real.dist_eq, abs_lt]
    exact ⟨hlo, hhi⟩
  refine ⟨?_, ?_, ?_, hvar_tendsto⟩
  · exact hsqueeze_sqrt I.supDiam 0 (fun N hN => (I.hUpperBounds N hN).1)
      (fun ε δ hε0 hε1 hδ0 hδ1 => by
        obtain ⟨N1, hN1⟩ := hregimes ε δ hε0 hε1 hδ0 hδ1
        exact ⟨N1, fun N hN => by simpa using (hN1 N hN).1⟩)
  · exact hsqueeze_sqrt I.supUpperExc 2 (fun N hN => (I.hUpperBounds N hN).2.1)
      (fun ε δ hε0 hε1 hδ0 hδ1 => by
        obtain ⟨N1, hN1⟩ := hregimes ε δ hε0 hε1 hδ0 hδ1
        exact ⟨N1, fun N hN => (hN1 N hN).2.2.1⟩)
  · exact hsqueeze_sqrt I.supLowerExc 2 (fun N hN => (I.hUpperBounds N hN).2.2.1)
      (fun ε δ hε0 hε1 hδ0 hδ1 => by
        obtain ⟨N1, hN1⟩ := hregimes ε δ hε0 hε1 hδ0 hδ1
        exact ⟨N1, fun N hN => (hN1 N hN).2.2.2⟩)

/-- Theorem 3 (conditional on `MacroJumpInput`): derives `k(N)/√(2N) → 1` and
`(k(N) - 1)/√(2N) → 1` from vanishing schedules `ε, δ → 0` and proves unique
minimizers `{ℓ, u}`, strict chord skipping, and `E(n) < E(n - 1)` for `1 ≤ n ≤ 2N`. -/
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
      (fun N : ℕ => ((I.k N - 1 : ℕ) : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 1) := by
  -- 1. Energy criterion for every N ≥ I.N0
  have henergy : ∀ N ≥ I.N0,
      let ℓ := N - I.k N / 2
      let u := N + I.k N / 2
      let μL := (I.E N u - I.E N ℓ) / ((u - ℓ : ℕ) : ℝ)
      I.E N ℓ - μL * (ℓ : ℝ) = I.E N u - μL * (u : ℝ) ∧
      (∀ n : ℕ, n ≠ ℓ → n ≠ u → I.E N ℓ - μL * (ℓ : ℝ) < I.E N n - μL * (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → I.E N n < I.E N (n - 1)) := by
    intro N hN
    dsimp only
    obtain ⟨hk_eq, hk2, hk2N⟩ := I.hK_def N hN
    have hk_even : 2 ∣ I.k N := by
      rw [hk_eq]
      exact Nat.dvd_sub (Nat.dvd_mul_right 2 _) (Nat.dvd_mul_right 2 _)
    have hk_half : 2 * (I.k N / 2) = I.k N := Nat.mul_div_cancel' hk_even
    set ℓ : ℕ := N - I.k N / 2
    set u : ℕ := N + I.k N / 2
    have hℓ_le_N : I.k N / 2 ≤ N := by omega
    have hu_sub_ℓ : u - ℓ = I.k N := by omega
    have hℓ_lt_u : ℓ < u := by omega
    have hu_le_2N : u ≤ 2 * N := by omega
    set eL : ℝ := -(1 / 2 : ℝ) - (I.L N) ^ (-(4 / 5 : ℝ))
    set μL : ℝ := (I.E N u - I.E N ℓ) / ((u - ℓ : ℕ) : ℝ)
    have hL_pos : 0 < I.L N := I.hL_pos N hN
    have hk_pos : (0 : ℝ) < (I.k N : ℝ) := by exact_mod_cast (show 0 < I.k N by omega)
    have huℓ_R : ((u - ℓ : ℕ) : ℝ) = (I.k N : ℝ) := by exact_mod_cast hu_sub_ℓ
    have htie : I.E N ℓ - μL * (ℓ : ℝ) = I.E N u - μL * (u : ℝ) := by
      dsimp only [μL]
      have hcast : ((u - ℓ : ℕ) : ℝ) = (u : ℝ) - (ℓ : ℝ) := Nat.cast_sub (le_of_lt hℓ_lt_u)
      have hne : (u : ℝ) - (ℓ : ℝ) ≠ 0 := by rw [← hcast, huℓ_R]; exact ne_of_gt hk_pos
      rw [hcast]
      field_simp [hne]
      ring
    have hU := I.hU_tie N hN
    have hEℓ : -(I.err N / I.L N) ≤ I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N ∧
        I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N ≤ I.err N / I.L N := by
      have h := abs_le.mp (I.hGoodExpansion N hN ℓ (by omega))
      rw [hU.1] at h; exact h
    have hEu : -(I.err N / I.L N) ≤ I.E N u - (u : ℝ) * eL - I.mStar N / I.L N ∧
        I.E N u - (u : ℝ) * eL - I.mStar N / I.L N ≤ I.err N / I.L N := by
      have h := abs_le.mp (I.hGoodExpansion N hN u hu_le_2N)
      rw [hU.2.1] at h; exact h
    have hμ_bound : |μL - eL| ≤ 2 * I.err N / ((I.k N : ℝ) * I.L N) := by
      dsimp only [μL]
      rw [huℓ_R, abs_le]
      have hcast_diff : (u : ℝ) - (ℓ : ℝ) = (I.k N : ℝ) := by
        rw [← Nat.cast_sub (le_of_lt hℓ_lt_u), huℓ_R]
      have hid : (I.E N u - I.E N ℓ) / (I.k N : ℝ) - eL =
          ((I.E N u - (u : ℝ) * eL - I.mStar N / I.L N) -
           (I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N)) / (I.k N : ℝ) := by
        field_simp [ne_of_gt hk_pos]
        rw [← hcast_diff]
        ring
      rw [hid]
      have hdiv_eq : (2 * (I.err N / I.L N)) / (I.k N : ℝ) = 2 * I.err N / ((I.k N : ℝ) * I.L N) := by
        ring
      constructor
      · have h1 : -(2 * (I.err N / I.L N)) / (I.k N : ℝ) ≤
            ((I.E N u - (u : ℝ) * eL - I.mStar N / I.L N) -
             (I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N)) / (I.k N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
        rw [neg_div] at h1
        linarith
      · have h1 :
            ((I.E N u - (u : ℝ) * eL - I.mStar N / I.L N) -
             (I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N)) / (I.k N : ℝ) ≤
            (2 * (I.err N / I.L N)) / (I.k N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
        linarith
    have hM := I.hMargins N hN
    have hmin : ∀ n : ℕ, n ≠ ℓ → n ≠ u → I.E N ℓ - μL * (ℓ : ℝ) < I.E N n - μL * (n : ℝ) := by
      intro n hnℓ hnu
      by_cases hn2N : n ≤ 2 * N
      · have hEn : -(I.err N / I.L N) ≤ I.E N n - (n : ℝ) * eL - I.U N n / I.L N ∧
            I.E N n - (n : ℝ) * eL - I.U N n / I.L N ≤ I.err N / I.L N :=
          abs_le.mp (I.hGoodExpansion N hN n hn2N)
        have hUn : I.mStar N + I.gap N ≤ I.U N n := hU.2.2.1 n hn2N hnℓ hnu
        have hdiff_nℓ : |(n : ℝ) - (ℓ : ℝ)| ≤ (2 * N : ℝ) := by
          have hnR : (n : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast hn2N
          have hℓR : (ℓ : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast (show ℓ ≤ 2 * N by omega)
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ℓ]
        have hshift : |((n : ℝ) - (ℓ : ℝ)) * (μL - eL)| ≤
            (2 * N : ℝ) * (2 * I.err N / ((I.k N : ℝ) * I.L N)) := by
          rw [abs_mul]
          exact mul_le_mul hdiff_nℓ hμ_bound (abs_nonneg _) (by positivity)
        have hshift_hi := (abs_le.mp hshift).2
        have hdecomp : (I.E N n - μL * (n : ℝ)) - (I.E N ℓ - μL * (ℓ : ℝ)) =
            (I.E N n - (n : ℝ) * eL - I.U N n / I.L N) -
            (I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N) +
            (I.U N n - I.mStar N) / I.L N -
            ((n : ℝ) - (ℓ : ℝ)) * (μL - eL) := by ring
        have hgap_div : I.gap N / I.L N ≤ (I.U N n - I.mStar N) / I.L N :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
        have hpos_m :
            0 < (I.gap N - 2 * I.err N * (1 + (2 * N : ℝ) / (I.k N : ℝ))) / I.L N :=
          div_pos (by linarith [hM.1]) hL_pos
        have halg :
            (I.gap N - 2 * I.err N * (1 + (2 * N : ℝ) / (I.k N : ℝ))) / I.L N =
              I.gap N / I.L N - 2 * (I.err N / I.L N) -
                (2 * N : ℝ) * (2 * I.err N / ((I.k N : ℝ) * I.L N)) := by
          field_simp [ne_of_gt hL_pos, ne_of_gt hk_pos]; ring
        linarith
      · have hn_gt : 2 * N < n := by omega
        have hbad := I.hBadExclusion N hN μL hμ_bound n hn_gt
        have hℓR : (ℓ : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast (show ℓ ≤ 2 * N by omega)
        have hshift : -(ℓ : ℝ) * (μL - eL) ≤
            (2 * N : ℝ) * (2 * I.err N / ((I.k N : ℝ) * I.L N)) := by
          have h1 : |(ℓ : ℝ) * (μL - eL)| ≤ (2 * N : ℝ) * (2 * I.err N / ((I.k N : ℝ) * I.L N)) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
            exact mul_le_mul hℓR hμ_bound (abs_nonneg _) (by positivity)
          linarith [(abs_le.mp h1).1]
        have htie_up : I.E N ℓ - μL * (ℓ : ℝ) ≤
            (I.mStar N + I.err N + (2 * N : ℝ) * (2 * I.err N / (I.k N : ℝ))) / I.L N := by
          have h1 : I.E N ℓ - μL * (ℓ : ℝ) =
              (I.E N ℓ - (ℓ : ℝ) * eL - I.mStar N / I.L N) +
              I.mStar N / I.L N - (ℓ : ℝ) * (μL - eL) := by ring
          have h2 : (I.mStar N + I.err N + (2 * N : ℝ) * (2 * I.err N / (I.k N : ℝ))) / I.L N =
              I.mStar N / I.L N + I.err N / I.L N +
              (2 * N : ℝ) * (2 * I.err N / ((I.k N : ℝ) * I.L N)) := by
            field_simp [ne_of_gt hL_pos, ne_of_gt hk_pos]
          linarith
        have hbad_gt : (I.mStar N + I.err N + (2 * N : ℝ) * (2 * I.err N / (I.k N : ℝ))) / I.L N <
            I.badFloor N / I.L N :=
          div_lt_div_of_pos_right hM.2.1 hL_pos
        linarith
    have hdec : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → I.E N n < I.E N (n - 1) := by
      intro n hn1 hn2N
      have hEn : -(I.err N / I.L N) ≤ I.E N n - (n : ℝ) * eL - I.U N n / I.L N ∧
          I.E N n - (n : ℝ) * eL - I.U N n / I.L N ≤ I.err N / I.L N :=
        abs_le.mp (I.hGoodExpansion N hN n hn2N)
      have hEn1 : -(I.err N / I.L N) ≤ I.E N (n - 1) - ((n - 1 : ℕ) : ℝ) * eL - I.U N (n - 1) / I.L N ∧
          I.E N (n - 1) - ((n - 1 : ℕ) : ℝ) * eL - I.U N (n - 1) / I.L N ≤ I.err N / I.L N :=
        abs_le.mp (I.hGoodExpansion N hN (n - 1) (by omega))
      have hUn := hU.2.2.2 n hn2N
      have hUn1 := hU.2.2.2 (n - 1) (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [hcast] at hEn1
      have hdiffU : I.U N n / I.L N - I.U N (n - 1) / I.L N ≤ (-I.mStar N) / I.L N := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
      have h1 : I.E N n - I.E N (n - 1) ≤ eL + (-I.mStar N + 2 * I.err N) / I.L N := by
        have halg : (-I.mStar N + 2 * I.err N) / I.L N = (-I.mStar N) / I.L N + 2 * (I.err N / I.L N) := by
          ring
        linarith
      have hneg : eL + (-I.mStar N + 2 * I.err N) / I.L N < 0 := by
        dsimp only [eL]; linarith [hM.2.2]
      linarith
    exact ⟨htie, hmin, hdec⟩
  -- 2. Derive k(N)/√(2N) → 1 from ε(N), δ(N) → 0 and hK_def
  have hk_tendsto :
      Filter.Tendsto (fun N : ℕ => (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let α : ℝ := min (1 / 8) (η / 16)
    have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
    have hα_le1 : α ≤ 1 / 8 := min_le_left _ _
    have hα_le2 : α ≤ η / 16 := min_le_right _ _
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp I.hε_tendsto) α hα_pos
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp I.hδ_tendsto) α hα_pos
    let N3 : ℕ := max (max I.N0 (max N1 N2)) (max 100 (Nat.ceil ((8 / η) ^ 2)))
    refine ⟨N3, fun N hN => ?_⟩
    have hN0 : I.N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hNN1 : N1 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hNN2 : N2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hN100 : 100 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNη : (8 / η) ^ 2 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hεb := I.hε_bounds N hN0
    have hδb := I.hδ_bounds N hN0
    have hε_lt : I.ε N < α := by
      have := hN1 N hNN1
      rw [Real.dist_eq, sub_zero, abs_of_pos hεb.1] at this; exact this
    have hδ_lt : I.δ N < α := by
      have := hN2 N hNN2
      rw [Real.dist_eq, sub_zero, abs_of_pos hδb.1] at this; exact this
    obtain ⟨hk_eq, hk2, _⟩ := I.hK_def N hN0
    set M : ℕ := 2 * Nat.floor (Real.sqrt (2 * (N : ℝ) / (1 + I.δ N)) / 2)
    set c : ℕ := Nat.ceil (I.ε N * (M : ℝ))
    have h2c_le : 2 * c ≤ M := by omega
    have hk_cast : (I.k N : ℝ) = (M : ℝ) - 2 * (c : ℝ) := by
      rw [hk_eq, Nat.cast_sub h2c_le]; push_cast; rfl
    set X : ℝ := Real.sqrt (2 * (N : ℝ) / (1 + I.δ N))
    have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hM_le : (M : ℝ) ≤ X := by
      dsimp only [M]; push_cast
      have hfl : (Nat.floor (X / 2) : ℝ) ≤ X / 2 := Nat.floor_le (by positivity)
      linarith
    have hM_gt : X - 2 < (M : ℝ) := by
      dsimp only [M]; push_cast
      have := Nat.lt_floor_add_one (X / 2)
      linarith
    have hc_ge : I.ε N * (M : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
    have hc_lt : (c : ℝ) < I.ε N * (M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hεb.1) (Nat.cast_nonneg M))
    have hX_le : X ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_self (by linarith) (by linarith))
    have hhi : (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ)) - 1 < η := by
      have h1 : (I.k N : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
        rw [hk_cast]; linarith [Nat.cast_nonneg (α := ℝ) c]
      have h2 : (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ)) ≤ 1 :=
        (div_le_one hsq2N_pos).mpr h1
      linarith
    have hlo : -η < (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ)) - 1 := by
      have hk_lo : (1 - 2 * α) * X - 4 ≤ (I.k N : ℝ) := by
        rw [hk_cast]
        have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      have hX_eq : X = Real.sqrt (2 * (N : ℝ)) / Real.sqrt (1 + I.δ N) :=
        Real.sqrt_div (by linarith) _
      have hsq_le : Real.sqrt (1 + I.δ N) ≤ 1 + α := by
        calc Real.sqrt (1 + I.δ N) ≤ Real.sqrt ((1 + α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 1 + α := Real.sqrt_sq (by linarith)
      have hratio_ge : (1 - 2 * α) / (1 + α) ≤ (1 - 2 * α) * X / Real.sqrt (2 * (N : ℝ)) := by
        have h1 : (1 - 2 * α) * X / Real.sqrt (2 * (N : ℝ)) =
            (1 - 2 * α) / Real.sqrt (1 + I.δ N) := by
          rw [hX_eq]; field_simp [ne_of_gt hsq2N_pos, ne_of_gt (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 + I.δ N))]
        rw [h1]
        exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by linarith)) hsq_le
      have hα_good : 1 - η / 2 < (1 - 2 * α) / (1 + α) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      have h4_small : 4 / Real.sqrt (2 * (N : ℝ)) ≤ η / 2 := by
        have hsq_ge : 8 / η ≤ Real.sqrt (2 * (N : ℝ)) := by
          calc 8 / η = Real.sqrt ((8 / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNη
            _ ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        rw [div_le_iff₀ hsq2N_pos]
        have := (div_le_iff₀ hη).mp hsq_ge
        linarith
      have hdiv : ((1 - 2 * α) * X - 4) / Real.sqrt (2 * (N : ℝ)) ≤
          (I.k N : ℝ) / Real.sqrt (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hk_lo (le_of_lt hsq2N_pos)
      rw [sub_div] at hdiv
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨hlo, hhi⟩
  -- 3. Derive (k(N) - 1)/√(2N) → 1
  have hk1_tendsto :
      Filter.Tendsto (fun N : ℕ => ((I.k N - 1 : ℕ) : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 1) := by
    have hinv_zero : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
      have h2N : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h2N)
    have hsub := hk_tendsto.sub hinv_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop I.N0] with N hN
    have hk1 : 1 ≤ I.k N := by have := (I.hK_def N hN).2.1; omega
    rw [Nat.cast_sub hk1, Nat.cast_one, sub_div]
  exact ⟨henergy, hk_tendsto, hk1_tendsto⟩

/-- Theorem 4 (conditional on `TwelveProtonQuantumInput`). -/
theorem thm_4_twelve_proton_certificate (I : TwelveProtonQuantumInput) :
    let μStar := (I.E 4 - I.E 2) / 2
    I.E 3 - (I.E 2 + I.E 4) / 2 > 16 / (1000 * I.L) ∧
    I.E 2 - μStar * 2 = I.E 4 - μStar * 4 ∧
    (∀ n : ℕ, n ≠ 2 → n ≠ 4 → I.E 2 - μStar * 2 < I.E n - μStar * (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 6 → I.E n < I.E (n - 1)) := by
  have h := twelve_proton_sector_and_gap_certificate I.L I.hL I.E
    I.hGoodUpper I.hGoodLower I.hBadExclusion
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end CoulombFluctuations.Proofs
