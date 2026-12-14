/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import CoulombFluctuations.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2 Proofs: Strict Finite Fluctuation Bound and Exclusion of Triangular Pairs

Proves `collinear_sign_sum_contradiction`, `hyperplane_sweep_to_collinear_cancel`,
`strict_bound_and_triangular_exclusion`, and `sharp_variance_bounds_and_attainment`
unconditionally in pure Mathlib.
-/

@[expose] public section

namespace CoulombFluctuations.Proofs

/-! ### Helper Lemmas for Collinear Reciprocal Contradiction -/

private lemma sign_sq_one {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma sign_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma alternating_decreasing_pos :
    ∀ (n : ℕ) (g : ℕ → ℝ),
      1 ≤ n →
      (∀ k < n, 0 < g k) →
      (∀ k, k + 1 < n → g (k + 1) < g k) →
      0 < ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * g k
  | 0, _, hn, _, _ => by omega
  | 1, g, _, hpos, _ => by
      simpa using hpos 0 (by omega)
  | 2, g, _, _, hdec => by
      have h01 := hdec 0 (by omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_mul, pow_one, neg_mul]
      linarith
  | n + 3, g, _, hpos, hdec => by
      have h01 : g 1 < g 0 := hdec 0 (by omega)
      have htail :
          0 < ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * g (k + 2) :=
        alternating_decreasing_pos (n + 1) (fun k => g (k + 2)) (by omega)
          (fun k hk => hpos (k + 2) (by omega))
          (fun k hk => hdec (k + 2) (by omega))
      have hsplit :
          ∑ k ∈ Finset.range (n + 3), (-1 : ℝ) ^ k * g k =
            (g 0 - g 1) + ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * g (k + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hshift :
            ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (k + 1 + 1) * g (k + 1 + 1) =
              ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * g (k + 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
            rw [pow_succ, pow_succ]
            ring
          rw [hpow]
        rw [hshift]
        simp only [pow_zero, one_mul]
        ring
      linarith

/-- No configuration of `r ≥ 2` distinct real points with `±1` signs satisfies
all `r` collinear reciprocal cancellation equations. -/
theorem collinear_sign_sum_contradiction
    {r : ℕ} (hr : 2 ≤ r) (t s : Fin r → ℝ)
    (ht : Function.Injective t) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hcancel : ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, s j / (t j - t i) = 0) :
    False := by
  let σ : Equiv.Perm (Fin r) := Tuple.sort t
  let t' : Fin r → ℝ := t ∘ σ
  let s' : Fin r → ℝ := s ∘ σ
  have ht'_mono : Monotone t' := Tuple.monotone_sort t
  have ht'_inj : Function.Injective t' := ht.comp σ.injective
  have ht'_strict : StrictMono t' := ht'_mono.strictMono_of_injective ht'_inj
  have hs' : ∀ i, s' i = 1 ∨ s' i = -1 := fun i => hs (σ i)
  have hcancel' : ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, s' j / (t' j - t' i) = 0 := by
    intro i
    have h1 := hcancel (σ i)
    have h2 :
        ∑ j ∈ Finset.univ.erase i, s' j / (t' j - t' i) =
          ∑ k ∈ Finset.univ.erase (σ i), s k / (t k - t (σ i)) := by
      refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h => hj (σ.injective h)
      · intro j₁ _ j₂ _ h
        exact σ.injective h
      · intro k hk
        refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        intro h
        exact hk (by simpa using congrArg σ h)
      · intro j _
        rfl
    rw [h2, h1]
  -- Define R(x) = ∑ j, s' j / (x - t' j) and prove R(x)^2 = ∑ j, 1 / (x - t' j)^2
  let R : ℝ → ℝ := fun x => ∑ j : Fin r, s' j / (x - t' j)
  have hR_sq : ∀ x : ℝ, (∀ j, x ≠ t' j) → R x ^ 2 = ∑ j : Fin r, 1 / (x - t' j) ^ 2 := by
    intro x hx
    have hsub : ∀ j, x - t' j ≠ 0 := fun j => sub_ne_zero.mpr (hx j)
    have hexp :
        R x ^ 2 =
          ∑ j : Fin r, (1 / (x - t' j) ^ 2 +
            ∑ k ∈ Finset.univ.erase j,
              (s' j * s' k) / ((x - t' j) * (x - t' k))) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · have hsj := sign_sq_one (hs' j)
        field_simp [hsub j]
        nlinarith [hsj]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_mul_div_comm]
    rw [hexp, Finset.sum_add_distrib]
    suffices hoff :
        ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' j * s' k) / ((x - t' j) * (x - t' k)) = 0 by
      linarith
    have hpf :
        ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' j * s' k) / ((x - t' j) * (x - t' k)) =
        (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' k / (x - t' k)) * (s' j / (t' k - t' j))) -
        (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' j / (x - t' j)) * (s' k / (t' k - t' j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have htkj : t' k - t' j ≠ 0 := sub_ne_zero.mpr fun h => hkj (ht'_inj h)
      field_simp [hsub j, hsub k, htkj]
      ring
    rw [hpf]
    have hsum2 :
        ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' j / (x - t' j)) * (s' k / (t' k - t' j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hcancel' j, mul_zero]
    have hsum1 :
        ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
          (s' k / (x - t' k)) * (s' j / (t' k - t' j)) = 0 := by
      have hswap :
          ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
            (s' k / (x - t' k)) * (s' j / (t' k - t' j)) =
          ∑ k : Fin r, ∑ j ∈ Finset.univ.erase k,
            (s' k / (x - t' k)) * (s' j / (t' k - t' j)) := by
        let f : Fin r → Fin r → ℝ := fun j k =>
          if k = j then 0 else (s' k / (x - t' k)) * (s' j / (t' k - t' j))
        have hL :
            ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
              (s' k / (x - t' k)) * (s' j / (t' k - t' j)) =
            ∑ j : Fin r, ∑ k : Fin r, f j k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [f, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [(Finset.mem_erase.mp hk).1]
        have hR :
            ∑ k : Fin r, ∑ j ∈ Finset.univ.erase k,
              (s' k / (x - t' k)) * (s' j / (t' k - t' j)) =
            ∑ k : Fin r, ∑ j : Fin r, f j k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [f, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [Ne.symm (Finset.mem_erase.mp hj).1]
        rw [hL, hR, Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum]
      have hneg :
          ∑ j ∈ Finset.univ.erase k, s' j / (t' k - t' j) =
            -(∑ j ∈ Finset.univ.erase k, s' j / (t' j - t' k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : t' k - t' j = -(t' j - t' k) := by ring
        rw [this, div_neg]
      rw [hneg, hcancel' k, neg_zero, mul_zero]
    rw [hsum1, hsum2, sub_zero]
  have hR_ne : ∀ x : ℝ, (∀ j, x ≠ t' j) → R x ≠ 0 := by
    intro x hx h0
    have hsq := hR_sq x hx
    rw [h0, zero_pow (by norm_num)] at hsq
    have hpos : 0 < ∑ j : Fin r, 1 / (x - t' j) ^ 2 := by
      refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact div_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx j)))
    linarith
  -- Step 2: Consecutive signs must alternate via IVT on (t' i0, t' i1)
  have halt : ∀ (m : ℕ) (hm : m + 1 < r),
      s' ⟨m + 1, hm⟩ = - s' ⟨m, Nat.lt_of_succ_lt hm⟩ := by
    intro m hm
    let i0 : Fin r := ⟨m, Nat.lt_of_succ_lt hm⟩
    let i1 : Fin r := ⟨m + 1, hm⟩
    have hi01 : i0 < i1 := by show m < m + 1; omega
    have hgap : 0 < t' i1 - t' i0 := sub_pos.mpr (ht'_strict hi01)
    by_contra hne
    have hsame : s' i1 = s' i0 := by
      rcases hs' i0 with h0 | h0 <;> rcases hs' i1 with h1 | h1
      · rw [h0, h1]
      · exfalso; exact hne (by rw [h0, h1])
      · exfalso; exact hne (by rw [h0, h1]; norm_num)
      · rw [h0, h1]
    let c : ℝ := s' i0
    have hc_sq : c ^ 2 = 1 := sign_sq_one (hs' i0)
    -- Every x ∈ (t' i0, t' i1) avoids all poles t' j
    have havoid : ∀ x : ℝ, t' i0 < x → x < t' i1 → ∀ j : Fin r, x ≠ t' j := by
      intro x hx0 hx1 j hxj
      by_cases hj : j.1 ≤ m
      · have hle : j ≤ i0 := hj
        have : t' j ≤ t' i0 := ht'_mono hle
        linarith
      · have hge : i1 ≤ j := by show m + 1 ≤ j.1; omega
        have : t' i1 ≤ t' j := ht'_mono hge
        linarith
    -- Uniform bound on remaining poles j ∉ {i0, i1}
    let rem : Finset (Fin r) := (Finset.univ.erase i0).erase i1
    have hrem_gap : ∀ j ∈ rem, 0 < min |t' i0 - t' j| |t' i1 - t' j| := by
      intro j hj
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (fun h => hj0 (ht'_inj h.symm))))
        (abs_pos.mpr (sub_ne_zero.mpr (fun h => hj1 (ht'_inj h.symm))))
    let M : ℝ := ∑ j ∈ rem, 1 / min |t' i0 - t' j| |t' i1 - t' j|
    have hM_nonneg : 0 ≤ M :=
      Finset.sum_nonneg fun j hj => le_of_lt (div_pos one_pos (hrem_gap j hj))
    let f : ℝ → ℝ := fun x => c * R x
    have hf_decomp : ∀ x : ℝ, t' i0 < x → x < t' i1 →
        f x = 1 / (x - t' i0) - 1 / (t' i1 - x) +
          ∑ j ∈ rem, c * s' j / (x - t' j) := by
      intro x hx0 hx1
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨ne_of_gt hi01, Finset.mem_univ _⟩
      dsimp only [f, R]
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ hi1_mem]
      have hterm0 : c * (s' i0 / (x - t' i0)) = 1 / (x - t' i0) := by
        have : c * s' i0 = 1 := by dsimp only [c]; nlinarith [hc_sq]
        rw [← mul_div_assoc, this]
      have hterm1 : c * (s' i1 / (x - t' i1)) = -(1 / (t' i1 - x)) := by
        have : c * s' i1 = 1 := by rw [hsame]; dsimp only [c]; nlinarith [hc_sq]
        rw [← mul_div_assoc, this]
        have : x - t' i1 = -(t' i1 - x) := by ring
        rw [this, div_neg]
      have hrem_eq :
          ∑ j ∈ rem, c * (s' j / (x - t' j)) = ∑ j ∈ rem, c * s' j / (x - t' j) :=
        Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
      rw [hterm0, hterm1, hrem_eq]
      ring
    have hrem_bound : ∀ x : ℝ, t' i0 < x → x < t' i1 →
        |∑ j ∈ rem, c * s' j / (x - t' j)| ≤ M := by
      intro x hx0 hx1
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun j hj => ?_
      have hcs : |c * s' j| = 1 := by
        rw [abs_mul]
        rcases hs' i0 with h0 | h0 <;> rcases hs' j with h1 | h1 <;>
          simp [c, h0, h1]
      rw [abs_div, hcs]
      have hden : min |t' i0 - t' j| |t' i1 - t' j| ≤ |x - t' j| := by
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        by_cases hlt : j.1 < m
        · have htj : t' j < t' i0 := ht'_strict hlt
          have h1 : |t' i0 - t' j| = t' i0 - t' j := abs_of_pos (sub_pos.mpr htj)
          have h2 : |x - t' j| = x - t' j := abs_of_pos (by linarith)
          exact le_trans (min_le_left _ _) (by rw [h1, h2]; linarith)
        · have hgt : m + 1 < j.1 := by
            have hne0 : j.1 ≠ m := fun h => hj0 (Fin.ext h)
            have hne1 : j.1 ≠ m + 1 := fun h => hj1 (Fin.ext h)
            omega
          have htj : t' i1 < t' j := ht'_strict hgt
          have h1 : |t' i1 - t' j| = t' j - t' i1 := by
            rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr htj)
          have h2 : |x - t' j| = t' j - x := by
            rw [abs_sub_comm]; exact abs_of_pos (by linarith)
          exact le_trans (min_le_right _ _) (by rw [h1, h2]; linarith)
      exact div_le_div_of_nonneg_left zero_le_one (hrem_gap j hj) hden
    -- Pick ε > 0 small enough so f(t' i0 + ε) > 0 and f(t' i1 - ε) < 0
    let D : ℝ := 2 / (t' i1 - t' i0) + M + 1
    have hD_pos : 0 < D := by positivity
    let ε : ℝ := min ((t' i1 - t' i0) / 4) (1 / (2 * D))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_gap : ε ≤ (t' i1 - t' i0) / 4 := min_le_left _ _
    have hε_inv : 2 * D ≤ 1 / ε := by
      have h1 : ε ≤ 1 / (2 * D) := min_le_right _ _
      rw [le_div_iff₀ hε_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp h1
      linarith
    let a : ℝ := t' i0 + ε
    let b : ℝ := t' i1 - ε
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have ha0 : t' i0 < a := by dsimp only [a]; linarith
    have ha1 : a < t' i1 := by dsimp only [a]; linarith
    have hb0 : t' i0 < b := by dsimp only [b]; linarith
    have hb1 : b < t' i1 := by dsimp only [b]; linarith
    have hfa_pos : 0 < f a := by
      rw [hf_decomp a ha0 ha1]
      have hrem_a := (abs_le.mp (hrem_bound a ha0 ha1)).1
      have hden_a : (t' i1 - t' i0) / 2 ≤ t' i1 - a := by dsimp only [a]; linarith
      have hinv_a : 1 / (t' i1 - a) ≤ 2 / (t' i1 - t' i0) := by
        have := div_le_div_of_nonneg_left zero_le_one (by linarith : (0 : ℝ) < (t' i1 - t' i0) / 2) hden_a
        have heq : 1 / ((t' i1 - t' i0) / 2) = 2 / (t' i1 - t' i0) := by
          field_simp [ne_of_gt hgap]
        linarith
      have ha_sub : a - t' i0 = ε := by dsimp only [a]; ring
      rw [ha_sub]
      dsimp only [D] at hε_inv
      linarith
    have hfb_neg : f b < 0 := by
      rw [hf_decomp b hb0 hb1]
      have hrem_b := (abs_le.mp (hrem_bound b hb0 hb1)).2
      have hden_b : (t' i1 - t' i0) / 2 ≤ b - t' i0 := by dsimp only [b]; linarith
      have hinv_b : 1 / (b - t' i0) ≤ 2 / (t' i1 - t' i0) := by
        have := div_le_div_of_nonneg_left zero_le_one (by linarith : (0 : ℝ) < (t' i1 - t' i0) / 2) hden_b
        have heq : 1 / ((t' i1 - t' i0) / 2) = 2 / (t' i1 - t' i0) := by
          field_simp [ne_of_gt hgap]
        linarith
      have hb_sub : t' i1 - b = ε := by dsimp only [b]; ring
      rw [hb_sub]
      dsimp only [D] at hε_inv
      linarith
    have hf_cont : ContinuousOn f (Set.Icc a b) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine continuousOn_finsetSum _ fun j _ => ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
      intro x hx
      exact sub_ne_zero.mpr (havoid x (lt_of_lt_of_le ha0 hx.1) (lt_of_le_of_lt hx.2 hb1) j)
    have hzero : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hfb_neg, le_of_lt hfa_pos⟩
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' hab hf_cont hzero
    have hRx : R x = 0 := by
      have hcf : c * R x = 0 := hfx
      exact (mul_eq_zero.mp hcf).resolve_left (sign_ne_zero (hs' i0))
    exact hR_ne x (havoid x (lt_of_lt_of_le ha0 hx_mem.1) (lt_of_le_of_lt hx_mem.2 hb1)) hRx
  -- Step 3: Exact alternating formula s' m = (-1)^m * s' 0
  have hsign_alt : ∀ (m : ℕ) (hm : m < r), s' ⟨m, hm⟩ = (-1 : ℝ) ^ m * s' ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
        intro hm
        rw [halt m hm, ih (Nat.lt_of_succ_lt hm), pow_succ]
        ring
  -- Step 4: Leftmost alternating-sum contradiction at i = 0
  let i0 : Fin r := ⟨0, by omega⟩
  have hleft : ∑ j ∈ Finset.univ.erase i0, s' j / (t' j - t' i0) = 0 := hcancel' i0
  have hmul : ∑ j ∈ Finset.univ.erase i0, (s' i0 * s' j) / (t' j - t' i0) = 0 := by
    have : ∑ j ∈ Finset.univ.erase i0, (s' i0 * s' j) / (t' j - t' i0) =
        s' i0 * ∑ j ∈ Finset.univ.erase i0, s' j / (t' j - t' i0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hleft, mul_zero]
  let g : ℕ → ℝ := fun k =>
    if h : k + 1 < r then 1 / (t' ⟨k + 1, h⟩ - t' i0) else 0
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase i0, (s' i0 * s' j) / (t' j - t' i0) =
        -(∑ k ∈ Finset.range (r - 1), (-1 : ℝ) ^ k * g k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j.1 - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
      have h2 : j₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k + 1, by omega⟩, ?_, Nat.add_sub_cancel k 1⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have h0 : k + 1 = 0 := congrArg Fin.val h
      omega
    · intro j hj
      have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj_eq : j.1 - 1 + 1 = j.1 := by omega
      have hlt : j.1 - 1 + 1 < r := by omega
      have hfin : (⟨j.1 - 1 + 1, hlt⟩ : Fin r) = j := Fin.ext hj_eq
      dsimp only [g]
      rw [dite_eq_left hlt, hfin]
      have hsj : s' j = (-1 : ℝ) ^ j.1 * s' i0 := hsign_alt j.1 j.2
      have hsq0 : s' i0 * s' i0 = 1 := by nlinarith [sign_sq_one (hs' i0)]
      have hprod : s' i0 * s' j = (-1 : ℝ) ^ j.1 := by
        rw [hsj]; calc
          s' i0 * ((-1 : ℝ) ^ j.1 * s' i0) = (-1 : ℝ) ^ j.1 * (s' i0 * s' i0) := by ring
          _ = (-1 : ℝ) ^ j.1 := by rw [hsq0, mul_one]
      have hpow : (-1 : ℝ) ^ j.1 = -((-1 : ℝ) ^ (j.1 - 1)) := by
        conv_lhs => rw [← hj_eq, pow_succ]
        ring
      rw [hprod, hpow]
      ring
  have hpos_alt : 0 < ∑ k ∈ Finset.range (r - 1), (-1 : ℝ) ^ k * g k := by
    refine alternating_decreasing_pos (r - 1) g (by omega) ?_ ?_
    · intro k hk
      have hlt : k + 1 < r := by omega
      dsimp only [g]
      rw [dite_eq_left hlt]
      exact div_pos one_pos (sub_pos.mpr (ht'_strict (by show 0 < k + 1; omega)))
    · intro k hk
      have hlt1 : k + 1 < r := by omega
      have hlt2 : k + 1 + 1 < r := by omega
      dsimp only [g]
      rw [dite_eq_left hlt1, dite_eq_left hlt2]
      exact one_div_lt_one_div_of_lt
        (sub_pos.mpr (ht'_strict (by show 0 < k + 1; omega)))
        (sub_lt_sub_right (ht'_strict (by show k + 1 < k + 1 + 1; omega)) _)
  linarith

/-! ### Helper Lemmas for Hyperplane Sweep and Generic Normal Avoidance -/

private lemma vecDistSq_nonneg {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ vecDistSq u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecDistSq_symm {d : ℕ} (u v : Fin d → ℝ) : vecDistSq u v = vecDistSq v u := by
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma vecDist_symm {d : ℕ} (u v : Fin d → ℝ) : vecDist u v = vecDist v u := by
  dsimp only [vecDist]; rw [vecDistSq_symm]

private lemma vecDistSq_pos_of_ne {d : ℕ} {u v : Fin d → ℝ} (h : u ≠ v) :
    0 < vecDistSq u v := by
  have hne : ∃ k : Fin d, u k ≠ v k := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  obtain ⟨k, hk⟩ := hne
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩

private lemma vecDist_pos_of_ne {d : ℕ} {u v : Fin d → ℝ} (h : u ≠ v) :
    0 < vecDist u v :=
  Real.sqrt_pos.mpr (vecDistSq_pos_of_ne h)

private lemma vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma vecDot_add_left {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot (fun k => u k + v k) w = vecDot u w + vecDot v w := by
  simp only [vecDot, add_mul, Finset.sum_add_distrib]

private lemma vecDot_sub_right {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot u (fun k => v k - w k) = vecDot u v - vecDot u w := by
  simp only [vecDot, mul_sub, Finset.sum_sub_distrib]

private lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (fun k => c * u k) v = c * vecDot u v := by
  simp only [vecDot, mul_assoc, ← Finset.mul_sum]

private lemma vecDot_self_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    0 < vecDot u u := by
  have hne : ∃ k : Fin d, u k ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨k, hk⟩ := hne
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

private lemma exists_nonzero_perp {d : ℕ} (hd : 2 ≤ d) (e : Fin d → ℝ) :
    ∃ u : Fin d → ℝ, vecDot u e = 0 ∧ u ≠ 0 := by
  let k0 : Fin d := ⟨0, by omega⟩
  let k1 : Fin d := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  by_cases h0 : e k0 = 0
  · refine ⟨fun k => if k = k0 then 1 else 0, ?_, ?_⟩
    · simp [vecDot, h0]
    · intro h; have := congrFun h k0; simp at this
  · refine ⟨fun k => if k = k0 then -e k1 else if k = k1 then e k0 else 0, ?_, ?_⟩
    · dsimp only [vecDot]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrest :
          ∑ k ∈ (Finset.univ.erase k0).erase k1,
            (if k = k0 then -e k1 else if k = k1 then e k0 else 0) * e k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
        have h0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h0', h1]
      rw [hrest]
      simp [hk01.symm]
      ring
    · intro h
      have := congrFun h k1
      simp [hk01.symm] at this
      exact h0 this

private lemma exists_perp_avoiding {d : ℕ} (hd : 2 ≤ d) (e : Fin d → ℝ)
    (Bad : Finset (Fin d → ℝ))
    (hBad : ∀ w ∈ Bad, vecDot w e = 0 ∧ w ≠ 0) :
    ∃ v : Fin d → ℝ, vecDot v e = 0 ∧ v ≠ 0 ∧ ∀ w ∈ Bad, vecDot v w ≠ 0 := by
  classical
  induction Bad using Finset.induction_on with
  | empty =>
      obtain ⟨u, hue, hu0⟩ := exists_nonzero_perp hd e
      exact ⟨u, hue, hu0, by simp⟩
  | @insert w0 S hw0 ih =>
      obtain ⟨v, hve, hv0, hvS⟩ := ih (fun w hw => hBad w (Finset.mem_insert_of_mem hw))
      obtain ⟨hw0e, hw0ne⟩ := hBad w0 (Finset.mem_insert_self w0 S)
      by_cases hvw0 : vecDot v w0 ≠ 0
      · refine ⟨v, hve, hv0, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hS
        · exact hvw0
        · exact hvS w hS
      · push Not at hvw0
        -- Choose t > 0 avoiding all roots of vecDot (v + t • w0) w = 0 for w ∈ S
        let bound : ℝ :=
          1 + ∑ w ∈ S, |vecDot v w| / (|vecDot w0 w| + 1) +
            ∑ w ∈ S, if vecDot w0 w = 0 then 0 else |vecDot v w| / |vecDot w0 w|
        let t : ℝ := max 1 (bound + 1)
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        let v' : Fin d → ℝ := fun k => v k + t * w0 k
        have hv'e : vecDot v' e = 0 := by
          dsimp only [v']
          rw [vecDot_add_left, vecDot_smul_left, hve, hw0e, mul_zero, add_zero]
        have hv'w0 : vecDot v' w0 ≠ 0 := by
          dsimp only [v']
          rw [vecDot_add_left, vecDot_smul_left, hvw0, zero_add]
          exact mul_ne_zero (ne_of_gt ht_pos) (ne_of_gt (vecDot_self_pos_of_ne_zero hw0ne))
        have hv'ne : v' ≠ 0 := by
          intro h0
          apply hv'w0
          simp [vecDot, h0]
        refine ⟨v', hv'e, hv'ne, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hS
        · exact hv'w0
        · dsimp only [v']
          rw [vecDot_add_left, vecDot_smul_left]
          by_cases h0 : vecDot w0 w = 0
          · rw [h0, mul_zero, add_zero]; exact hvS w hS
          · intro heq
            have htw : t * |vecDot w0 w| = |vecDot v w| := by
              have h1 : t * vecDot w0 w = -vecDot v w := by linarith
              have := congrArg abs h1
              rw [abs_mul, abs_of_pos ht_pos, abs_neg] at this
              exact this
            have hle : |vecDot v w| / |vecDot w0 w| ≤ bound := by
              have hterm :
                  (if vecDot w0 w = 0 then (0 : ℝ) else |vecDot v w| / |vecDot w0 w|) ≤
                    ∑ u ∈ S, (if vecDot w0 u = 0 then (0 : ℝ) else |vecDot v u| / |vecDot w0 u|) :=
                Finset.single_le_sum
                  (f := fun u => if vecDot w0 u = 0 then (0 : ℝ) else |vecDot v u| / |vecDot w0 u|)
                  (fun u _ => by by_cases hu : vecDot w0 u = 0 <;> simp [hu]; positivity) hS
              rw [ite_eq_right h0] at hterm
              have hnonneg : 0 ≤ ∑ u ∈ S, |vecDot v u| / (|vecDot w0 u| + 1) :=
                Finset.sum_nonneg fun u _ => by positivity
              dsimp only [bound]
              linarith
            have ht_gt : |vecDot v w| / |vecDot w0 w| < t := by
              have : bound + 1 ≤ t := le_max_right _ _
              linarith
            have hpos_w : 0 < |vecDot w0 w| := abs_pos.mpr h0
            have := (div_lt_iff₀ hpos_w).mp ht_gt
            linarith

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
    False := by
  -- Part (a): sweep identity
  have hsweep :
      ∀ (ν : Fin d → ℝ), vecDot ν ν = 1 →
        Function.Injective (fun i => vecDot ν (x i)) →
        ∀ i : Fin m,
          ∑ j ∈ Finset.univ.erase i,
            s j * signR (vecDot ν (x j) - vecDot ν (x i)) / vecDist (x j) (x i) = 0 := by
    intro ν hν hν_inj i
    let p : Fin m → ℝ := fun k => vecDot ν (x k)
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ Finset.univ.erase i, δ < |p j - p i| := by
      have hne : (Finset.univ.erase i).Nonempty := by
        by_cases hi : i.1 = 0
        · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          intro h; have hval : (1 : ℕ) = i.1 := congrArg Fin.val h; omega
        · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          intro h; exact hi (congrArg Fin.val h).symm
      let mval := (Finset.univ.erase i).inf' hne (fun j => |p j - p i|)
      have hmpos : 0 < mval := by
        rw [Finset.lt_inf'_iff]
        intro j hj
        exact abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hν_inj h))
      refine ⟨mval / 2, by linarith, fun j hj => ?_⟩
      have hle : mval ≤ |p j - p i| := Finset.inf'_le (fun k => |p k - p i|) hj
      linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_exists
    let tP : ℝ := p i + δ
    let tM : ℝ := p i - δ
    have htP_avoid : ∀ k, p k ≠ tP := by
      intro k hk
      by_cases hki : k = i
      · subst hki; dsimp only [tP] at hk; linarith
      · have hlt := hδ_lt k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
        have : p k - p i = δ := by dsimp only [tP] at hk; linarith
        rw [this, abs_of_pos hδ_pos] at hlt
        linarith
    have htM_avoid : ∀ k, p k ≠ tM := by
      intro k hk
      by_cases hki : k = i
      · subst hki; dsimp only [tM] at hk; linarith
      · have hlt := hδ_lt k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
        have : p k - p i = -δ := by dsimp only [tM] at hk; linarith
        rw [this, abs_neg, abs_of_pos hδ_pos] at hlt
        linarith
    have hFP : crossSum x s ν tP = 0 := hF ν tP hν htP_avoid
    have hFM : crossSum x s ν tM = 0 := hF ν tM hν htM_avoid
    have hdiff : crossSum x s ν tP - crossSum x s ν tM = 0 := by linarith
    -- Helper: for k ≠ i, p k - tP and p k - tM have the exact same sign as p k - p i
    have hsame_sign : ∀ k ≠ i,
        (0 < p k - p i → 0 < p k - tP ∧ 0 < p k - tM) ∧
        (p k - p i < 0 → p k - tP < 0 ∧ p k - tM < 0) := by
      intro k hki
      have hlt := hδ_lt k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
      constructor
      · intro hpos
        rw [abs_of_pos hpos] at hlt
        dsimp only [tP, tM]; constructor <;> linarith
      · intro hneg
        rw [abs_of_neg hneg] at hlt
        dsimp only [tP, tM]; constructor <;> linarith
    -- Compute each pair's difference
    let term : Fin m → Fin m → ℝ := fun a b =>
      (if a.1 < b.1 ∧ (p a - tP) * (p b - tP) < 0 then s a * s b / vecDist (x a) (x b) else 0) -
      (if a.1 < b.1 ∧ (p a - tM) * (p b - tM) < 0 then s a * s b / vecDist (x a) (x b) else 0)
    have hdiff_sum : ∑ a : Fin m, ∑ b : Fin m, term a b = 0 := by
      have : crossSum x s ν tP - crossSum x s ν tM = ∑ a : Fin m, ∑ b : Fin m, term a b := by
        dsimp only [crossSum, term, p]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
      linarith
    have hterm_zero : ∀ a b : Fin m, a ≠ i → b ≠ i → term a b = 0 := by
      intro a b hai hbi
      dsimp only [term]
      have hpa : p a ≠ p i := fun h => hai (hν_inj h)
      have hpb : p b ≠ p i := fun h => hbi (hν_inj h)
      have hiff : ((p a - tP) * (p b - tP) < 0) ↔ ((p a - tM) * (p b - tM) < 0) := by
        rcases lt_or_gt_of_ne hpa with ha | ha <;> rcases lt_or_gt_of_ne hpb with hb | hb
        · have ⟨ha1, ha2⟩ := (hsame_sign a hai).2 (sub_neg.mpr ha)
          have ⟨hb1, hb2⟩ := (hsame_sign b hbi).2 (sub_neg.mpr hb)
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        · have ⟨ha1, ha2⟩ := (hsame_sign a hai).2 (sub_neg.mpr ha)
          have ⟨hb1, hb2⟩ := (hsame_sign b hbi).1 (sub_pos.mpr hb)
          exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
        · have ⟨ha1, ha2⟩ := (hsame_sign a hai).1 (sub_pos.mpr ha)
          have ⟨hb1, hb2⟩ := (hsame_sign b hbi).2 (sub_neg.mpr hb)
          exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
        · have ⟨ha1, ha2⟩ := (hsame_sign a hai).1 (sub_pos.mpr ha)
          have ⟨hb1, hb2⟩ := (hsame_sign b hbi).1 (sub_pos.mpr hb)
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      by_cases hab : a.1 < b.1
      · by_cases hP : (p a - tP) * (p b - tP) < 0
        · have hM := hiff.mp hP
          simp [hab, hP, hM]
        · have hM : ¬ (p a - tM) * (p b - tM) < 0 := fun h => hP (hiff.mpr h)
          simp [hab, hP, hM]
      · simp [hab]
    have hterm_i_left : ∀ b : Fin m, i.1 < b.1 →
        term i b = s i * (s b * signR (p b - p i) / vecDist (x b) (x i)) := by
      intro b hib
      have hbi : b ≠ i := fun h => by subst h; omega
      have hpb : p b ≠ p i := fun h => hbi (hν_inj h)
      dsimp only [term]
      have hip : p i - tP = -δ := by dsimp only [tP]; ring
      have him : p i - tM = δ := by dsimp only [tM]; ring
      rw [hip, him, vecDist_symm (x i) (x b)]
      rcases lt_or_gt_of_ne hpb with hb | hb
      · have ⟨hb1, hb2⟩ := (hsame_sign b hbi).2 (sub_neg.mpr hb)
        have hP : ¬ (-δ * (p b - tP) < 0) := by nlinarith
        have hM : δ * (p b - tM) < 0 := by nlinarith
        have hsgn : signR (p b - p i) = -1 := by
          dsimp only [signR]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        simp only [hib, hP, hM, true_and, ↓reduceIte, zero_sub, hsgn]
        ring
      · have ⟨hb1, hb2⟩ := (hsame_sign b hbi).1 (sub_pos.mpr hb)
        have hP : -δ * (p b - tP) < 0 := by nlinarith
        have hM : ¬ (δ * (p b - tM) < 0) := by nlinarith
        have hsgn : signR (p b - p i) = 1 := by
          dsimp only [signR]; rw [ite_eq_left (by linarith)]
        simp only [hib, hP, hM, true_and, ↓reduceIte, sub_zero, hsgn]
        ring
    have hterm_i_right : ∀ a : Fin m, a.1 < i.1 →
        term a i = s i * (s a * signR (p a - p i) / vecDist (x a) (x i)) := by
      intro a hai
      have hai' : a ≠ i := fun h => by subst h; omega
      have hpa : p a ≠ p i := fun h => hai' (hν_inj h)
      dsimp only [term]
      have hip : p i - tP = -δ := by dsimp only [tP]; ring
      have him : p i - tM = δ := by dsimp only [tM]; ring
      rw [hip, him]
      rcases lt_or_gt_of_ne hpa with ha | ha
      · have ⟨ha1, ha2⟩ := (hsame_sign a hai').2 (sub_neg.mpr ha)
        have hP : ¬ ((p a - tP) * -δ < 0) := by nlinarith
        have hM : (p a - tM) * δ < 0 := by nlinarith
        have hsgn : signR (p a - p i) = -1 := by
          dsimp only [signR]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        simp only [hai, hP, hM, true_and, ↓reduceIte, zero_sub, hsgn]
        ring
      · have ⟨ha1, ha2⟩ := (hsame_sign a hai').1 (sub_pos.mpr ha)
        have hP : (p a - tP) * -δ < 0 := by nlinarith
        have hM : ¬ ((p a - tM) * δ < 0) := by nlinarith
        have hsgn : signR (p a - p i) = 1 := by
          dsimp only [signR]; rw [ite_eq_left (by linarith)]
        simp only [hai, hP, hM, true_and, ↓reduceIte, sub_zero, hsgn]
        ring
    have hreduce :
        ∑ a : Fin m, ∑ b : Fin m, term a b =
          s i * ∑ j ∈ Finset.univ.erase i,
            s j * signR (p j - p i) / vecDist (x j) (x i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrow_i :
          ∑ b : Fin m, term i b =
            ∑ j ∈ (Finset.univ.erase i).filter (fun j => i.1 < j.1),
              s i * (s j * signR (p j - p i) / vecDist (x j) (x i)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : term i i = 0 := by simp [term]
        rw [hdiag, zero_add]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => i.1 < j.1)]
        have hnot :
            ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ i.1 < j.1), term i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hnj : ¬ i.1 < j.1 := (Finset.mem_filter.mp hj).2
          dsimp only [term]
          simp [hnj]
        rw [hnot, add_zero]
        refine Finset.sum_congr rfl fun j hj => hterm_i_left j (Finset.mem_filter.mp hj).2
      have hother_rows :
          ∑ a ∈ Finset.univ.erase i, ∑ b : Fin m, term a b =
            ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ i.1 < j.1),
              s i * (s j * signR (p j - p i) / vecDist (x j) (x i)) := by
        have hinner :
            ∑ a ∈ Finset.univ.erase i, ∑ b : Fin m, term a b =
              ∑ a ∈ Finset.univ.erase i, term a i := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hz : ∑ b ∈ Finset.univ.erase i, term a b = 0 :=
            Finset.sum_eq_zero fun b hb =>
              hterm_zero a b (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1
          rw [hz, add_zero]
        rw [hinner, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => i.1 < j.1)]
        have hgt :
            ∑ a ∈ (Finset.univ.erase i).filter (fun j => i.1 < j.1), term a i = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hia : i.1 < a.1 := (Finset.mem_filter.mp ha).2
          have hna : ¬ a.1 < i.1 := by omega
          dsimp only [term]
          simp [hna]
        rw [hgt, zero_add]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
        have hna : ¬ i.1 < a.1 := (Finset.mem_filter.mp ha).2
        have hai : a.1 < i.1 := by
          have : a.1 ≠ i.1 := fun h => hne (Fin.ext h)
          omega
        exact hterm_i_right a hai
      rw [hrow_i, hother_rows, Finset.sum_filter_add_sum_filter_not, ← Finset.mul_sum]
    rw [hreduce] at hdiff_sum
    exact (mul_eq_zero.mp hdiff_sum).resolve_left (sign_ne_zero (hs i))
  refine ⟨hsweep, ?_⟩
  -- Part (b): Contradiction in every dimension d ≥ 1
  by_cases hd1 : d = 1
  · -- Dimension 1: ν = (1) gives collinear cancellation directly
    let ν : Fin d → ℝ := fun _ => 1
    have hν : vecDot ν ν = 1 := by
      dsimp only [vecDot, ν]
      simp [hd1]
    let k0 : Fin d := ⟨0, by omega⟩
    have hp_eq : ∀ j : Fin m, vecDot ν (x j) = x j k0 := by
      intro j
      dsimp only [vecDot, ν]
      have huniv : (Finset.univ : Finset (Fin d)) = {k0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton, one_mul]
    have hν_inj : Function.Injective (fun j => vecDot ν (x j)) := by
      intro a b hab
      dsimp only at hab
      apply hx
      ext k
      have hk : k = k0 := Fin.ext (by omega)
      rw [hk, ← hp_eq a, ← hp_eq b, hab]
    have hdist_eq : ∀ a b : Fin m, vecDist (x a) (x b) = |x a k0 - x b k0| := by
      intro a b
      dsimp only [vecDist, vecDistSq]
      have huniv : (Finset.univ : Finset (Fin d)) = {k0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    have hcancel : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.erase i, s j / (x j k0 - x i k0) = 0 := by
      intro i
      have hsw := hsweep ν hν hν_inj i
      convert hsw using 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : x j k0 ≠ x i k0 := by
        intro h
        have h1 : vecDot ν (x j) = vecDot ν (x i) := by rw [hp_eq j, hp_eq i, h]
        exact (Finset.mem_erase.mp hj).1 (hν_inj h1)
      rw [hp_eq j, hp_eq i, hdist_eq j i]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsgn : signR (x j k0 - x i k0) = -1 := by
          dsimp only [signR]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        rw [hsgn, abs_of_neg (sub_neg.mpr hlt)]
        have hnz : x j k0 - x i k0 ≠ 0 := sub_ne_zero.mpr hne
        field_simp [hnz]
      · have hsgn : signR (x j k0 - x i k0) = 1 := by
          dsimp only [signR]; rw [ite_eq_left (by linarith)]
        rw [hsgn, abs_of_pos (sub_pos.mpr hgt)]
        ring
    exact collinear_sign_sum_contradiction hm (fun j => x j k0) s
      (fun a b hab => hν_inj (show vecDot ν (x a) = vecDot ν (x b) by
        rw [hp_eq a, hp_eq b]; exact hab))
      hs hcancel
  · -- Dimension d ≥ 2: pick line L through x 0 and x 1, perturb ν0 ⊥ L
    have hd2 : 2 ≤ d := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    let L : ℝ := vecDist (x i1) (x i0)
    have hL_pos : 0 < L := vecDist_pos_of_ne (fun h => hi01 (hx h).symm)
    let e : Fin d → ℝ := fun k => (x i1 k - x i0 k) / L
    have he_unit : vecDot e e = 1 := by
      have hsq : L ^ 2 = vecDistSq (x i1) (x i0) := Real.sq_sqrt (vecDistSq_nonneg _ _)
      dsimp only [vecDot, e]
      have : ∑ k : Fin d, (x i1 k - x i0 k) / L * ((x i1 k - x i0 k) / L) =
          vecDistSq (x i1) (x i0) / L ^ 2 := by
        dsimp only [vecDistSq]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← hsq, div_self (ne_of_gt (sq_pos_of_pos hL_pos))]
    -- Orthogonal projection of (x b - x a) onto e^⊥
    let perp : Fin m → Fin m → (Fin d → ℝ) := fun a b k =>
      (x b k - x a k) - vecDot e (fun c => x b c - x a c) * e k
    have hperp_orth : ∀ a b, vecDot (perp a b) e = 0 := by
      intro a b
      dsimp only [perp]
      have h1 : vecDot (fun k => (x b k - x a k) - vecDot e (fun c => x b c - x a c) * e k) e =
          vecDot (fun k => x b k - x a k) e - vecDot e (fun c => x b c - x a c) * vecDot e e := by
        simp only [vecDot, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [h1, he_unit, mul_one, vecDot_comm]
      ring
    -- Collect all nonzero perp a b into a finite set
    let pairs : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun p : Fin m × Fin m => perp p.1 p.2 ≠ 0)
    let Bad : Finset (Fin d → ℝ) := pairs.image (fun p => perp p.1 p.2)
    have hBad : ∀ w ∈ Bad, vecDot w e = 0 ∧ w ≠ 0 := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨hperp_orth p.1 p.2, (Finset.mem_filter.mp hp).2⟩
    obtain ⟨v0, hv0e, hv0ne, hv0_avoid⟩ := exists_perp_avoiding hd2 e Bad hBad
    let n0 : ℝ := Real.sqrt (vecDot v0 v0)
    have hn0_pos : 0 < n0 := Real.sqrt_pos.mpr (vecDot_self_pos_of_ne_zero hv0ne)
    let ν0 : Fin d → ℝ := fun k => v0 k / n0
    have hν0_unit : vecDot ν0 ν0 = 1 := by
      have hsq : n0 ^ 2 = vecDot v0 v0 := Real.sq_sqrt (le_of_lt (vecDot_self_pos_of_ne_zero hv0ne))
      dsimp only [vecDot, ν0]
      have : ∑ k : Fin d, v0 k / n0 * (v0 k / n0) = vecDot v0 v0 / n0 ^ 2 := by
        dsimp only [vecDot]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← hsq, div_self (ne_of_gt (sq_pos_of_pos hn0_pos))]
    have hν0_e : vecDot ν0 e = 0 := by
      have : ν0 = fun k => n0⁻¹ * v0 k := funext fun k => by dsimp only [ν0]; ring
      rw [this, vecDot_smul_left, hv0e, mul_zero]
    have hν0_perp : ∀ a b, vecDot ν0 (fun k => x b k - x a k) = vecDot ν0 (perp a b) := by
      intro a b
      have hsub : (fun k => x b k - x a k) =
          fun k => perp a b k + vecDot e (fun c => x b c - x a c) * e k := by
        funext k; dsimp only [perp]; ring
      rw [hsub, vecDot_comm ν0, vecDot_add_left, vecDot_smul_left, vecDot_comm e ν0,
        hν0_e, mul_zero, add_zero, vecDot_comm]
    have hν0_ne : ∀ a b, perp a b ≠ 0 → vecDot ν0 (fun k => x b k - x a k) ≠ 0 := by
      intro a b hp
      rw [hν0_perp]
      have hmem : perp a b ∈ Bad :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
      have h1 : vecDot v0 (perp a b) ≠ 0 := hv0_avoid _ hmem
      have h2 : vecDot ν0 (perp a b) = n0⁻¹ * vecDot v0 (perp a b) := by
        have : ν0 = fun k => n0⁻¹ * v0 k := funext fun k => by dsimp only [ν0]; ring
        rw [this, vecDot_smul_left]
      rw [h2]
      exact mul_ne_zero (inv_ne_zero (ne_of_gt hn0_pos)) h1
    -- Choose ε > 0 small enough that ε * |⟨e, x b - x a⟩| < |⟨ν0, x b - x a⟩| for all (a, b) ∈ pairs
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ a b : Fin m, perp a b ≠ 0 →
        ε * |vecDot e (fun k => x b k - x a k)| < |vecDot ν0 (fun k => x b k - x a k)| := by
      by_cases hp_empty : pairs.Nonempty
      · let ratio : Fin m × Fin m → ℝ := fun p =>
          |vecDot ν0 (fun k => x p.2 k - x p.1 k)| /
            (|vecDot e (fun k => x p.2 k - x p.1 k)| + 1)
        let rmin := pairs.inf' hp_empty ratio
        have hrmin_pos : 0 < rmin := by
          rw [Finset.lt_inf'_iff]
          intro p hp
          exact div_pos (abs_pos.mpr (hν0_ne p.1 p.2 (Finset.mem_filter.mp hp).2))
            (by positivity)
        refine ⟨rmin / 2, by linarith, fun a b hab => ?_⟩
        have hle : rmin ≤ ratio (a, b) :=
          Finset.inf'_le ratio (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
        have hlt : rmin / 2 < ratio (a, b) := by linarith
        have hden : 0 < |vecDot e (fun k => x b k - x a k)| + 1 := by positivity
        have hmul := (lt_div_iff₀ hden).mp hlt
        nlinarith [abs_nonneg (vecDot e (fun k => x b k - x a k))]
      · refine ⟨1, zero_lt_one, fun a b hab => ?_⟩
        exfalso
        exact hp_empty ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨ε, hε_pos, hε_lt⟩ := hε_exists
    let denom : ℝ := Real.sqrt (1 + ε ^ 2)
    have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
    let νP : Fin d → ℝ := fun k => (ν0 k + ε * e k) / denom
    let νM : Fin d → ℝ := fun k => (ν0 k - ε * e k) / denom
    have hνP_unit : vecDot νP νP = 1 := by
      have hsq : denom ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hdot : vecDot (fun k => ν0 k + ε * e k) (fun k => ν0 k + ε * e k) = 1 + ε ^ 2 := by
        have hexp :
            vecDot (fun k => ν0 k + ε * e k) (fun k => ν0 k + ε * e k) =
              vecDot ν0 ν0 + 2 * ε * vecDot ν0 e + ε ^ 2 * vecDot e e := by
          dsimp only [vecDot]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hexp, hν0_unit, hν0_e, he_unit]; ring
      have : vecDot νP νP = vecDot (fun k => ν0 k + ε * e k) (fun k => ν0 k + ε * e k) / denom ^ 2 := by
        dsimp only [vecDot, νP]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hdot, ← hsq, div_self (ne_of_gt (sq_pos_of_pos hdenom_pos))]
    have hνM_unit : vecDot νM νM = 1 := by
      have hsq : denom ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hdot : vecDot (fun k => ν0 k - ε * e k) (fun k => ν0 k - ε * e k) = 1 + ε ^ 2 := by
        have hexp :
            vecDot (fun k => ν0 k - ε * e k) (fun k => ν0 k - ε * e k) =
              vecDot ν0 ν0 - 2 * ε * vecDot ν0 e + ε ^ 2 * vecDot e e := by
          dsimp only [vecDot]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hexp, hν0_unit, hν0_e, he_unit]; ring
      have : vecDot νM νM = vecDot (fun k => ν0 k - ε * e k) (fun k => ν0 k - ε * e k) / denom ^ 2 := by
        dsimp only [vecDot, νM]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hdot, ← hsq, div_self (ne_of_gt (sq_pos_of_pos hdenom_pos))]
    have hνP_diff : ∀ a b,
        vecDot νP (x b) - vecDot νP (x a) =
          (vecDot ν0 (fun k => x b k - x a k) + ε * vecDot e (fun k => x b k - x a k)) / denom := by
      intro a b
      rw [← vecDot_sub_right]
      have : νP = fun k => denom⁻¹ * (ν0 k + ε * e k) := funext fun k => by dsimp only [νP]; ring
      rw [this, vecDot_smul_left, vecDot_add_left, vecDot_smul_left]
      ring
    have hνM_diff : ∀ a b,
        vecDot νM (x b) - vecDot νM (x a) =
          (vecDot ν0 (fun k => x b k - x a k) - ε * vecDot e (fun k => x b k - x a k)) / denom := by
      intro a b
      rw [← vecDot_sub_right]
      have : νM = fun k => denom⁻¹ * (ν0 k + (-ε) * e k) := funext fun k => by dsimp only [νM]; ring
      rw [this, vecDot_smul_left, vecDot_add_left, vecDot_smul_left]
      ring
    have hνP_inj : Function.Injective (fun a => vecDot νP (x a)) := by
      intro a b hab
      by_contra hne
      have h0 : vecDot νP (x b) - vecDot νP (x a) = 0 := by linarith
      rw [hνP_diff, div_eq_zero_iff] at h0
      have hnum : vecDot ν0 (fun k => x b k - x a k) + ε * vecDot e (fun k => x b k - x a k) = 0 :=
        h0.resolve_right (ne_of_gt hdenom_pos)
      by_cases hp0 : perp a b = 0
      · have hν0z : vecDot ν0 (fun k => x b k - x a k) = 0 := by
          rw [hν0_perp, hp0]; simp [vecDot]
        have hez : vecDot e (fun k => x b k - x a k) = 0 := by
          rw [hν0z, zero_add] at hnum
          exact (mul_eq_zero.mp hnum).resolve_left (ne_of_gt hε_pos)
        apply hne; apply hx; funext k
        have hpk := congrFun hp0 k
        dsimp only [perp] at hpk
        simp only [Pi.zero_apply] at hpk
        rw [hez, zero_mul, sub_zero] at hpk
        linarith
      · have hlt := hε_lt a b hp0
        have heq : |vecDot ν0 (fun k => x b k - x a k)| =
            ε * |vecDot e (fun k => x b k - x a k)| := by
          have : vecDot ν0 (fun k => x b k - x a k) = -(ε * vecDot e (fun k => x b k - x a k)) := by
            linarith
          rw [this, abs_neg, abs_mul, abs_of_pos hε_pos]
        linarith
    have hνM_inj : Function.Injective (fun a => vecDot νM (x a)) := by
      intro a b hab
      by_contra hne
      have h0 : vecDot νM (x b) - vecDot νM (x a) = 0 := by linarith
      rw [hνM_diff, div_eq_zero_iff] at h0
      have hnum : vecDot ν0 (fun k => x b k - x a k) - ε * vecDot e (fun k => x b k - x a k) = 0 :=
        h0.resolve_right (ne_of_gt hdenom_pos)
      by_cases hp0 : perp a b = 0
      · have hν0z : vecDot ν0 (fun k => x b k - x a k) = 0 := by
          rw [hν0_perp, hp0]; simp [vecDot]
        have hez : vecDot e (fun k => x b k - x a k) = 0 := by
          rw [hν0z, zero_sub, neg_eq_zero] at hnum
          exact (mul_eq_zero.mp hnum).resolve_left (ne_of_gt hε_pos)
        apply hne; apply hx; funext k
        have hpk := congrFun hp0 k
        dsimp only [perp] at hpk
        simp only [Pi.zero_apply] at hpk
        rw [hez, zero_mul, sub_zero] at hpk
        linarith
      · have hlt := hε_lt a b hp0
        have heq : |vecDot ν0 (fun k => x b k - x a k)| =
            ε * |vecDot e (fun k => x b k - x a k)| := by
          have : vecDot ν0 (fun k => x b k - x a k) = ε * vecDot e (fun k => x b k - x a k) := by
            linarith
          rw [this, abs_mul, abs_of_pos hε_pos]
        linarith
    -- Define the collinear subset S_col = {j | perp i0 j = 0}
    let S_col : Finset (Fin m) := Finset.univ.filter (fun j => perp i0 j = 0)
    have hi0_mem : i0 ∈ S_col := by
      simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and]
      funext k; dsimp only [perp]; simp [vecDot]
    have hi1_mem : i1 ∈ S_col := by
      simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and]
      funext k; dsimp only [perp]
      have hdot : vecDot e (fun c => x i1 c - x i0 c) = L := by
        have : (fun c => x i1 c - x i0 c) = fun c => L * e c := by
          funext c; dsimp only [e]; field_simp [ne_of_gt hL_pos]
        rw [this, vecDot_comm, vecDot_smul_left, he_unit, mul_one]
      rw [hdot]; dsimp only [e]; simp only [Pi.zero_apply]; field_simp [ne_of_gt hL_pos]; ring
    have hcard : 2 ≤ S_col.card := by
      have hsub : ({i0, i1} : Finset (Fin m)) ⊆ S_col := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | h1
        · exact hi0_mem
        · rw [Finset.mem_singleton.mp h1]; exact hi1_mem
      have hpair : ({i0, i1} : Finset (Fin m)).card = 2 := Finset.card_pair hi01
      exact hpair ▸ Finset.card_le_card hsub
    let coord : Fin m → ℝ := fun j => vecDot e (fun c => x j c - x i0 c)
    have hcol_repr : ∀ j ∈ S_col, ∀ k, x j k - x i0 k = coord j * e k := by
      intro j hj k
      have hp := congrFun (Finset.mem_filter.mp hj).2 k
      dsimp only [perp, coord] at hp ⊢
      simp only [Pi.zero_apply] at hp
      linarith
    have hcol_perp_zero : ∀ a ∈ S_col, ∀ b ∈ S_col, perp a b = 0 := by
      intro a ha b hb
      funext k
      have hba : ∀ c, x b c - x a c = (coord b - coord a) * e c := by
        intro c
        have h1 := hcol_repr b hb c
        have h2 := hcol_repr a ha c
        linarith
      have hdot : vecDot e (fun c => x b c - x a c) = coord b - coord a := by
        have : (fun c => x b c - x a c) = fun c => (coord b - coord a) * e c := funext hba
        rw [this, vecDot_comm, vecDot_smul_left, he_unit, mul_one]
      dsimp only [perp]
      simp only [Pi.zero_apply]
      rw [hba k, hdot, sub_self]
    have hnoncol_perp_ne : ∀ a ∈ S_col, ∀ b, b ∉ S_col → perp a b ≠ 0 := by
      intro a ha b hb h0
      apply hb
      simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and]
      funext k
      have h1 := hcol_repr a ha k
      have h2 := congrFun h0 k
      dsimp only [perp] at h2 ⊢
      have hba_dot : vecDot e (fun c => x b c - x i0 c) =
          vecDot e (fun c => x b c - x a c) + coord a := by
        dsimp only [coord]
        have : (fun c => x b c - x i0 c) = fun c => (x b c - x a c) + (x a c - x i0 c) := by
          funext c; ring
        rw [this, vecDot_comm e, vecDot_add_left, vecDot_comm _ e, vecDot_comm _ e]
      rw [hba_dot]
      linarith
    -- Subtract sweep at νP and νM for each i ∈ S_col
    have hcol_cancel : ∀ i ∈ S_col,
        ∑ j ∈ S_col.erase i, s j / (coord j - coord i) = 0 := by
      intro i hi
      have hP := hsweep νP hνP_unit hνP_inj i
      have hM := hsweep νM hνM_unit hνM_inj i
      have hsub :
          ∑ j ∈ Finset.univ.erase i,
            (s j * signR (vecDot νP (x j) - vecDot νP (x i)) / vecDist (x j) (x i) -
             s j * signR (vecDot νM (x j) - vecDot νM (x i)) / vecDist (x j) (x i)) = 0 := by
        rw [Finset.sum_sub_distrib, hP, hM, sub_zero]
      -- Terms with j ∉ S_col cancel identically
      have houtside : ∀ j ∈ Finset.univ.erase i, j ∉ S_col →
          signR (vecDot νP (x j) - vecDot νP (x i)) =
            signR (vecDot νM (x j) - vecDot νM (x i)) := by
        intro j _ hj_not
        have hpne : perp i j ≠ 0 := hnoncol_perp_ne i hi j hj_not
        have hlt := hε_lt i j hpne
        rw [hνP_diff i j, hνM_diff i j]
        have hne0 := hν0_ne i j hpne
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · rw [abs_of_neg hneg] at hlt
          have h1 : (vecDot ν0 (fun k => x j k - x i k) +
              ε * vecDot e (fun k => x j k - x i k)) / denom < 0 := by
            refine div_neg_of_neg_of_pos ?_ hdenom_pos
            have := (abs_le.mp (le_refl |vecDot e (fun k => x j k - x i k)|)).2
            nlinarith
          have h2 : (vecDot ν0 (fun k => x j k - x i k) -
              ε * vecDot e (fun k => x j k - x i k)) / denom < 0 := by
            refine div_neg_of_neg_of_pos ?_ hdenom_pos
            have := (abs_le.mp (le_refl |vecDot e (fun k => x j k - x i k)|)).1
            nlinarith
          dsimp only [signR]
          rw [ite_eq_right (by linarith), ite_eq_left h1, ite_eq_right (by linarith), ite_eq_left h2]
        · rw [abs_of_pos hpos] at hlt
          have h1 : 0 < (vecDot ν0 (fun k => x j k - x i k) +
              ε * vecDot e (fun k => x j k - x i k)) / denom := by
            refine div_pos ?_ hdenom_pos
            have := (abs_le.mp (le_refl |vecDot e (fun k => x j k - x i k)|)).1
            nlinarith
          have h2 : 0 < (vecDot ν0 (fun k => x j k - x i k) -
              ε * vecDot e (fun k => x j k - x i k)) / denom := by
            refine div_pos ?_ hdenom_pos
            have := (abs_le.mp (le_refl |vecDot e (fun k => x j k - x i k)|)).2
            nlinarith
          dsimp only [signR]
          rw [ite_eq_left h1, ite_eq_left h2]
      -- Terms with j ∈ S_col.erase i give 2 * s j / (coord j - coord i)
      have hinside : ∀ j ∈ S_col.erase i,
          s j * signR (vecDot νP (x j) - vecDot νP (x i)) / vecDist (x j) (x i) -
          s j * signR (vecDot νM (x j) - vecDot νM (x i)) / vecDist (x j) (x i) =
            2 * (s j / (coord j - coord i)) := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjS : j ∈ S_col := (Finset.mem_erase.mp hj).2
        have hji_repr : ∀ k, x j k - x i k = (coord j - coord i) * e k := by
          intro k
          have h1 := hcol_repr j hjS k
          have h2 := hcol_repr i hi k
          linarith
        have hdist_ji : vecDist (x j) (x i) = |coord j - coord i| := by
          dsimp only [vecDist, vecDistSq]
          have : ∑ k : Fin d, (x j k - x i k) ^ 2 = (coord j - coord i) ^ 2 := by
            have h1 : ∑ k : Fin d, (x j k - x i k) ^ 2 =
                (coord j - coord i) ^ 2 * vecDot e e := by
              dsimp only [vecDot]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [hji_repr k]; ring
            rw [h1, he_unit, mul_one]
          rw [this, Real.sqrt_sq_eq_abs]
        have hν0z : vecDot ν0 (fun k => x j k - x i k) = 0 := by
          rw [hν0_perp, hcol_perp_zero i hi j hjS]; simp [vecDot]
        have hed : vecDot e (fun k => x j k - x i k) = coord j - coord i := by
          have : (fun k => x j k - x i k) = fun k => (coord j - coord i) * e k := funext hji_repr
          rw [this, vecDot_comm, vecDot_smul_left, he_unit, mul_one]
        have hcne : coord j ≠ coord i := by
          intro heq
          apply hji; apply hx; funext k
          have := hji_repr k; rw [heq, sub_self, zero_mul] at this; linarith
        rw [hνP_diff i j, hνM_diff i j, hν0z, hed, zero_add, zero_sub, hdist_ji]
        rcases lt_or_gt_of_ne hcne with hlt | hgt
        · have h1 : (ε * (coord j - coord i)) / denom < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos (sub_neg.mpr hlt)) hdenom_pos
          have h2 : 0 < -(ε * (coord j - coord i)) / denom :=
            div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hε_pos (sub_neg.mpr hlt))) hdenom_pos
          have hsP : signR ((ε * (coord j - coord i)) / denom) = -1 := by
            dsimp only [signR]; rw [ite_eq_right (by linarith), ite_eq_left h1]
          have hsM : signR (-(ε * (coord j - coord i)) / denom) = 1 := by
            dsimp only [signR]; rw [ite_eq_left h2]
          rw [hsP, hsM, abs_of_neg (sub_neg.mpr hlt)]
          have hnz : coord j - coord i ≠ 0 := sub_ne_zero.mpr hcne
          field_simp [hnz]
          ring
        · have h1 : 0 < (ε * (coord j - coord i)) / denom :=
            div_pos (mul_pos hε_pos (sub_pos.mpr hgt)) hdenom_pos
          have h2 : -(ε * (coord j - coord i)) / denom < 0 :=
            div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hε_pos (sub_pos.mpr hgt))) hdenom_pos
          have hsP : signR ((ε * (coord j - coord i)) / denom) = 1 := by
            dsimp only [signR]; rw [ite_eq_left h1]
          have hsM : signR (-(ε * (coord j - coord i)) / denom) = -1 := by
            dsimp only [signR]; rw [ite_eq_right (by linarith), ite_eq_left h2]
          rw [hsP, hsM, abs_of_pos (sub_pos.mpr hgt)]
          ring
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j ∈ S_col)] at hsub
      have hnot_zero :
          ∑ j ∈ (Finset.univ.erase i).filter (fun j => j ∉ S_col),
            (s j * signR (vecDot νP (x j) - vecDot νP (x i)) / vecDist (x j) (x i) -
             s j * signR (vecDot νM (x j) - vecDot νM (x i)) / vecDist (x j) (x i)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [houtside j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2, sub_self]
      rw [hnot_zero, add_zero] at hsub
      have hfilt_eq : (Finset.univ.erase i).filter (fun j => j ∈ S_col) = S_col.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
      rw [hfilt_eq] at hsub
      have htwo :
          2 * ∑ j ∈ S_col.erase i, s j / (coord j - coord i) = 0 := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_congr rfl hinside]
        exact hsub
      linarith
    -- Reindex S_col via Equiv to Fin S_col.card and invoke collinear_sign_sum_contradiction
    let eqv : S_col ≃ Fin S_col.card := S_col.equivFin
    let emb : Fin S_col.card → Fin m := fun a => (eqv.symm a).1
    have hemb_mem : ∀ a, emb a ∈ S_col := fun a => (eqv.symm a).2
    have hemb_inj : Function.Injective emb := fun a b h =>
      eqv.symm.injective (Subtype.ext h)
    have hcoord_inj : Function.Injective (fun a => coord (emb a)) := by
      intro a b hab
      dsimp only at hab
      apply hemb_inj; apply hx; funext k
      have h1 := hcol_repr (emb a) (hemb_mem a) k
      have h2 := hcol_repr (emb b) (hemb_mem b) k
      rw [hab] at h1
      linarith
    have hcancel_fin : ∀ a : Fin S_col.card,
        ∑ b ∈ Finset.univ.erase a, s (emb b) / (coord (emb b) - coord (emb a)) = 0 := by
      intro a
      have hc := hcol_cancel (emb a) (hemb_mem a)
      have hbij :
          ∑ b ∈ Finset.univ.erase a, s (emb b) / (coord (emb b) - coord (emb a)) =
            ∑ j ∈ S_col.erase (emb a), s j / (coord j - coord (emb a)) := by
        refine Finset.sum_bij (fun b _ => emb b) ?_ ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_erase.mpr ⟨?_, hemb_mem b⟩
          intro h; exact (Finset.mem_erase.mp hb).1 (hemb_inj h)
        · intro b₁ _ b₂ _ h; exact hemb_inj h
        · intro j hj
          have hjS : j ∈ S_col := (Finset.mem_erase.mp hj).2
          refine ⟨eqv ⟨j, hjS⟩, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h
            have h1 := congrArg (fun z => (eqv.symm z).1) h
            simp only [Equiv.symm_apply_apply] at h1
            exact (Finset.mem_erase.mp hj).1 h1
          · dsimp only [emb]; simp
        · intro _ _; rfl
      rw [hbij, hc]
    exact collinear_sign_sum_contradiction hcard (fun a => coord (emb a)) (fun a => s (emb a))
      hcoord_inj (fun a => hs (emb a)) hcancel_fin

/-! ### Parity Tightening, Triangular Pairs, and Sharp Variance Bounds -/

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
      (2 ≤ u - ℓ → 2 ≤ ℓ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b _ hlt
    have heven : ∀ z : ℤ, ∃ q : ℤ, z * (z - 1) = 2 * q := fun z => by
      rcases Int.even_or_odd z with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (q + q - 1), by ring⟩
      · exact ⟨(2 * q + 1) * q, by ring⟩
    obtain ⟨qa, hqa⟩ := heven (a : ℤ)
    obtain ⟨qb, hqb⟩ := heven (b : ℤ)
    have hdiff : ((b : ℤ) - (a : ℤ)) ^ 2 - ((a : ℤ) + (b : ℤ)) =
        2 * (qb + qa - (a : ℤ) * (b : ℤ)) := by
      have h1 : ((b : ℤ) - (a : ℤ)) ^ 2 - ((a : ℤ) + (b : ℤ)) =
          (b : ℤ) * ((b : ℤ) - 1) + (a : ℤ) * ((a : ℤ) - 1) - 2 * (a : ℤ) * (b : ℤ) := by ring
      linarith
    omega
  · intro j hj
    dsimp only
    have ha2 : 2 * (j * (j - 1) / 2) = j * (j - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have hb2 : 2 * ((j + 1) * j / 2) = (j + 1) * j := by
      have h := Nat.even_mul_pred_self (j + 1)
      have h' : 2 ∣ (j + 1) * j := by simpa [Nat.add_sub_cancel] using h.two_dvd
      exact Nat.mul_div_cancel' h'
    have hba : (j + 1) * j / 2 - j * (j - 1) / 2 = j := by
      have hsub : (j + 1) * j - j * (j - 1) = 2 * j := by
        cases j with
        | zero => omega
        | succ m =>
            simp only [Nat.add_sub_cancel]
            ring_nf
            omega
      omega
    have hab : j * (j - 1) / 2 + (j + 1) * j / 2 = j * j := by
      have hadd : j * (j - 1) + (j + 1) * j = 2 * (j * j) := by
        cases j with
        | zero => omega
        | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
      omega
    have hle : j * (j - 1) / 2 ≤ (j + 1) * j / 2 := by
      have : j * (j - 1) ≤ (j + 1) * j := by
        have : j - 1 ≤ j + 1 := by omega
        calc j * (j - 1) ≤ j * (j + 1) := Nat.mul_le_mul_left j this
          _ = (j + 1) * j := mul_comm _ _
      omega
    have hdiffZ : ((↑((j + 1) * j / 2) : ℤ) - ↑(j * (j - 1) / 2)) = (j : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hba
      rw [Nat.cast_sub hle] at this
      exact this
    have hsumZ : ((↑(j * (j - 1) / 2) : ℤ) + ↑((j + 1) * j / 2)) = (j : ℤ) ^ 2 := by
      have h1 : ((j * (j - 1) / 2 + (j + 1) * j / 2 : ℕ) : ℤ) = ((j * j : ℕ) : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) hab
      rw [Nat.cast_add, Nat.cast_mul, ← sq] at h1
      exact h1
    rw [hdiffZ, hsumZ]
    exact ⟨rfl, by omega⟩
  · intro ℓ u N hℓu hℓN hNu hN hstrict
    set k : ℝ := (u : ℝ) - (ℓ : ℝ)
    have hk_quad : (2 * k - 1) ^ 2 ≤ 8 * N - 7 := by
      have hsum : (u : ℝ) + (ℓ : ℝ) ≤ 2 * N + k := by dsimp only [k]; linarith
      nlinarith [hstrict, hsum]
    have hdiam : k ≤ (1 + Real.sqrt (8 * N - 7)) / 2 := by
      have hsq_le : 2 * k - 1 ≤ Real.sqrt (8 * N - 7) := by
        calc 2 * k - 1 ≤ |2 * k - 1| := le_abs_self _
          _ = Real.sqrt ((2 * k - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (8 * N - 7) := Real.sqrt_le_sqrt hk_quad
      linarith
    refine ⟨hdiam, fun hk2 => ?_⟩
    by_contra hℓ_lt
    have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hℓ_cases with rfl | rfl
    · have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 2 ≤ u by omega)
      have hk_eq : k = (u : ℝ) := by dsimp only [k]; simp
      rw [hk_eq] at hstrict
      simp only [Nat.cast_zero, add_zero] at hstrict
      nlinarith
    · have hu3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 ≤ u by omega)
      have hk_eq : k = (u : ℝ) - 1 := by dsimp only [k]; simp
      rw [hk_eq] at hstrict
      simp only [Nat.cast_one] at hstrict
      nlinarith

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
      (3 / 8 : ℝ) * (1 - 3 / 8) * ((4 : ℝ) - 2) ^ 2 = (11 / 4 : ℝ) / 2 - 7 / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K p x ℓ u N hp hsum hx hmean
    have hnonneg : 0 ≤ ∑ i : Fin K, p i * ((x i - ℓ) * (u - x i)) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hx i).2))
    have hid :
        (u - N) * (N - ℓ) - ∑ i : Fin K, p i * (x i - N) ^ 2 =
          ∑ i : Fin K, p i * ((x i - ℓ) * (u - x i)) := by
      have hterm :
          ∑ i : Fin K, p i * (x i - N) ^ 2 + ∑ i : Fin K, p i * ((x i - ℓ) * (u - x i)) =
            (u + ℓ - 2 * N) * (∑ i : Fin K, p i * x i) + (N ^ 2 - u * ℓ) * (∑ i : Fin K, p i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmean, hsum] at hterm
      linarith
    linarith
  · intro ℓ u N V hℓN hNu _ hstrict hV
    let r : ℝ := (u : ℝ) + (ℓ : ℝ) - 2 * N
    have hdecomp : ((u : ℝ) - N) * (N - (ℓ : ℝ)) = (((u : ℝ) - (ℓ : ℝ)) ^ 2 - r ^ 2) / 4 := by
      dsimp only [r]; ring
    have hstep : V ≤ N / 2 - 1 / 2 + (r - r ^ 2) / 4 := by
      have h1 : (((u : ℝ) - (ℓ : ℝ)) ^ 2 - r ^ 2) / 4 ≤ ((u : ℝ) + (ℓ : ℝ) - 2 - r ^ 2) / 4 := by
        linarith
      have h2 : ((u : ℝ) + (ℓ : ℝ) - 2 - r ^ 2) / 4 = N / 2 - 1 / 2 + (r - r ^ 2) / 4 := by
        dsimp only [r]; ring
      linarith
    refine ⟨?_, ?_⟩
    · have hr : r - r ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
      linarith
    · rintro ⟨n, rfl⟩
      have hr_int : r = ((u + ℓ - 2 * n : ℤ) : ℝ) := by dsimp only [r]; push_cast; ring
      have hrz : (u + ℓ - 2 * n : ℤ) - (u + ℓ - 2 * n : ℤ) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (u + ℓ - 2 * n : ℤ)]
      have hrr : r - r ^ 2 ≤ 0 := by
        rw [hr_int]
        exact_mod_cast hrz
      linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    have hsqrt : Real.sqrt (8 * (5 / 4 : ℝ) - 7) < 3 := by
      have : (8 * (5 / 4 : ℝ) - 7) < 3 ^ 2 := by norm_num
      calc Real.sqrt (8 * (5 / 4 : ℝ) - 7) < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
        _ = 3 := Real.sqrt_sq (by norm_num)
    linarith

end CoulombFluctuations.Proofs
