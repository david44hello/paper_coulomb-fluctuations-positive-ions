/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Real.Sqrt

import CoulombFluctuations.Proofs.Section2StrictBound
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

end CoulombPlan
end
end

noncomputable section
namespace CoulombPlan
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace Classical
variable {n d : ℕ}

/-- Ordered crossing sum. Each separated pair occurs in both directions. -/
private def cut (x : Fin n → Space d) (s : Fin n → ℝ) (H : Fin n → Prop) :=
  ∑ i, ∑ j, if H i ↔ H j then 0 else s i * s j / ‖x i - x j‖

private def move (A B : Config n) (H : Fin n → Prop) : Config n :=
  Finset.univ.filter fun i => if H i then i ∈ B else i ∈ A

private lemma occ_move (A B : Config n) (H : Fin n → Prop) (i : Fin n) :
    occ (move A B H) i = if H i then occ B i else occ A i := by
  by_cases hi : H i <;> simp [occ, move, hi]

private lemma difference (x : Fin n → Space d) (A B : Config n) (H : Fin n → Prop) :
    cost x A + cost x B - (cost x (move A B H) + cost x (move B A H)) =
      cut x (fun i => occ A i - occ B i) H / 2 := by
  unfold cost cut
  rw [← add_div, ← add_div, ← sub_div]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp
  by_cases hi : H i <;> by_cases hj : H j <;>
    simp [he, occ_move, hi, hj] <;> ring

private def atom (A : Config n) (t : ℝ) (S : Config n) := if S = A then t else 0

private def trade (p : Config n → ℝ) (A B C D : Config n) (t : ℝ) (S : Config n) :=
  p S + atom C t S + atom D t S - atom A t S - atom B t S

private lemma average_trade (p : Config n → ℝ) (A B C D : Config n) (t : ℝ)
    (f : Config n → ℝ) :
    average (trade p A B C D t) f =
      average p f + t * ((f C + f D) - (f A + f B)) := by
  simp [average, trade, atom, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul]
  ring

private lemma exchange (x : Fin n → Space d) (p : Config n → ℝ) (hp : law p)
    (hopt : ∀ q : Config n → ℝ, law q →
      (∀ i, average q (fun A => occ A i) = average p (fun A => occ A i)) →
      average p (cost x) ≤ average q (cost x))
    {A B : Config n} (hA : 0 < p A) (hB : 0 < p B) (H : Fin n → Prop) :
    cut x (fun i => occ A i - occ B i) H ≤ 0 := by
  let t := min (p A) (p B) / 2
  have ht : 0 < t := half_pos (lt_min hA hB)
  let q := trade p A B (move A B H) (move B A H) t
  have hq : law q := by
    constructor
    · intro S
      have hsub (C : Config n) (hc : 2 * t ≤ p C) : atom C t S ≤ p S / 2 := by
        unfold atom
        split
        · subst S; linarith
        · exact div_nonneg (hp.1 S) (by norm_num)
      have hadd (C : Config n) : 0 ≤ atom C t S := by unfold atom; split <;> positivity
      unfold q trade
      have hmin : 2 * t = min (p A) (p B) := mul_div_cancel₀ _ (by norm_num)
      linarith [hsub A (hmin.trans_le (min_le_left _ _)),
        hsub B (hmin.trans_le (min_le_right _ _)), hadd (move A B H), hadd (move B A H)]
    · simpa only [average, mul_one, sub_self, mul_zero, add_zero, hp.2] using
        average_trade p A B (move A B H) (move B A H) t (fun _ => 1)
  have hm (i : Fin n) : average q (fun S => occ S i) = average p (fun S => occ S i) := by
    unfold q
    rw [average_trade]
    by_cases hi : H i <;> simp [occ_move, hi, add_comm]
  have ho := hopt q hq hm
  unfold q at ho
  rw [average_trade, le_add_iff_nonneg_right] at ho
  have h := nonneg_of_mul_nonneg_right ho ht
  linarith [difference x A B H]

/-- Integrating over the offset weighs a separated pair by its projected length. -/
private lemma layer (a b c : ℝ) :
    let f : ℝ → ℝ := fun t => if t ≤ a ↔ t ≤ b then 0 else c
    Integrable f volume ∧ (∫ t, f t) = c * |a - b| := by
  intro f
  have e : f = (Set.Ioc (min a b) (max a b)).indicator (fun _ => c) := by
    ext t
    simp only [f, Set.indicator, Set.mem_Ioc, min_lt_iff, le_max_iff]
    by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;>
      simp [ha, hb, ← not_le]
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const ?_), ?_⟩
  · simp [Real.volume_Ioc]
  · rw [integral_indicator_const c measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul,
      max_eq_left (sub_nonneg.mpr (min_le_max ..)), mul_comm]
    rcases le_total a b with h|h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private def projected (x : Fin n → Space d) (s : Fin n → ℝ) (v : Space d) : ℝ :=
  ∑ i, ∑ j, s i * s j / ‖x i - x j‖ * |⟪v, x i - x j⟫|

private lemma sweep (x : Fin n → Space d) (s : Fin n → ℝ) (v : Space d) :
    let f := fun t : ℝ => cut x s (fun i => t ≤ ⟪v, x i⟫)
    Integrable f volume ∧ (∫ t, f t) = projected x s v := by
  intro f
  have h (i j : Fin n) := layer ⟪v, x i⟫ ⟪v, x j⟫ (s i * s j / ‖x i - x j‖)
  unfold f cut projected
  constructor
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (h i j).1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (h i j).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right]
  exact (h i j).2

private lemma offset_zero (x : Fin n → Space d) (s : Fin n → ℝ)
    (hc : ∀ H, cut x s H ≤ 0) (v : Space d) (hv : projected x s v = 0)
    (t : ℝ) (ht : ∀ i, ⟪v, x i⟫ ≠ t) : cut x s (fun i => t ≤ ⟪v, x i⟫) = 0 := by
  let f := fun r : ℝ => cut x s (fun i => r ≤ ⟪v, x i⟫)
  have hn : 0 ≤ᵐ[volume] (fun r => -f r) :=
    Eventually.of_forall fun _ => neg_nonneg.mpr (hc _)
  have he : ∀ᵐ r ∂volume, -f r = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn (sweep x s v).1.neg).mp (by
      rw [integral_neg, show (∫ r, f r) = 0 from (sweep x s v).2.trans hv, neg_zero])
  have hstay : ∀ᶠ r in 𝓝 t, ∀ i, r ≤ ⟪v, x i⟫ ↔ t ≤ ⟪v, x i⟫ := by
    refine eventually_all.mpr fun i => ?_
    rcases (ht i).lt_or_gt with h | h
    · exact (eventually_mem_set.mpr (Ioi_mem_nhds h)).mono fun r hr =>
        iff_of_false (not_le_of_gt hr) (not_le_of_gt h)
    · exact (eventually_mem_set.mpr (Iio_mem_nhds h)).mono fun r hr =>
        iff_of_true (le_of_lt hr) h.le
  change f t = 0
  by_contra h
  have hne : {r | ¬ -f r = 0} ∈ 𝓝 t := by
    refine hstay.mono fun r hr => ?_
    have e : f r = f t := congrArg (cut x s) (funext fun i => propext (hr i))
    exact fun hz => h (e.symm.trans (neg_eq_zero.mp hz))
  exact (volume.measure_pos_of_mem_nhds hne).ne' (ae_iff.mp he)

/-- A rotation-invariant average with positive weight on the unit sphere. -/
private def bump (v : Space d) : ℝ := max 0 (2 - ‖v‖)

private lemma bump_cont : Continuous (bump (d := d)) :=
  continuous_const.max (continuous_const.sub continuous_norm)

private lemma bump_comp : HasCompactSupport (bump (d := d)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2)
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hv (max_eq_left (sub_nonpos.mpr h.le))

private def moment (e : Space d) : ℝ := ∫ v, bump v * |⟪v, e⟫|

private lemma moment_pos {e : Space d} (he : ‖e‖ = 1) : 0 < moment e := by
  apply (bump_cont.mul (continuous_id.inner continuous_const).abs
    ).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact bump_comp.mul_right
  · exact fun v => mul_nonneg (le_max_left _ _) (abs_nonneg _)
  · norm_num [bump, real_inner_self_eq_norm_sq, he]

private lemma moment_eq {e z : Space d} (h : ‖e‖ = ‖z‖) : moment e = moment z := by
  let R := (Submodule.span ℝ {e - z})ᗮ.reflection
  have hz : R e = z := Submodule.reflection_sub h
  unfold moment
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun v => bump v * |⟪v, z⟫|)]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    simp only [bump, R.norm_map, ← hz, R.inner_map_map]

private lemma scale_moment {e : Space d} (he : ‖e‖ = 1) (z : Space d) (hz : z ≠ 0) :
    moment z = ‖z‖ * moment e := by
  have h : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  rw [← moment_eq (h.trans he.symm)]
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_left_comm, ← mul_assoc ‖z‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]

/-- The factor of distance cancels the Coulomb denominator off the diagonal. -/
private lemma mean_projected (x : Fin n → Space d) (s : Fin n → ℝ)
    (hx : Function.Injective x) {e : Space d} (he : ‖e‖ = 1) :
    (∫ v, bump v * projected x s v) = ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) * moment e := by
  have hi (i j : Fin n) : Integrable (fun v =>
      bump v * (s i * s j / ‖x i - x j‖ * |⟪v, x i - x j⟫|)) volume :=
    (bump_cont.mul (continuous_const.mul (continuous_id.inner continuous_const).abs)
      ).integrable_of_hasCompactSupport bump_comp.mul_right
  have hdiag : ∑ i, s i ^ 2 = ∑ i, ∑ j, if i = j then s i * s j else 0 := by
    simp [sq]
  rw [hdiag, sq, Finset.sum_mul]
  simp only [projected, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp
  have hne := sub_ne_zero.mpr (hx.ne hij)
  simp only [ite_eq_right hij, sub_zero, mul_left_comm (bump _) (s i * s j / ‖x i - x j‖),
    integral_const_mul]
  change _ * moment (x i - x j) = _
  rw [scale_moment he _ hne, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

private lemma projection_bound (hd : 1 ≤ d) (x : Fin n → Space d) (s : Fin n → ℝ)
    (hx : Function.Injective x) (hc : ∀ H, cut x s H ≤ 0) :
    (∑ i, s i) ^ 2 ≤ ∑ i, s i ^ 2 ∧
    ((∑ i, s i) ^ 2 = ∑ i, s i ^ 2 → ∀ v : Space d, ‖v‖ = 1 → projected x s v = 0) := by
  let e : Space d := PiLp.single 2 ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hp (v : Space d) : projected x s v ≤ 0 := by
    rw [← (sweep x s v).2]
    exact integral_nonpos (fun _ => hc _)
  have hnon : (fun v => bump v * projected x s v) ≤ 0 :=
    fun v => mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hp v)
  have hi := mean_projected x s hx he
  constructor
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
      (hi.symm.trans_le (integral_nonpos hnon)) (moment_pos he))
  intro h v hv
  by_contra hn
  have hcont : Continuous (projected x s) := by
    unfold projected
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.inner continuous_const).abs
  have hpos : 0 < ∫ u, -(bump u * projected x s u) :=
    (bump_cont.mul hcont).neg.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := v) (bump_comp.mul_right.neg) (fun u => neg_nonneg.mpr (hnon u))
      (by norm_num [bump, hv, hn])
  rw [integral_neg, hi, h, sub_self, zero_mul, neg_zero] at hpos
  exact lt_irrefl _ hpos

open CoulombFluctuations CoulombFluctuations.Proofs

private lemma dot_coord (u v : Space d) : vecDot u.ofLp v.ofLp = ⟪u, v⟫ := by
  simp only [vecDot, PiLp.inner_apply, Real.inner_apply]

private lemma dist_coord (u v : Space d) : vecDist u.ofLp v.ofLp = ‖u - v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [vecDist, vecDistSq, Real.norm_eq_abs, sq_abs]
  rfl

private lemma separated {a b t : ℝ} (ha : a ≠ t) (hb : b ≠ t) :
    (a - t) * (b - t) < 0 ↔ ¬ (t ≤ a ↔ t ≤ b) := by
  rw [mul_neg_iff, sub_neg, sub_neg, sub_pos, sub_pos]
  rcases ha.lt_or_gt with ha|ha <;> rcases hb.lt_or_gt with hb|hb <;>
    simp [ha, hb, ha.not_gt, hb.not_gt, ha.not_ge, hb.not_ge, ha.le, hb.le]

/-- Compare the two conventions for counting crossings on an avoiding hyperplane. -/
private lemma twice_cross (x : Fin n → Space d) (s : Fin n → ℝ) (v : Space d)
    (t : ℝ) (ht : ∀ i, ⟪v, x i⟫ ≠ t) :
    cut x s (fun i => t ≤ ⟪v, x i⟫) =
      2 * crossSum (fun i => (x i).ofLp) s v.ofLp t := by
  let f := fun i j : Fin n =>
    if i.val < j.val ∧ (⟪v, x i⟫ - t) * (⟪v, x j⟫ - t) < 0 then
      s i * s j / ‖x i - x j‖ else 0
  have he : crossSum (fun i => (x i).ofLp) s v.ofLp t = ∑ i, ∑ j, f i j := by
    simp only [crossSum, dot_coord, dist_coord, f]
  have he' : crossSum (fun i => (x i).ofLp) s v.ofLp t = ∑ i, ∑ j, f j i :=
    he.trans Finset.sum_comm
  rw [two_mul, show crossSum (fun i => (x i).ofLp) s v.ofLp t +
      crossSum (fun i => (x i).ofLp) s v.ofLp t = _ from congrArg₂ (· + ·) he he']
  simp only [cut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [f, h, h.not_gt, separated (ht i) (ht j)]
  · subst j
    simp [f]
  · simp [f, h, h.not_gt, mul_comm (s j) (s i), mul_comm (⟪v, x j⟫ - t) (⟪v, x i⟫ - t),
      norm_sub_rev (x j) (x i), separated (ht i) (ht j)]

private lemma strict_signed (hd : 1 ≤ d) (x : Fin n → Space d) (s : Fin n → ℝ)
    (hx : Function.Injective x) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hc : ∀ H, cut x s H ≤ 0) :
    (∑ i, s i) ^ 2 ≤ (n : ℝ) ∧ (2 ≤ n → (∑ i, s i) ^ 2 < (n : ℝ)) := by
  have hs2 : ∑ i, s i ^ 2 = (n : ℝ) := by
    have h (i : Fin n) : s i ^ 2 = 1 := by rcases hs i with h|h <;> norm_num [h]
    simp [h]
  obtain ⟨hle, hzero⟩ := projection_bound hd x s hx hc
  rw [hs2] at hle hzero
  refine ⟨hle, fun hm => hle.lt_of_ne fun heq => ?_⟩
  have hinj : Function.Injective (fun i => (x i).ofLp) :=
    (WithLp.ofLp_injective 2).comp hx
  apply (hyperplane_sweep_to_collinear_cancel hd hm _ s hinj hs ?_).2
  intro ν t hν ht
  let v : Space d := WithLp.toLp 2 ν
  have hv : ‖v‖ = 1 := by
    change vecDot v.ofLp v.ofLp = 1 at hν
    rw [dot_coord, real_inner_self_eq_norm_sq] at hν
    nlinarith [norm_nonneg v]
  have ht' (i : Fin n) : ⟪v, x i⟫ ≠ t := by rw [← dot_coord]; exact ht i
  have hz := offset_zero x s hc v (hzero heq v hv) t ht'
  rw [twice_cross x s v t ht'] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private def active (s : Fin n → ℝ) : Config n := Finset.univ.filter (fun i => s i ≠ 0)

private def site (s : Fin n → ℝ) (k : Fin (active s).card) : Fin n :=
  ((active s).equivFin.symm k).val

private lemma reindex (s f : Fin n → ℝ) (hf : ∀ i, s i = 0 → f i = 0) :
    (∑ k, f (site s k)) = ∑ i, f i := by
  let T := active s
  calc
    _ = ∑ i : T, f i.val := T.equivFin.symm.sum_comp (fun i => f i.val)
    _ = ∑ i ∈ T, f i := (Finset.sum_subtype T (p := (· ∈ T)) (fun _ => Iff.rfl) f).symm
    _ = ∑ i, f i := Finset.sum_subset (Finset.subset_univ T) fun i _ hi =>
      hf i (by simpa [T, active] using hi)

private lemma restrict_cut (x : Fin n → Space d) (s : Fin n → ℝ)
    (hc : ∀ H, cut x s H ≤ 0) (H : Fin (active s).card → Prop) :
    cut (x ∘ site s) (s ∘ site s) H ≤ 0 := by
  let K := Function.extend (site s) H (fun _ => False)
  have hinj : Function.Injective (site s) := Subtype.val_injective.comp
    (active s).equivFin.symm.injective
  have hK (k) : K (site s k) = H k := hinj.extend_apply _ _ _
  apply le_trans _ (hc K)
  let F := fun i j => if K i ↔ K j then (0 : ℝ) else s i * s j / ‖x i - x j‖
  have h (i) : (∑ k, F i (site s k)) = ∑ j, F i j :=
    reindex s _ fun j hj => by simp [F, hj]
  have hsum := reindex s (fun i => ∑ j, F i j) (fun i hi => by simp [F, hi])
  have he := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h (site s k))).trans hsum
  simp only [F, hK] at he
  exact he.le

private lemma sum_occ (A : Config n) : ∑ i, occ A i = A.card := by
  simp [occ]

/-- Delete the common sites. On the remaining sites the labels are all ±1. -/
private lemma pair_bound (hd : 1 ≤ d) (x : Fin n → Space d) (hx : Function.Injective x)
    (A B : Config n) (hc : ∀ H, cut x (fun i => occ A i - occ B i) H ≤ 0)
    (hab : 2 ≤ A.card + B.card) :
    ((B.card : ℤ) - A.card) ^ 2 ≤ (A.card : ℤ) + B.card - 2 := by
  let s := fun i => occ A i - occ B i
  have hinj : Function.Injective (site s) := Subtype.val_injective.comp
    (active s).equivFin.symm.injective
  have hs (k : Fin (active s).card) : (s ∘ site s) k = 1 ∨ (s ∘ site s) k = -1 := by
    have h : s (site s k) ≠ 0 := (Finset.mem_filter.mp
      ((active s).equivFin.symm k).property).2
    change s (site s k) = 1 ∨ s (site s k) = -1
    generalize site s k = i at h ⊢
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [s, occ, ha, hb] at h ⊢
  have hm : ((active s).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    rw [← sum_occ A, ← sum_occ B, ← Finset.sum_add_distrib]
    unfold active
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [s, occ, ha, hb]
  have hsum : (∑ k, (s ∘ site s) k) = (A.card : ℝ) - B.card := by
    rw [show (∑ k, (s ∘ site s) k) = ∑ i, s i from reindex s s (fun _ h => h)]
    simp only [s, Finset.sum_sub_distrib, sum_occ]
  obtain ⟨hle, hlt⟩ := strict_signed hd (x ∘ site s) (s ∘ site s)
    (hx.comp hinj) hs (restrict_cut x s hc)
  rw [hsum] at hle hlt
  apply strict_bound_and_triangular_exclusion.1 _ _ hab
  have hreal : ((B.card : ℝ) - A.card) ^ 2 < (A.card : ℝ) + B.card := by
    rw [sub_sq_comm]
    by_cases h : 2 ≤ (active s).card
    · exact (hlt h).trans_le hm
    · exact hle.trans_lt (by exact_mod_cast (show (active s).card < A.card + B.card by omega))
  exact_mod_cast hreal

private lemma weighted_bounds (p : Config n → ℝ) (hp : law p) (l u : ℝ)
    (h : ∀ A, 0 < p A → l ≤ A.card ∧ (A.card : ℝ) ≤ u) :
    l ≤ mean p ∧ mean p ≤ u ∧ variance p ≤ (u - mean p) * (mean p - l) := by
  have hmin (A) : p A * l ≤ p A * A.card := by
    rcases (hp.1 A).eq_or_lt with h0|ha
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (h A ha).1 ha.le
  have hmax (A) : p A * A.card ≤ p A * u := by
    rcases (hp.1 A).eq_or_lt with h0|ha
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (h A ha).2 ha.le
  have hvar (A) : p A * ((A.card : ℝ) - mean p) ^ 2 ≤
      p A * A.card * (u + l - 2 * mean p) + p A * (mean p ^ 2 - u * l) := by
    rcases (hp.1 A).eq_or_lt with h0|ha
    · rw [← h0]; simp
    · have hn := mul_nonneg ha.le (mul_nonneg
        (sub_nonneg.mpr (h A ha).1) (sub_nonneg.mpr (h A ha).2))
      linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mean, average, ← Finset.sum_mul, hp.2, one_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  · simpa only [mean, average, ← Finset.sum_mul, hp.2, one_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmax i)
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvar i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp.2, one_mul] at hsum
    exact hsum.trans_eq (show mean p * (u + l - 2 * mean p) + (mean p ^ 2 - u * l) =
      (u - mean p) * (mean p - l) by ring)

private lemma endpoints (p : Config n → ℝ) (hp : law p) :
    ∃ L U, 0 < p L ∧ 0 < p U ∧
      ∀ A, 0 < p A → L.card ≤ A.card ∧ A.card ≤ U.card := by
  let T := Finset.univ.filter fun A => 0 < p A
  have hn : T.Nonempty := by
    by_contra hempty
    have h (A) : p A ≤ 0 := le_of_not_gt fun ha =>
      hempty ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    exact not_lt_of_ge (Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i))
      (hp.2.symm ▸ zero_lt_one)
  obtain ⟨L, hL, hl⟩ := T.exists_min_image Finset.card hn
  obtain ⟨U, hU, hu⟩ := T.exists_max_image Finset.card hn
  refine ⟨L, U, (Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hU).2, fun A ha => ?_⟩
  have ha' : A ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  exact ⟨hl A ha', hu A ha'⟩

end CoulombPlan
end

@[expose] public section
noncomputable section
namespace CoulombPlan
variable {n d : ℕ}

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
  obtain ⟨L, U, hL, hU, hbounds⟩ := endpoints p hp
  have bounds (A) (ha : 0 < p A) :
      (L.card : ℝ) ≤ A.card ∧ (A.card : ℝ) ≤ U.card := by exact_mod_cast hbounds A ha
  obtain ⟨hl, hu, hvar⟩ := weighted_bounds p hp L.card U.card bounds
  have htwo : 2 ≤ U.card := by
    have h : (1 : ℝ) < U.card := hN.trans_le hu
    exact_mod_cast h
  have hpair (A B) (ha : 0 < p A) (hb : 0 < p B) :=
    pair_bound hd x hx A B (exchange x p hp hopt ha hb)
  have pos (A) (ha : 0 < p A) : 0 < A.card := by
    have h := hpair A U ha hU (by omega)
    by_contra! hzero
    rw [show A.card = 0 by omega] at h
    push_cast at h
    have hu2 : (2 : ℤ) ≤ U.card := by exact_mod_cast htwo
    nlinarith
  have strict (A B) (ha : 0 < p A) (hb : 0 < p B) :=
    hpair A B ha hb (by have := pos A ha; have := pos B hb; omega)
  have he : ((U.card : ℝ) - L.card) ^ 2 ≤ (U.card : ℝ) + L.card - 2 := by
    rw [add_comm (U.card : ℝ)]
    exact_mod_cast strict L U hL hU
  have hdia := (CoulombFluctuations.Proofs.strict_bound_and_triangular_exclusion.2.2
    L.card U.card (mean p) (hbounds L hL).2 hl hu hN he).1
  refine ⟨pos, ?_, ?_, ?_⟩
  · intro A B ha hb
    obtain ⟨ha₁, ha₂⟩ := bounds A ha
    obtain ⟨hb₁, hb₂⟩ := bounds B hb
    exact ⟨strict A B ha hb, le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hdia⟩
  · intro j hj A B ha hb hA hB
    have h := strict A B ha hb
    rw [hA, hB] at h
    exact (CoulombFluctuations.Proofs.strict_bound_and_triangular_exclusion.2.1 j hj).2 h
  · apply CoulombFluctuations.Proofs.sharp_variance_bounds_and_attainment.2.1
      (L.card : ℤ) (U.card : ℤ) (mean p) (variance p) _ _ hN
    all_goals push_cast
    all_goals assumption

end CoulombPlan
