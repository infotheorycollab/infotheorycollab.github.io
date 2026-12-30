import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSupportOverlap
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSmallOverlapRate
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarTail
import Mathlib.Analysis.SpecificLimits.Basic

/-! Simplify finite overlap bounds and sum the resulting geometric tails. -/

noncomputable section

open Filter
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem lengthTwo_overlap_ratio_le {n m b : ℕ} (hm : m < n) (hb : b ≤ m) :
    (m.choose b : ℝ) ^ 2 / (n.choose b : ℝ) ≤
      (((m : ℝ) ^ 2) / ((n : ℝ) - (m : ℝ))) ^ b := by
  have hRatio := choose_ratio_le_pow (d := m) (t := n) (j := b) (hb.trans hm.le)
  have hDen : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  have hB : (n : ℝ) - (m : ℝ) ≤ ((n + 1 - b : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hm.le]
    exact_mod_cast (show n - m ≤ n + 1 - b by omega)
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hReplace : (m : ℝ) / ((n + 1 - b : ℕ) : ℝ) ≤ (m : ℝ) / ((n : ℝ) - (m : ℝ)) :=
    div_le_div_of_nonneg_left hm0 hDen hB
  have hChoose : (m.choose b : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast Nat.choose_le_pow m b
  calc
    _ = (m.choose b : ℝ) * ((m.choose b : ℝ) / (n.choose b : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ b * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) ^ b := by
      exact mul_le_mul hChoose (hRatio.trans (pow_le_pow_left₀ (by positivity) hReplace _)) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc, ← pow_two]

theorem lengthTwo_geometric_sum_le_of_ge (I : Finset ℕ) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hI : ∀ i ∈ I, k ≤ i) :
    ∑ i ∈ I, r ^ i ≤ 2 * r ^ k := by
  let offset (i : ℕ) := i - k
  have hInj : Set.InjOn offset (I : Set ℕ) := by
    intro i hi j hj h
    have h₁ := hI i hi
    have h₂ := hI j hj
    change i - k = j - k at h
    omega
  have hBound : r < 1 := by linarith only [hr']
  have hs := summable_geometric_of_lt_one hr hBound
  have hSum : (∑ j ∈ I.image offset, r ^ j) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hBound]
    exact hs.sum_le_tsum _ (fun _ _ => pow_nonneg hr _)
  calc
    _ = ∑ i ∈ I, r ^ k * r ^ offset i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_add, Nat.add_sub_of_le (hI i hi)]
    _ = r ^ k * (∑ j ∈ I.image offset, r ^ j) := by rw [Finset.mul_sum, Finset.sum_image hInj]
    _ ≤ r ^ k * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hSum (pow_nonneg hr _)
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
      rw [← one_div, div_le_iff₀ (sub_pos.mpr hBound)]
      linarith only [hr']

theorem lengthTwo_geometric_overlap_sum_le (I : Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hI : ∀ i ∈ I, 2 ≤ i) :
    ∑ i ∈ I, r ^ i ≤ 2 * r ^ 2 :=
  lengthTwo_geometric_sum_le_of_ge I 2 hr hr' hI

/-- The sum of the small-overlap ratios from two through 95 percent of
the order is uniformly bounded by the printed power of the tournament order. -/
theorem eventually_lengthTwo_smallOverlap_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℕ,
      (∀ b ∈ I, 2 ≤ b ∧ (b : ℝ) ≤ (19 / 20 : ℝ) * (m n : ℝ)) →
      (∑ b ∈ I, (((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ))) ^ b * (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4)) ≤
        2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_lengthTwo_smallOverlap_term_le hm,
    hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hTerm hSmall I hI
  let r := (n : ℝ) ^ (-(1 / 40 : ℝ))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPow (b : ℕ) : r ^ b = (n : ℝ) ^ (-(b : ℝ) / 40) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  calc
    _ ≤ ∑ b ∈ I, r ^ b := Finset.sum_le_sum fun b hb => (hTerm b (hI b hb).2).trans_eq (hPow b).symm
    _ ≤ 2 * r ^ 2 := lengthTwo_geometric_overlap_sum_le I (by positivity) hSmall fun b hb => (hI b hb).1
    _ = _ := by rw [hPow 2]; norm_num

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
