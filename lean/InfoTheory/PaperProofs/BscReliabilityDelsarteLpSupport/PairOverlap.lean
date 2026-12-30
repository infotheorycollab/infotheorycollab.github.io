import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.HistogramCollision

/-!
# Pair likelihoods on the two disagreement classes

Matching output histograms in the two orientations of disagreement make the
two likelihoods equal. The geometric-mean product law then gives a lower bound
on their overlap.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private def geometricWeight {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (y : Y) : ℝ :=
  Real.sqrt (W.P0 y * W.P1 y)

private theorem paired_min_of_equal_histograms {Y : Type*} [Fintype Y] [DecidableEq Y]
    (W : BinaryDMC Y) {m : ℕ} {u v : Fin m → Y} (h : outputHistogram u = outputHistogram v) :
    min ((∏ i, W.P0 (u i)) * ∏ i, W.P1 (v i)) ((∏ i, W.P1 (u i)) * ∏ i, W.P0 (v i)) =
      (∏ i, geometricWeight W (u i)) * ∏ i, geometricWeight W (v i) := by
  rw [← prod_eq_of_outputHistogram_eq h W.P0, ← prod_eq_of_outputHistogram_eq h W.P1,
    ← prod_eq_of_outputHistogram_eq h (geometricWeight W)]
  rw [mul_comm (∏ i, W.P1 (u i)) (∏ i, W.P0 (u i)), min_self,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← pow_two, geometricWeight, Real.sq_sqrt (mul_nonneg (W.P0_nonneg _) (W.P1_nonneg _))]

/-- The overlap of the swapped product laws on two equal-size classes
is at least the Bhattacharyya product times the histogram collision bound. -/
theorem paired_product_overlap_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    (W : BinaryDMC Y) (anchor : Y) (m : ℕ) (hz : 0 < W.zCoeff) :
    W.zCoeff ^ (2 * m) / ((m : ℝ) + 1) ^ (Fintype.card Y - 1) ≤
      ∑ u : Fin m → Y, ∑ v : Fin m → Y,
        min ((∏ i, W.P0 (u i)) * ∏ i, W.P1 (v i)) ((∏ i, W.P1 (u i)) * ∏ i, W.P0 (v i)) := by
  let q (y : Y) := geometricWeight W y / W.zCoeff
  have hq : ∑ y, q y = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hz.ne'
  have hProd (u : Fin m → Y) :
      (∏ i, geometricWeight W (u i)) = W.zCoeff ^ m * ∏ i, q (u i) := by
    calc
      _ = ∏ i, W.zCoeff * q (u i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [q]
        field_simp [hz.ne']
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTilt (u v : Fin m → Y) :
      (∏ i, geometricWeight W (u i)) * ∏ i, geometricWeight W (v i) =
        W.zCoeff ^ (2 * m) * ((∏ i, q (u i)) * ∏ i, q (v i)) := by
    rw [hProd u, hProd v, two_mul, pow_add]
    ring
  calc
    _ = (1 / ((m : ℝ) + 1) ^ (Fintype.card Y - 1)) * W.zCoeff ^ (2 * m) := by ring
    _ ≤ (∑ u : Fin m → Y, ∑ v : Fin m → Y,
        if outputHistogram u = outputHistogram v then (∏ i, q (u i)) * ∏ i, q (v i) else 0) *
        W.zCoeff ^ (2 * m) :=
      mul_le_mul_of_nonneg_right (outputHistogram_collision_lower anchor m q hq) (pow_nonneg hz.le _)
    _ = ∑ u : Fin m → Y, ∑ v : Fin m → Y,
        if outputHistogram u = outputHistogram v then
          (∏ i, geometricWeight W (u i)) * ∏ i, geometricWeight W (v i) else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : outputHistogram u = outputHistogram v
      · rw [ite_eq_left h, ite_eq_left h, hTilt, mul_comm]
      · simp [h]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases h : outputHistogram u = outputHistogram v
      · rw [ite_eq_left h, paired_min_of_equal_histograms W h]
      · rw [ite_eq_right h]
        exact le_min
          (mul_nonneg (Finset.prod_nonneg fun i _ => W.P0_nonneg (u i))
            (Finset.prod_nonneg fun i _ => W.P1_nonneg (v i)))
          (mul_nonneg (Finset.prod_nonneg fun i _ => W.P1_nonneg (u i))
            (Finset.prod_nonneg fun i _ => W.P0_nonneg (v i)))

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
