import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.MaxBound
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianBox

/-! The explicit parameters printed in the paper: smaller degrees than in `ExplicitDegrees`, from
the same two-variable entropy bound. -/

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

-- This linter reduces the types of hypotheses and would try to evaluate the finite sums.
set_option linter.constructorNameAsVariable false

/-- **Nine communities in graphs**, average degree `8282`. The hypothesis is a finite inequality
certified by outward-rounded arithmetic. -/
theorem recovery_graph_nine_8282
    (h : Real.log (9 : ℕ) < likelihoodRate 2 9 9010 8191 + maxSurpriseSum 2 9 2000 9010 8191) :
    ksRatio 2 9 9010 8191 = 8281 / 8282 ∧ WeakRecovery 2 9 9010 8191 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

/-- **Ten communities in graphs**, average degree `626`. The hypothesis is a finite inequality
certified by outward-rounded arithmetic. -/
theorem recovery_graph_ten_626
    (h : Real.log (10 : ℕ) < likelihoodRate 2 10 851 601 + maxSurpriseSum 2 10 300 851 601) :
    ksRatio 2 10 851 601 = 625 / 626 ∧ WeakRecovery 2 10 851 601 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 300) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

/-- **Four communities in 3-uniform hypergraphs**, average degree `55113`. The hypothesis is a
finite inequality certified by outward-rounded arithmetic. -/
theorem recovery_three_four_55113
    (h : Real.log (4 : ℕ) < likelihoodRate 3 4 57603 54947 +
      maxSurpriseSum 3 4 4500 57603 54947) :
    ksRatio 3 4 57603 54947 = 55112 / 55113 ∧ WeakRecovery 3 4 57603 54947 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 4500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

/-- The Gaussian box bound for every `d ≥ 2`. It depends on `d` only through the mean `μ`, so the
case `d = 2` follows from the case `d = 3`. -/
theorem gaussian_box_lower_bound_two_le (d q N : ℕ) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hN : 0 < N) (K₀ B : ℝ) (hK : 0 < K₀) (hB : 0 < B) :
    let μ := K₀ * (q : ℝ) ^ (d - 1) / (d - 1 : ℕ)
    let δ := gridStep B N * Real.sqrt μ
    (∑ t : Fin q → Fin N, (∏ i, normalBinMass B N (t i).val) *
      boxEntropy (gaussianLogits μ (fun i => gridMidpoint B N (t i).val)) δ) ≤
      gaussianEntropy q μ := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h3 := gaussian_box_lower_bound 3 q N le_rfl hq hN (2 * K₀ / q) B (by positivity) hB
    have e : 2 * K₀ / q * (q : ℝ) ^ (3 - 1) / ((3 - 1 : ℕ) : ℝ) =
        K₀ * (q : ℝ) ^ (2 - 1) / ((2 - 1 : ℕ) : ℝ) := by
      norm_num
      field_simp
    simp only [e] at h3
    exact h3
  · exact gaussian_box_lower_bound d q N h hq hN K₀ B hK hB

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
