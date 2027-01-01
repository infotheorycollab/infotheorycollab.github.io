import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongDecoderCap
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverDistortion

/-! A radially bounded sequence at an achievable compression point. -/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- At an operational compression point with strong distortion at most one,
choose actual finite codes with positive block sizes, strictly compressed
bandwidths tending to the specified ratio, and capped strong distortion. -/
theorem achievableRegion2_exists_compressionCodeSequence {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hb : b < 1) (hD1 : D1 ≤ 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b) :
    ∃ (k n : ℕ → ℕ) (code : ∀ m, JsccCode 2 P (noisePair N1 N2) (k m) (n m))
      (ρ D1Seq D2Seq : ℕ → ℝ),
      (∀ m, 0 < n m ∧ n m < k m ∧ (code m).IsRadiallyBounded (ρ m) ∧
        (code m).distortion 0 ≤ D1Seq m ∧ D1Seq m ≤ 1 ∧
        p2pLimit P N1 ((n m : ℝ) / (k m : ℝ)) ≤ D1Seq m ∧
        (code m).distortion 1 ≤ D2Seq m ∧ 0 < D2Seq m) ∧
      Tendsto (fun m => (n m : ℝ) / (k m : ℝ)) atTop (𝓝 b) ∧
      Tendsto D1Seq atTop (𝓝 D1) ∧ Tendsto D2Seq atTop (𝓝 D2) := by
  let ε (m : ℕ) := min ((1 - b) / 2) (1 / ((m : ℝ) + 1))
  have hε (m : ℕ) : 0 < ε m := lt_min (by linarith) (by positivity)
  have hLim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun m => (hε m).le) (fun m => min_le_right _ _) <|
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hD2 : 0 < D2 := hAch.1 1
  let a (m : ℕ) := min 1 (D1 + 2 * ε m)
  let d (m : ℕ) := D2 + 2 * ε m
  have hEach (m : ℕ) : ∃ (k n : ℕ) (code : JsccCode 2 P (noisePair N1 N2) k n) (ρ : ℝ),
      0 < n ∧ n < k ∧ code.IsRadiallyBounded ρ ∧
        code.distortion 0 ≤ a m ∧ a m ≤ 1 ∧
        p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ a m ∧ code.distortion 1 ≤ d m ∧
        0 < d m ∧ |(n : ℝ) / (k : ℝ) - b| < ε m := by
    obtain ⟨k, n, hk, hn, code, hRatio, hDist⟩ := hAch.2 (ε m) (hε m)
    obtain ⟨ρ, bounded, hRadial, h0, h1⟩ := lemma1_clipping_reduction hk code (hε m)
    obtain ⟨reduced, hRedRad, hRed0, hRed1⟩ := bounded.exists_strongDistortion_capped hk hRadial
    have hBk : (n : ℝ) / (k : ℝ) < 1 := by
      have hUpper := (abs_lt.mp hRatio).2
      have hGap : ε m ≤ (1 - b) / 2 := min_le_left _ _
      linarith only [hUpper, hGap, hb]
    have hnk : n < k := Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hk)).mp hBk)
    have hOrig0 : code.distortion 0 ≤ D1 + ε m := by simpa [distPair] using hDist 0
    have hOrig1 : code.distortion 1 ≤ D2 + ε m := by simpa [distPair] using hDist 1
    have hRedD1 : reduced.distortion 0 ≤ a m := by
      rw [hRed0]
      exact min_le_min_left 1 (h0.trans (by linarith only [hOrig0]))
    refine ⟨k, n, reduced, ρ, hn, hnk, hRedRad, hRedD1, min_le_left _ _, ?_, ?_,
      by dsimp [d]; linarith only [hD2, hε m], hRatio⟩
    · exact (reduced.p2pLimit_le_distortion hk hn hP 0 (by simpa [noisePair] using hN1)).trans hRedD1
    · rw [hRed1]
      exact h1.trans (by dsimp [d]; linarith only [hOrig1])
  choose k n code ρ hEach using hEach
  refine ⟨k, n, code, ρ, a, d, fun m => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hn, hnk, hρ, h0, h0le, h0ge, h1, h1p, _⟩ := hEach m
    exact ⟨hn, hnk, hρ, h0, h0le, h0ge, h1, h1p⟩
  · refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' (Eventually.of_forall fun m => ?_) hLim)
    obtain ⟨_, _, _, _, _, _, _, _, hRatio⟩ := hEach m
    rw [Real.norm_eq_abs]
    exact hRatio.le
  · have hConst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hAdd : Tendsto (fun m => D1 + 2 * ε m) atTop (𝓝 (D1 + 2 * 0)) :=
      tendsto_const_nhds.add (hLim.const_mul 2)
    simpa only [a, mul_zero, add_zero, min_eq_right hD1] using hConst.min hAdd
  · have hAdd : Tendsto (fun m => D2 + 2 * ε m) atTop (𝓝 (D2 + 2 * 0)) :=
      tendsto_const_nhds.add (hLim.const_mul 2)
    simpa only [d, mul_zero, add_zero] using hAdd

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
