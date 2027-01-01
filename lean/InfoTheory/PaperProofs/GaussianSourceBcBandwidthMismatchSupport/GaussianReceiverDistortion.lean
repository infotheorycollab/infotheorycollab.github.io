import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverInformation

/-! The point-to-point distortion limit for every physical receiver. -/

noncomputable section

open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Combining the Gaussian source and channel converses bounds the
distortion of each actual finite-block physical decoder. -/
theorem JsccCode.p2pLimit_le_distortion {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (j : Fin K) (hN : 0 < N j) :
    p2pLimit P (N j) ((n : ℝ) / (k : ℝ)) ≤ code.distortion j := by
  let D := code.distortion j
  have hD : 0 < D := code.distortion_pos hk j hN
  have hRd := code.receiverRateDistortion hk j hN (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨hFin, hCap⟩ := code.receiverInformation_le_capacity hn hP.le j hN
    (one_ne_zero : (1 : ℝ) ≠ 0)
  have hI : (k : ℝ) / 2 * log (1 / D) ≤ (n : ℝ) / 2 * log (1 + P / N j) :=
    ((ENNReal.ofReal_le_iff_le_toReal hFin).mp hRd).trans hCap
  rw [log_div one_ne_zero hD.ne', log_one, zero_sub] at hI
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hBase : 0 < 1 + P / N j := by positivity
  apply (log_le_log_iff (p2pLimit_pos hP hN) hD).mp
  unfold p2pLimit
  rw [log_rpow hBase]
  apply (mul_le_mul_iff_left₀ hk₀).mp
  have hCancel : ((n : ℝ) / (k : ℝ)) * log (1 + P / N j) * (k : ℝ) =
      (n : ℝ) * log (1 + P / N j) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hk₀.ne']
  rw [neg_mul, neg_mul, hCancel]
  linarith only [hI]

/-- The finite-block Gaussian point-to-point bound persists at the
operational bandwidth ratio and distortion limit. -/
theorem achievableRegionK_distortion_ge_p2pLimit {K : ℕ} {P b : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) {D : Fin K → ℝ} (hD : D ∈ AchievableRegionK P N b)
    (j : Fin K) (hN : 0 < N j) : p2pLimit P (N j) b ≤ D j := by
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hε (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hEps : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hApprox (m : ℕ) : ∃ b' : ℝ,
      |b' - b| < ε m ∧ p2pLimit P (N j) b' ≤ D j + ε m := by
    obtain ⟨k, n, hk, hn, code, hRatio, hDist⟩ := hD.2 (ε m) (hε m)
    exact ⟨(n : ℝ) / (k : ℝ), hRatio, (code.p2pLimit_le_distortion hk hn hP j hN).trans (hDist j)⟩
  choose bSeq hRatio hDist using hApprox
  have hB : Tendsto bSeq atTop (𝓝 b) := by
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' (Eventually.of_forall fun m => ?_) hEps)
    rw [Real.norm_eq_abs]
    exact (hRatio m).le
  have hCont : Continuous (p2pLimit P (N j)) := by
    unfold p2pLimit
    exact (Real.continuous_const_rpow (by positivity : (1 + P / N j) ≠ 0)).comp continuous_neg
  have hLimit := hCont.continuousAt.tendsto.comp hB
  have hTarget : Tendsto (fun m => D j + ε m) atTop (𝓝 (D j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hEps
  exact le_of_tendsto_of_tendsto hLimit hTarget (Eventually.of_forall hDist)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
