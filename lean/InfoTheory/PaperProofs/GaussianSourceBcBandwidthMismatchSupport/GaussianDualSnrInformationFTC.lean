import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalInformationContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian

/-! The finite-SNR integral of channel MMSE on the actual two-SNR slice. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Mutual information of the actual packed source and strong output through
the two-SNR diagonal auxiliary channel. -/
def dualSnrDiagonalJointInformation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) : ℝ :=
  diagonalGaussianJointInformation (code.prob.map (dualSnrDiagonalInput code)) (diagSnrVec k n t s)

/-- Increasing the actual channel SNR gives n channel-coordinate
derivatives whose sum equals half the unnormalized channel MMSE. -/
theorem hasDerivAt_dualSnrDiagonalJointInformation_s {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (dualSnrDiagonalJointInformation code t)
      ((k : ℝ) / 2 * dualSnrChannelMmse code t s) s := by
  let γ := diagSnrVec k n t s
  let ν := code.prob.map (dualSnrDiagonalInput code)
  let B := dualSnrChannelCovariance code t s
  let μ := dualSnrMeasure code
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (j : Fin (k + n)) : MemLp (fun u : Fin (k + n) → ℝ => u j) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code j)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  have hPos (j : Fin (k + n)) : 0 < γ j := by
    unfold γ diagSnrVec
    split <;> assumption
  have hPath : HasDerivAt (diagSnrVec k n t) (diagSnrVec k n 0 1) s := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j.val < k
    · simpa only [diagSnrVec, if_pos hj] using hasDerivAt_const s t
    · simp only [diagSnrVec, if_neg hj]
      exact hasDerivAt_id s
  have h := hasDerivAt_diagonalGaussianJointInformation_along ν hPrior ha hExp hPos hPath
  have hDiag (j : Fin n) : diagonalGaussianExpectedVariance ν γ (Fin.natAdd k j) =
      ∫ ω, B ω j j ∂μ := by
    have hRaw : (∫ ω, dualSnrDiagonalCovariance code γ ω (Fin.natAdd k j) (Fin.natAdd k j) ∂μ) =
        diagonalGaussianExpectedVariance ν γ (Fin.natAdd k j) :=
      dualSnrDiagonalCovariance_integral_diag_eq_observationVariance code γ (Fin.natAdd k j)
    exact hRaw.symm.trans (integral_congr_ae (ae_of_all _ fun ω =>
      (dualSnrDiagonalCovariance_slice_blocks code t s ω).2.1 j j))
  have hG := dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num)
  have hInt (j : Fin n) : Integrable (fun ω => B ω j j) μ :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code t s) j j (hG j) (hG j)).integrable
      (by norm_num)
  change HasDerivAt (dualSnrDiagonalJointInformation code t)
    (∑ i, diagonalGaussianExpectedVariance ν γ i / 2 * diagSnrVec k n 0 1 i) s at h
  have hValue : (∑ i, diagonalGaussianExpectedVariance ν γ i / 2 * diagSnrVec k n 0 1 i) =
      (k : ℝ) / 2 * dualSnrChannelMmse code t s := by
    simp only [Fin.sum_univ_add, diagSnrVec_left, diagSnrVec_right, mul_zero, mul_one,
      Finset.sum_const_zero, zero_add, hDiag, ← Finset.sum_div, ← integral_finsetSum _ (fun j _ => hInt j)]
    change (∫ ω, (B ω).trace ∂μ) / 2 = (k : ℝ) / 2 * ((∫ ω, (B ω).trace ∂μ) / (k : ℝ))
    field_simp [Nat.cast_ne_zero.mpr hk.ne'] <;> ring
  exact hValue ▸ h

set_option maxHeartbeats 1800000 in
/-- For a fixed positive source SNR, the change from zero channel SNR to R
is exactly the integral of the corresponding channel MMSE. -/
theorem dualSnrDiagonalJointInformation_difference_eq_integral {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    dualSnrDiagonalJointInformation code t R - dualSnrDiagonalJointInformation code t 0 =
      (k : ℝ) / 2 * ∫ s in Ioc (0 : ℝ) R, dualSnrChannelMmse code t s := by
  let L := max t R
  let ν := code.prob.map (dualSnrDiagonalInput code)
  have hL : 0 ≤ L := ht.le.trans (le_max_left _ _)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (j : Fin (k + n)) : MemLp (fun u : Fin (k + n) → ℝ => u j) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code j)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  have hPath : Continuous (diagSnrVec k n t) := by
    apply continuous_pi
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro l
      simpa only [diagSnrVec_left] using (continuous_const : Continuous (fun _ : ℝ => t))
    · intro l
      simp only [diagSnrVec_right]
      exact continuous_id
  have hMaps : MapsTo (diagSnrVec k n t) (Icc 0 R) {γ | ∀ j, γ j ≤ L} := by
    intro s hs j
    refine Fin.addCases ?_ ?_ j
    · intro l
      simpa only [diagSnrVec_left] using (le_max_left t R)
    · intro l
      simpa only [diagSnrVec_right] using hs.2.trans (le_max_right t R)
  have hCont : ContinuousOn (dualSnrDiagonalJointInformation code t) (Icc 0 R) := by
    change ContinuousOn (diagonalGaussianJointInformation ν ∘ diagSnrVec k n t) (Icc 0 R)
    exact (continuousOn_diagonalGaussianJointInformation ν hPrior ha hL hExp).comp hPath.continuousOn hMaps
  let path (s : ℝ) := (t, s)
  have hPathCont : ContinuousOn path (Icc 0 R) := (continuous_const.prodMk continuous_id).continuousOn
  have hPathMaps : MapsTo path (Icc 0 R) (Icc 0 L ×ˢ Icc 0 L) :=
    fun _ hs => ⟨⟨ht.le, le_max_left _ _⟩, ⟨hs.1, hs.2.trans (le_max_right _ _)⟩⟩
  have hGCont : ContinuousOn (dualSnrChannelMmse code t) (Icc 0 R) := by
    change ContinuousOn ((fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) ∘ path) (Icc 0 R)
    exact (dualSnrMmse_continuousOn code hP hN hρ hL).2.comp hPathCont hPathMaps
  have hGInt : IntervalIntegrable (fun s => (k : ℝ) / 2 * dualSnrChannelMmse code t s) volume 0 R :=
    (hGCont.const_mul ((k : ℝ) / 2)).intervalIntegrable_of_Icc hR
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hCont
    (fun s hs => hasDerivAt_dualSnrDiagonalJointInformation_s code hk hP hN hρ ht hs.1) hGInt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR] at hFtc
  exact hFtc.symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
