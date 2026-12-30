import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRisk
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianResidualLaw

/-! Boundary continuity of the actual source and channel MMSEs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The source MMSE and channel MMSE on the actual two-SNR Gaussian sample. -/
def dualSnrSourceMmse {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) : ℝ :=
  (∫ ω, (dualSnrSourceCovariance code t s ω).trace ∂dualSnrMeasure code) / (k : ℝ)

def dualSnrChannelMmse {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) : ℝ :=
  (∫ ω, (dualSnrChannelCovariance code t s ω).trace ∂dualSnrMeasure code) / (k : ℝ)

/-- Both normalized MMSEs are jointly continuous on every bounded
nonnegative SNR rectangle for a radially bounded code. -/
theorem dualSnrMmse_continuousOn {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {L : ℝ} (hL : 0 ≤ L) :
    ContinuousOn (fun p : ℝ × ℝ => dualSnrSourceMmse code p.1 p.2) (Icc 0 L ×ˢ Icc 0 L) ∧
      ContinuousOn (fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) (Icc 0 L ×ˢ Icc 0 L) := by
  let ν := code.prob.map (dualSnrDiagonalInput code)
  let γ (p : ℝ × ℝ) := diagSnrVec k n p.1 p.2
  let D (p : ℝ × ℝ) := dualSnrDiagonalCovariance code (γ p)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (i : Fin (k + n)) : MemLp (fun x : Fin (k + n) → ℝ => x i) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code i)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  have hγ : Continuous γ := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [γ, diagSnrVec_left] using (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    · intro j
      simpa only [γ, diagSnrVec_right] using (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have hMap : MapsTo γ (Icc 0 L ×ˢ Icc 0 L) {γ' | ∀ i, γ' i ≤ L} := by
    intro p hp i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [γ, diagSnrVec_left] using hp.1.2
    · intro j
      simpa only [γ, diagSnrVec_right] using hp.2.2
  have hCoord (i : Fin (k + n)) :
      ContinuousOn (fun p => ∫ ω, D p ω i i ∂dualSnrMeasure code) (Icc 0 L ×ˢ Icc 0 L) := by
    have h := (continuousOn_diagonalGaussian_expectedVariance ν i hPrior ha hL hExp).comp
      hγ.continuousOn hMap
    refine h.congr ?_
    intro p _
    exact dualSnrDiagonalCovariance_integral_diag_eq_observationVariance code (γ p) i
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hG := dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num)
  have hSourceInt (p : ℝ × ℝ) (i : Fin k) :
      Integrable (fun ω => dualSnrSourceCovariance code p.1 p.2 ω i i) (dualSnrMeasure code) :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code p.1 p.2) i i (hS i) (hS i)).integrable
      (by norm_num)
  have hChannelInt (p : ℝ × ℝ) (i : Fin n) :
      Integrable (fun ω => dualSnrChannelCovariance code p.1 p.2 ω i i) (dualSnrMeasure code) :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code p.1 p.2) i i (hG i) (hG i)).integrable
      (by norm_num)
  constructor
  · have h := (continuousOn_finsetSum Finset.univ fun i _ => hCoord (Fin.castAdd n i)).div_const (k : ℝ)
    refine h.congr fun p _ => ?_
    unfold dualSnrSourceMmse
    congr 1
    change (∫ ω, ∑ i, dualSnrSourceCovariance code p.1 p.2 ω i i ∂dualSnrMeasure code) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hSourceInt p i)]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (dualSnrDiagonalCovariance_slice_blocks code p.1 p.2 ω).1 i i |>.symm
  · have h := (continuousOn_finsetSum Finset.univ fun i _ => hCoord (Fin.natAdd k i)).div_const (k : ℝ)
    refine h.congr fun p _ => ?_
    unfold dualSnrChannelMmse
    congr 1
    change (∫ ω, ∑ i, dualSnrChannelCovariance code p.1 p.2 ω i i ∂dualSnrMeasure code) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hChannelInt p i)]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (dualSnrDiagonalCovariance_slice_blocks code p.1 p.2 ω).2.1 i i |>.symm

private theorem nhdsWithin_gt_zero_le_Icc {L : ℝ} (hL : 0 < L) :
    (𝓝[>] (0 : ℝ)) ≤ 𝓝[Icc 0 L] 0 := by
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)] with s hs₁ hs₂
  exact ⟨(mem_Ioi.mp hs₁).le, (mem_Iio.mp hs₂).le⟩

/-- The normalized source and channel MMSE converge to their actual
zero-channel-SNR values as the channel SNR decreases to zero. -/
theorem dualSnrMmse_tendsto_channelZero {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (dualSnrSourceMmse code t) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹)) ∧
      Tendsto (dualSnrChannelMmse code t) (𝓝[>] 0) (𝓝 (dualSnrChannelMmse code t 0)) := by
  let L := max t 1
  let I := Icc (0 : ℝ) L
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have htI : t ∈ I := ⟨ht, le_max_left _ _⟩
  have hMap : MapsTo (fun s => (t, s)) I (I ×ˢ I) := fun _ hs => ⟨htI, hs⟩
  have hCont : Continuous (fun s : ℝ => (t, s)) := continuous_const.prodMk continuous_id
  have h := dualSnrMmse_continuousOn code hP hN hρ hL.le
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, hL.le⟩
  have hSource := ((h.1.comp hCont.continuousOn hMap) 0 h0).tendsto.mono_left
    (nhdsWithin_gt_zero_le_Icc hL)
  have hChannel := ((h.2.comp hCont.continuousOn hMap) 0 h0).tendsto.mono_left
    (nhdsWithin_gt_zero_le_Icc hL)
  change Tendsto (dualSnrSourceMmse code t) (𝓝[>] 0) (𝓝 (dualSnrSourceMmse code t 0)) at hSource
  rw [show dualSnrSourceMmse code t 0 = (1 + t)⁻¹ from dualSnrSourceMmse_zero code hk ht] at hSource
  exact ⟨hSource, hChannel⟩

/-- With the channel SNR fixed, both normalized MMSEs converge to their
zero-source-SNR values as the source SNR decreases to zero. -/
theorem dualSnrMmse_tendsto_sourceZero {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => dualSnrSourceMmse code t s) (𝓝[>] 0) (𝓝 (dualSnrSourceMmse code 0 s)) ∧
      Tendsto (fun t => dualSnrChannelMmse code t s) (𝓝[>] 0) (𝓝 (dualSnrChannelMmse code 0 s)) := by
  let L := max s 1
  let I := Icc (0 : ℝ) L
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hsI : s ∈ I := ⟨hs, le_max_left _ _⟩
  have hMap : MapsTo (fun t => (t, s)) I (I ×ˢ I) := fun _ ht => ⟨ht, hsI⟩
  have hCont : Continuous (fun t : ℝ => (t, s)) := continuous_id.prodMk continuous_const
  have h := dualSnrMmse_continuousOn code hP hN hρ hL.le
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, hL.le⟩
  exact ⟨((h.1.comp hCont.continuousOn hMap) 0 h0).tendsto.mono_left
      (nhdsWithin_gt_zero_le_Icc hL),
    ((h.2.comp hCont.continuousOn hMap) 0 h0).tendsto.mono_left (nhdsWithin_gt_zero_le_Icc hL)⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
