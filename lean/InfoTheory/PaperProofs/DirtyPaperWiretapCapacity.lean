import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NoiselessCapacity
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalSecrecyConverse
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteConverse
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StrictPower
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianPeakPower
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalODEComparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ConditionalStateBudget
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieConditionalInformation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarPhysicalComparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockEndpointCases
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinaryMixtureKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCoveringMeasure
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapKernelTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapMessageTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapTVError
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LikelihoodPosterior
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodPosterior
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianStateBlock
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealSelectedWord
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealGaussianInput
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianReceiverRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodMean
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalReceiverLikelihood
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealTail
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingRealization
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingDecoder
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalPackingBound
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SecrecyFromTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SecrecySelection
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InteriorEndpoint
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.EstimatorComparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessagePosteriorRisk
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieChain
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MaximalCoupling
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CodebookSelection
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteMessageKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieInformation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateEstimation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianReferenceCost
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateInformationBounds
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateFreeGap
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorRisk
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorInformationBaseline
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorInformationFinite
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorMMSEBaseline
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorProductMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorPowerCoordinates
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StandardBlockNoise
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorLinearMMSE
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LinearEstimatorRisk
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LinearEstimatorAlgebra
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ConditionalIMMSE
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BaselineIntegration
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Binning
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCovering
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CoveringExponent
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCovering
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Benchmark
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Comparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InfiniteState
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Optimizer
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ZeroCapacity

/-! Scalar optimization and finite-block degradation for the Gaussian dirty-paper wiretap channel. -/

open Set
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem benchmark_minCorrelation {v : ℝ} (hv : 0 ≤ v) :
    minCorrelation 1 1 v = v/2 := by
  simp [minCorrelation, max_eq_left hv]

private theorem benchmark_tradeoff_lt {v : ℝ} (hv : v ∈ Icc 0 4) :
    tradeoff 2 (v, minCorrelation 1 1 v) < 1 := by
  have hv0 : 0 ≤ v := hv.1
  have hv2 : 0 ≤ v+2 := by positivity
  have hsq : (v/2 * Real.sqrt (v+2))^2 < (v+1)^2 := by
    rw [mul_pow, Real.sq_sqrt hv2]
    have hk := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv.1 hv2) (sub_nonpos.mpr hv.2)
    nlinarith only [hk]
  have hbound := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  unfold tradeoff
  rw [benchmark_minCorrelation hv.1]
  linarith

private theorem benchmark_phi_low {v : ℝ} (hv : v ∈ Icc 0 2) :
    phi 1 2 (v, minCorrelation 1 1 v) = wiretapRate 1 2 v := by
  have hw : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 0 := by
    have hs : Real.sqrt (v+2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hv.2]⟩
    unfold tradeoff
    rw [benchmark_minCorrelation hv.1]
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hs)]
  have hb : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 1 := hw.trans (by norm_num)
  simp [phi, hb, penalty, max_eq_right hw, wiretapRate, gaussianRate]

/-- The scalar objective under the exact substitution in the benchmark theorem. -/
theorem benchmark_phi_substitution {x : ℝ} (hx : x ∈ Icc 0 (Real.sqrt 6-2)) :
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 = benchmarkBits x := by
  let v := benchmarkV x
  let z := benchmarkZ x
  let g := 2-2*x-x^2
  have h0 : 0 ≤ x := hx.1
  have hhalf : x ≤ 1/2 := hx.2.trans (by
    have h : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith)
  have h2 : 0 ≤ x+2 := by positivity
  have hv2 : 0 ≤ v := by dsimp [v,benchmarkV]; positivity
  have hv4 : v ≤ 4 := by
    have hs := pow_le_pow_left₀ h2 (by linarith [hx.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    dsimp [v,benchmarkV]
    nlinarith only [hs]
  have hsqrt : Real.sqrt (v+2) = x+2 := by
    rw [show v+2 = (x+2)^2 by dsimp [v,benchmarkV]; ring, Real.sqrt_sq_eq_abs, abs_of_nonneg h2]
  let p : ℝ × ℝ := (v, minCorrelation 1 1 v)
  have hw : tradeoff 2 p = z/2 := by
    dsimp [p,tradeoff]
    rw [benchmark_minCorrelation hv2, hsqrt]
    dsimp [z,benchmarkZ]
    ring
  have hz₀ : 0 ≤ z := mul_nonneg hv2 h0
  have Hlt : tradeoff 2 p < 1 := benchmark_tradeoff_lt ⟨hv2,hv4⟩
  have hz₂ : z < 2 := by linarith
  have hden : 0 < 8-4*z := by linarith
  have h4z : 0 < 4-z := by linarith
  let d := z^2/(8-4*z)
  have hd₀ : 0 ≤ d := div_nonneg (sq_nonneg _) hden.le
  have hpen : penalty 2 p = d := by
    unfold penalty
    rw [hw, max_eq_left (by positivity)]
    dsimp [d]
    rw [show 8-4*z = 4*(2-2*(z/2)) by ring, ← div_div]
    congr 1
    ring
  have hQ : 0 < 8-4*z+z^2 := benchmarkQ_pos x
  have heV : (1+v/1)/(1+v/2) = 2*(1+v)/(2+v) := by
    field_simp [show 0 < 2+v by positivity]
  have heD : (1+d/1)/(1+d/2) = 2*(8-4*z+z^2)/(4-z)^2 := by
    have h2den : 0 < (8-4*z)*2 := by positivity
    have hn : 1+d/1 = (8-4*z+z^2)/(8-4*z) := by
      rw [div_one, (eq_div_iff hden.ne')]
      dsimp [d]
      rw [add_mul, div_mul_cancel₀ _ hden.ne']
      ring
    have hd : 1+d/2 = (4-z)^2/((8-4*z)*2) := by
      apply (eq_div_iff h2den.ne').mpr
      dsimp [d]
      rw [div_div, add_mul, div_mul_cancel₀ _ h2den.ne']
      ring
    rw [hn, hd, div_div_div_comm]
    have hc : (8-4*z)/((8-4*z)*2) = (1/2 : ℝ) := by
      rw [← div_div, div_self hden.ne']
    rw [hc]
    field_simp [h4z.ne']
  have hR : ((1+v/1)/(1+v/2))/((1+d/1)/(1+d/2)) = benchmarkRatio x := by
    rw [heV,heD]
    have eV : 2+v = (x+2)^2 := by dsimp [v,benchmarkV]; ring
    have eZ : 4-z = (x+2)*g := by dsimp [z,g,benchmarkZ,benchmarkV,v]; ring
    unfold benchmarkRatio benchmarkP benchmarkQ
    change _ = (1+v)*g^2/(8-4*z+z^2)
    rw [eV,eZ]
    field_simp [hQ.ne',show 0 < x+2 by positivity]
  change phi 1 2 p / Real.log 2 = _
  unfold phi
  rw [ite_eq_left Hlt.le, hpen, wiretapRate_log (by norm_num) (by norm_num) hv2,
    wiretapRate_log (by norm_num) (by norm_num) hd₀, ← sub_div,
    ← Real.log_div (by positivity) (by positivity), hR, benchmarkBits]
  ring

/-- The scalar maximization in Theorem 3, with the exact reported decimal bracket. -/
theorem benchmark_scalar_max {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    benchmarkV x ∈ momentInterval 1 1 ∧
    IsMaxOn (fun v => phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2)
      (momentInterval 1 1) (benchmarkV x) ∧
    (3157933583 / 10^10 : ℝ) <
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 ∧
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 <
      3157933584 / 10^10 := by
  obtain ⟨hx', hm⟩ := benchmark_ratio_unique_max hx hf
  have hI : momentInterval 1 1 = Icc 0 4 := by norm_num [momentInterval]
  have hhalf : Real.sqrt 6-2 ≤ (1/2 : ℝ) := by
    have hs : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hV : benchmarkV x ∈ Icc 0 4 := by
    have hs := pow_le_pow_left₀ (by linarith [hx'.1] : 0 ≤ x+2)
      (by linarith [hx'.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    unfold benchmarkV
    exact ⟨by positivity [hx'.1],by nlinarith only [hs]⟩
  have hbits (y : ℝ) (hy : y ∈ Icc 0 (Real.sqrt 6-2)) : benchmarkBits y ≤ benchmarkBits x := by
    by_cases h : y = x
    · simp [h]
    unfold benchmarkBits
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (benchmarkRatio_pos ⟨hy.1,hy.2.trans hhalf⟩) (hm y hy h).le)
      (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  refine ⟨hI ▸ hV, ?_, ?_⟩
  · intro v hv
    rw [hI] at hv
    change phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2 ≤
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2
    rw [benchmark_phi_substitution hx']
    by_cases hv' : v ≤ 2
    · have h2 : (2 : ℝ) ∈ Icc 0 2 := by norm_num [mem_Icc]
      have hzero : (0 : ℝ) ∈ Icc 0 (Real.sqrt 6-2) := ⟨le_rfl,hx'.1.trans hx'.2⟩
      have he : benchmarkBits 0 = wiretapRate 1 2 2 / Real.log 2 := by
        rw [← benchmark_phi_substitution hzero]
        norm_num [benchmarkV, benchmark_phi_low h2]
      rw [benchmark_phi_low ⟨hv.1,hv'⟩]
      exact (div_le_div_of_nonneg_right (wiretapRate_mono (by norm_num) (by norm_num) hv.1 hv')
        (Real.log_nonneg (by norm_num))).trans (he ▸ hbits 0 hzero)
    · let y := Real.sqrt (v+2)-2
      have hy : y ∈ Icc 0 (Real.sqrt 6-2) := ⟨by
        have hs : (2 : ℝ) ≤ Real.sqrt (v+2) :=
          (Real.le_sqrt (by norm_num) (by linarith [hv.1])).mpr (by linarith)
        dsimp [y]
        linarith, by dsimp [y]; linarith [Real.sqrt_le_sqrt (show v+2 ≤ 6 by linarith [hv.2])]⟩
      have hy' : benchmarkV y = v := by
        dsimp [benchmarkV,y]
        nlinarith only [Real.sq_sqrt (show 0 ≤ v+2 by linarith [hv.1])]
      rw [← hy', benchmark_phi_substitution hy]
      exact hbits y hy
  · rw [benchmark_phi_substitution hx']
    exact benchmark_bits_bracket hx hf

/-- The exact benchmark value is attained by the manuscript's scalar
signalling profile and equals the operational strong secrecy capacity. -/
theorem benchmark_operational_capacity (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    (strongSecrecyCapacity 1 1 1 2).toReal = benchmarkBits x ∧
      (3157933583 / 10^10 : ℝ) < (strongSecrecyCapacity 1 1 1 2).toReal ∧
      (strongSecrecyCapacity 1 1 1 2).toReal < 3157933584 / 10^10 := by
  obtain ⟨hx',_⟩ := benchmark_ratio_unique_max hx hf
  obtain ⟨hv,hm,_,_⟩ := benchmark_scalar_max hx hf
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMax : scalarValue 1 1 1 2 =
      phi 1 2 (benchmarkV x,minCorrelation 1 1 (benchmarkV x)) := by
    refine IsGreatest.csSup_eq ⟨⟨benchmarkV x,hv,rfl⟩,?_⟩
    rintro _ ⟨v,hv',rfl⟩
    exact (div_le_div_iff_of_pos_right hlog).mp (hm hv')
  have hC := finite_strong_capacity_toReal hI (P := 1) (Q := 1) (A := 1) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEq : (strongSecrecyCapacity 1 1 1 2).toReal = benchmarkBits x := by
    rw [hC, show finiteConverseValue 1 1 1 2 = scalarValue 1 1 1 2 by norm_num [finiteConverseValue],
      hMax, benchmark_phi_substitution hx']
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact benchmark_bits_bracket hx hf

/-- The operational strong secrecy capacity has the printed three-regime
limit as the Gaussian state variance tends to infinity. -/
theorem secrecy_capacity_tendsto_infiniteState (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {P A B : ℝ} (hP : 0 < P) (hA : 0 < A) (hAB : A < B) :
    Filter.Tendsto (fun Q => (strongSecrecyCapacity P Q A B).toReal) Filter.atTop
      (𝓝 (if B ≤ P then Real.log (B/A)/(2*Real.log 2)
        else if B < P+2*A then Real.log ((B+P)^2/(4*P*A+(B-P)^2))/(2*Real.log 2)
        else Real.log (1+P/A)/(2*Real.log 2))) := by
  apply (scalarValue_tendsto_infiniteState hP hA hAB).congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with Q hQ
  rw [finite_strong_capacity_toReal hI hP.le hQ.le hA.le (hA.trans hAB).le (.inl hA),
    finiteConverseValue, if_neg (not_or_intro hAB.not_ge hP.ne'), if_neg hQ.ne']

run_cmd do
  for result in #[``noisyMessageLaw_semigroup, ``noisyMessageLaw_eq_map,
      ``blockMutualInformation_noisy_le, ``blockMutualInformation_ne_top,
      ``messageInformation_le_of_noise_order, ``normalized_messageInformation_difference_nonpos,
      ``normalized_outputInformation_difference_nonpos, ``messageInformation_eq_zero_of_zero_power,
      ``feasible_iff, ``minCorrelation_feasible, ``residual_nonneg,
      ``denominator_pos, ``phi_branches_eq, ``continuousOn_phi, ``antitone_phi,
      ``exists_phi_maximizer, ``tradeoff_pos_of_maximizer,
      ``scalarValue_tendsto_infiniteState, ``scalarValue_tendsto_noiseless, ``gaussianRate_mono,
      ``wiretapRate_log, ``wiretapRate_mono, ``continuousOn_gaussianRate, ``mmse_comparison, ``interior_endpoint_comparison,
      ``benchmarkRatio_deriv, ``benchmark_unique_root, ``benchmark_ratio_unique_max,
      ``benchmark_bits_bracket, ``benchmark_phi_substitution, ``benchmark_scalar_max,
      ``blockEquivocation_nonneg_of_uniform, ``blockEquivocation_le_fano,
      ``blockInformationBits_ge_fano_of_uniform, ``blockError_le_one,
      ``blockEquivocation_eq_informationGap, ``normalized_blockInformationBits_gap_le,
      ``normalized_blockEquivocation_le, ``rate_le_blockLeakage_add_fano,
      ``GaussianWiretapBlockCode.informationGap_nonpos, ``GaussianWiretapBlockCode.messageCount_ge_iff,
      ``GaussianWiretapBlockCode.equivocation_le, ``GaussianWiretapBlockCode.weakRate_le,
      ``weakRate_le_of_informationGap, ``equivocationRate_le_of_informationGap,
      ``weakRate_nonpos_of_zeroCapacity, ``equivocationRate_nonpos_of_zeroCapacity,
      ``GaussianWiretapBlockCode.zeroRateCode_exact, ``zero_secrecy_capacities,
      ``scale_noise, ``block_moments,
      ``truncated_ratio_bound, ``soft_covering_bound,
      ``iid_soft_covering,
      ``gaussianIota_pdf, ``gaussian_soft_covering,
      ``benchmark_root_bracket, ``benchmark_parameters,
      ``comparison_denominator, ``comparison_threshold,
      ``GuoShamaiVerdu2005FiniteVectorIMMSE, ``blockGainInformation_regular,
      ``baseline_gap_of_derivative,
      ``blockConditionalInformationProxy_derivative,
      ``blockLinearEstimator_error, ``blockLinearEstimator_optimal,
      ``blockLinearEstimator_expected_error, ``blockLinearEstimator_expected_optimal,
      ``blockGainMMSE_le_rawMomentRisk,
      ``standardBlockNoise_coordinate,
      ``blockPower_coordinate_integrable,
      ``blockGaussianProduct_rawMoments,
      ``blockGainMMSE_le_optimalRawRisk,
      ``blockGainInformation_ne_top,
      ``blockGainInformation_gap_baseline,
      ``measurable_messageKernelKL, ``channelReference_chain, ``finiteMessage_channel_chain, ``messageGainKernel_apply, ``blockGainJoint_compProd, ``messageGainLaw_kernel, ``messageGain_chain, ``messageGain_conditional_integrable, ``messageGain_chain_real, ``messageGainRate_derivative, ``messageGainRate_derivative_bound, ``messageGainRate_gap, ``messageGain_endpoint, ``noisyMessage_baseline_gap,
      ``posterior_coordinate_risk, ``posterior_vector_risk, ``blockPosteriorMean_measurable, ``blockPosteriorMean_optimal, ``blockGainMMSE_eq_posteriorRisk, ``blockGainMMSE_eq_conditionalMean,
      ``stateFree_outputInformation_le, ``zeroState_ae, ``GaussianWiretapBlockCode.stateFree_informationGap, ``stateFree_equivocationRate_le,
      ``sampleGainJoint_map, ``sampleGainJoint_cost, ``stateGainLaw_information,
      ``gaussianRefJoint_change, ``gaussianRefJoint_KL, ``gaussianRefJoint_channel, ``gaussianRefJoint_const,
      ``state_posterior_budget, ``state_estimation_budget, ``gaussian_estimation_risk, ``gain_observation_moments, ``gain_information_upper,
      ``genie_matched_bound, ``sampleGainJoint_shift, ``genie_information_residual, ``genie_information_lower, ``genie_message_bound,
      ``klDiv_le_log_of_domination, ``finite_message_kl_uniform_le,
      ``exists_codebook_error_and_tv, ``secrecy_budget_tendsto_zero,
      ``half_tv_common_part, ``exists_mismatch_eq_half_tv,
      ``gaussian_information_difference, ``shifted_state_output_law, ``genie_input_chain,
      ``messageGainRisk_attained, ``messageObservationJoint_marginals, ``messageObservation_disintegrate, ``messageObservation_posterior, ``messageObservation_risk_sum, ``messageGainRisk_eq_conditionalMean,
      ``message_interior_estimator_comparison, ``finite_estimator_forcing, ``predictor_error_moments, ``estimator_young, ``estimator_young_integral, ``matched_estimator_forces_risk,
      ``message_interior_crossing, ``interiorComparisonCurve_eq, ``interior_matching, ``interiorCurve_derivative, ``interiorCurve_pivot, ``interiorCurve_zero, ``interiorCurve_endpoints, ``message_interior_endpoint,
      ``tvDist_common_conditional_kernel, ``tvDist_same_message,
      ``half_tv_map_le_mismatch, ``event_probability_le_add_half_tv,
      ``half_tv_map_le, ``clipped_experiment_bounds, ``likelihoodPosterior_markov,
      ``likelihoodMarginal_probability, ``likelihoodPosterior_factor,
      ``likelihoodPosterior_uniform_singleton,
      ``gaussian_scalar_likelihood, ``gaussian_block_likelihood, ``gaussianBook_posterior,
      ``gaussianBook_posterior_pdf, ``ComparisonLaw.auxiliary_state_innovation,
      ``ComparisonLaw.auxiliary_gaussian, ``gaussianAffineRows_apply, ``gaussianAffineRows_joint,
      ``ComparisonLaw.auxiliary_state_block, ``ComparisonLaw.auxiliary_state_likelihood,
      ``binaryLabelKL_le_entropy, ``binary_mixture_conditionalKL_bounds,
      ``uniform_message_leakage_le_entropy_tv, ``exists_reliable_secret_codebook_sequence,
      ``coveredOutput_probability, ``expectedTV_eq_coveredOutput_distance,
      ``measurable_selectedWord, ``ideal_selectedWord_law, ``ideal_selectedWord_observation,
      ``ComparisonLaw.ideal_gaussian_input, ``gaussianAffineRows_noisy, ``gaussianAffineRows_likelihood,
      ``gaussian_likelihood_mean, ``ComparisonLaw.receiver_block_likelihood,
      ``packing_miss_exponent, ``gaussianPacking_miss_exponent, ``idealPackingLaw_of_kernel,
      ``packingDecoder_error, ``packingDecoder_measurable, ``gaussian_receiver_packing,
      ``binaryLawMix_probability, ``binaryLawMix_map, ``binary_mixture_kl_chain, ``klDiv_product_replace_output,
      ``message_endpoint_nonpositive_tradeoff, ``phi_eq_genie_of_tradeoff_ge, ``message_endpoint_genie_limited,
      ``comparison_information_threshold, ``comparison_costa_gap, ``comparison_binning_value,
      ``scalar_regression_information, ``ComparisonLaw.coords, ``ComparisonLaw.coordLaw,
      ``ComparisonLaw.form_map, ``ComparisonLaw.orthogonal, ``ComparisonLaw.orthogonal_pair,
      ``ComparisonLaw.residual_variance, ``ComparisonLaw.state_information,
      ``ComparisonLaw.receiver_information, ``ComparisonLaw.signal_variance, ``ComparisonLaw.posterior,
      ``ComparisonLaw.statePairInformation_eq, ``ComparisonLaw.physical_receiver,
      ``ComparisonLaw.physical_threshold, ``ComparisonLaw.physical_binning, ``ComparisonLaw.physical_interior,
      ``gainInputConditionalInformation_eq, ``genie_conditional_input_bound,
      ``state_posterior_conditional_budget,
      ``message_physical_interior_comparison,
      ``idealPackingLaw_true, ``idealPackingLaw_probability, ``idealPackingLaw_rival, ``idealPackingLaw_error, ``gaussianPacking_normalized, ``gaussianPacking_density, ``gaussianPacking_error,
      ``noiselessOffset_measurable, ``noiselessIndex_measurable, ``abs_noiselessOffset_le,
      ``noiselessIndex_offset, ``noiselessModulation_eveInformation,
      ``GaussianWiretapBlockCode.noiselessRateCode, ``GaussianWiretapBlockCode.noiselessRateCode_exact,
      ``noiseless_rate_codes, ``noiseless_secrecy_capacities,
      ``phi_le_scalarValue, ``positiveState_outputInformation_le,
      ``GaussianWiretapBlockCode.positiveState_informationGap,
      ``positiveState_equivocationRate_le, ``positiveState_weakRate_le,
      ``finite_outputInformation_le, ``GaussianWiretapBlockCode.finite_informationGap,
      ``finite_equivocationRate_le, ``finite_weakRate_le, ``finite_secrecy_capacities_le,
      ``exists_strict_power_profile, ``exists_strict_power_below_scalarValue, ``exists_binning_rates,
      ``ComparisonLaw.input_affine_aux, ``ComparisonLaw.input_gaussian,
      ``ComparisonLaw.input_block_gaussian, ``gaussian_peak_outage,
      ``gaussian_binning_codes, ``finite_strong_peak_achievable, ``finite_secrecy_capacities_eq,
      ``operational_outputInformation_le, ``operational_equivocationRate_le,
      ``benchmark_operational_capacity, ``secrecy_capacity_tendsto_infiniteState] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
