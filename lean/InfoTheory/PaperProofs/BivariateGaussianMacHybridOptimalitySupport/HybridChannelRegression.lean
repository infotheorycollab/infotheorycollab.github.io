import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridSchemeCovariance
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ReadoutRegression
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridSourceRegression
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianPairInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSideInformation

/-! Exact Gaussian residuals for the individual channel-rate conditions. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters

open GaussianRelayFinitePowerCapacity (mutualInformation conditionalMutualInformation)

theorem aux_other_regression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    Nonempty (GaussianScalarRegression (stdGaussian HybridSample)
        (s.aux ρ (1 - i)) (s.aux ρ i)) := by
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  let sel : Fin 2 → Fin 3 := ![i.castSucc, (1 - i).castSucc]
  let M := O.submatrix sel id
  have hInj : Function.Injective sel := by
    fin_cases i <;> decide
  have hPos : (M * Mᵀ).PosDef := by
    have h := hybrid_received_covariance_posDef ρ (s.q 0) (s.q 1)
      (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    exact h.submatrix hInj
  obtain ⟨r, -⟩ := gaussian_readout_regression_on_one M hPos.diag_pos hPos.det_pos
  exact ⟨r⟩

theorem aux_other_output_regression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    let G := O * Oᵀ
    ∃ r : GaussianScalarRegression (stdGaussian HybridSample)
        (fun z => (s.aux ρ (1 - i) z, s.output ρ z)) (s.aux ρ i),
      r.variance = G.det / auxiliaryOutputMinor G (1 - i) := by
  intro O G
  let e : Fin 3 ≃ Fin 3 := if i = 0 then Equiv.refl _ else Equiv.swap 0 1
  let rows := O.submatrix e id
  have h0 : e 0 = i.castSucc := by fin_cases i <;> rfl
  have h1 : e 1 = (1 - i).castSucc := by fin_cases i <;> rfl
  have h2 : e 2 = 2 := by fin_cases i <;> rfl
  have hG := hybrid_received_covariance_posDef ρ (s.q 0) (s.q 1)
    (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  have hEq : rows * rowsᵀ = G.submatrix e e := rfl
  have hPos : (rows * rowsᵀ).PosDef := hEq.symm ▸ hG.submatrix e.injective
  have hPred : 0 < (rows * rowsᵀ) 1 1 * (rows * rowsᵀ) 2 2 -
      (rows * rowsᵀ) 1 2 * (rows * rowsᵀ) 2 1 := by
    have h := (hPos.submatrix (Fin.succ_injective 2)).det_pos
    rw [Matrix.det_fin_two] at h
    exact h
  obtain ⟨r, hr⟩ := gaussian_readout_regression_on_two rows hPred hPos.det_pos
  have hDet : (rows * rowsᵀ).det = G.det := by rw [hEq, Matrix.det_submatrix_equiv_self]
  have hMinor : (rows * rowsᵀ) 1 1 * (rows * rowsᵀ) 2 2 -
      (rows * rowsᵀ) 1 2 * (rows * rowsᵀ) 2 1 = auxiliaryOutputMinor G (1 - i) := by
    rw [hEq]
    simp only [Matrix.submatrix_apply, h1, h2, auxiliaryOutputMinor]
  have hTarget : (fun z => gaussianReadouts rows z 0) = s.aux ρ i := by
    funext z
    simp only [gaussianReadouts_eval, rows, Matrix.submatrix_apply, h0, id_eq, aux, receiver, O]
  have hPredictors : (fun z => (gaussianReadouts rows z 1, gaussianReadouts rows z 2)) =
      fun z => (s.aux ρ (1 - i) z, s.output ρ z) := by
    funext z
    simp only [gaussianReadouts_eval, rows, Matrix.submatrix_apply, h1, h2, id_eq, aux, output,
      receiver, O]
  rw [hDet, hMinor] at hr
  rw [← hPredictors, ← hTarget]
  exact ⟨r, hr⟩

theorem aux_output_regression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    let G := O * Oᵀ
    ∃ r : GaussianScalarRegression (stdGaussian HybridSample) (s.output ρ) (s.aux ρ i),
      r.variance = auxiliaryOutputMinor G i / G 2 2 := by
  intro O G
  let sel : Fin 2 → Fin 3 := ![i.castSucc, 2]
  let M := O.submatrix sel id
  have hInj : Function.Injective sel := by fin_cases i <;> decide
  have hPos : (M * Mᵀ).PosDef := by
    have h := hybrid_received_covariance_posDef ρ (s.q 0) (s.q 1)
      (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    exact h.submatrix hInj
  have hDet : (M * Mᵀ).det = auxiliaryOutputMinor G i := by
    rw [Matrix.det_fin_two]
    rfl
  obtain ⟨r, hr⟩ := gaussian_readout_regression_on_one M hPos.diag_pos hPos.det_pos
  rw [hDet] at hr
  exact ⟨r, hr⟩

theorem individual_rate_of_covariance (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2)
    (hVar :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      (O * Oᵀ).det / auxiliaryOutputMinor (O * Oᵀ) (1 - i) < 1) :
    s.individualSource ρ i ≠ ⊤ ∧ s.individualChannel ρ i ≠ ⊤ ∧
      (s.individualSource ρ i).toReal < (s.individualChannel ρ i).toReal := by
  let μ := stdGaussian HybridSample
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  let S := fun z => source ρ z i
  let A := s.aux ρ i
  let B := s.aux ρ (1 - i)
  let Y := s.output ρ
  have hS : Measurable S := (measurable_pi_apply i).comp (gaussianReadouts_measurable _)
  have hA : Measurable A := (measurable_pi_apply i.castSucc).comp (gaussianReadouts_measurable O)
  have hB : Measurable B := (measurable_pi_apply (1 - i).castSucc).comp (gaussianReadouts_measurable O)
  have hY : Measurable Y := (measurable_pi_apply 2).comp (gaussianReadouts_measurable O)
  obtain ⟨base⟩ := aux_other_regression s ρ i
  let sourceReg := sourceAuxRegression s ρ i
  obtain ⟨outputReg, hOutput⟩ := aux_other_output_regression s ρ i
  change (O * Oᵀ).det / auxiliaryOutputMinor (O * Oᵀ) (1 - i) < 1 at hVar
  change outputReg.variance = (O * Oᵀ).det / auxiliaryOutputMinor (O * Oᵀ) (1 - i) at hOutput
  have hStrict : outputReg.variance < sourceReg.variance := by
    change outputReg.variance < 1
    exact lt_of_eq_of_lt hOutput hVar
  have hs := scalar_regression_conditionalInformation μ hS hB hA base sourceReg
  have hy := scalar_regression_conditionalInformation μ hY hB hA base outputReg
  have h := scalar_conditionalInformation_lt_of_variance μ hS hY hB hA
    base sourceReg outputReg hStrict
  change conditionalMutualInformation μ A S B ≠ ⊤ ∧
    conditionalMutualInformation μ A Y B ≠ ⊤ ∧
    (conditionalMutualInformation μ A S B).toReal < (conditionalMutualInformation μ A Y B).toReal
  rw [conditionalInformation_comm μ hA hS hB, conditionalInformation_comm μ hA hY hB]
  exact ⟨hs.1, hy.1, (ENNReal.toReal_lt_toReal hs.1 hy.1).mpr h⟩

theorem sum_rate_residual_formulas (s : GaussianHybridParameters) (ρ : ℝ) :
    let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    let G := O * Oᵀ
    s.sumSource ρ ≠ ⊤ ∧ s.sumChannel ρ ≠ ⊤ ∧
      ∃ M : ℝ, 0 < M ∧ (s.sumSource ρ).toReal = (1 / 2 : ℝ) * Real.log M ∧
        (s.sumChannel ρ).toReal = (1 / 2 : ℝ) * Real.log (M / (G.det / G 2 2)) := by
  intro O G
  let μ := stdGaussian HybridSample
  let S := fun z : HybridSample => (source ρ z 0, source ρ z 1)
  let A := s.aux ρ 0
  let B := s.aux ρ 1
  let Y := s.output ρ
  have hS : Measurable S :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).comp (gaussianReadouts_measurable _)
  have hA : Measurable A := (measurable_pi_apply 0).comp (gaussianReadouts_measurable O)
  have hB : Measurable B := (measurable_pi_apply 1).comp (gaussianReadouts_measurable O)
  have hY : Measurable Y := (measurable_pi_apply 2).comp (gaussianReadouts_measurable O)
  have hG := hybrid_received_covariance_posDef ρ (s.q 0) (s.q 1)
    (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  have hALaw : μ.map A = gaussianReal 0 (G 0 0).toNNReal := gaussian_readout_scalar_law O 0
  obtain ⟨marginal⟩ := aux_other_regression s ρ 1
  obtain ⟨r, hR⟩ := aux_output_regression s ρ 0
  obtain ⟨t, hT⟩ := aux_other_output_regression s ρ 1
  have hU := gaussian_pair_information μ hS hA hB hG.diag_pos hALaw
    (sourcePairAuxRegression s ρ 0) marginal (sourcePairOtherAuxRegression s ρ 1)
  have hC := gaussian_pair_information μ hY hA hB hG.diag_pos hALaw r marginal t
  have hSource : s.sumSource ρ = mutualInformation μ S (fun z => (A z, B z)) :=
    mutualInformation_comm μ hS (hA.prodMk hB)
  have hChannel : s.sumChannel ρ = mutualInformation μ Y (fun z => (A z, B z)) :=
    mutualInformation_comm μ hY (hA.prodMk hB)
  have hMinor : auxiliaryOutputMinor G 0 ≠ 0 := by
    intro he
    rw [he, zero_div] at hR
    exact r.variance_pos.ne' hR
  have hRatio : r.variance * t.variance = G.det / G 2 2 := by
    rw [hR, hT]
    change auxiliaryOutputMinor G 0 / G 2 2 * (G.det / auxiliaryOutputMinor G 0) = _
    field_simp [hMinor, (hG.diag_pos : 0 < G 2 2).ne']
  rw [hSource, hChannel]
  refine ⟨hU.1, hC.1, G 0 0 * marginal.variance, mul_pos hG.diag_pos marginal.variance_pos, ?_, ?_⟩
  · simpa only [sourcePairAuxRegression, sourcePairOtherAuxRegression, mul_one, div_one] using hU.2
  · rw [hC.2, hRatio]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters
