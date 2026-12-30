import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CanonicalPairEntropy

/-! Conditional joint block entropy for the causal relay channel. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory InfoTheory.Bridge MimoIcConstantDof RdpFisherWassersteinLaw

variable {n M : ℕ}

private def pairedGaussianCost (p : OutputPair n) : ℝ :=
  blockReferenceCost unitGaussianCost p.1 + blockReferenceCost unitGaussianCost p.2

private theorem measurable_pairedGaussianCost : Measurable (pairedGaussianCost (n := n)) := by
  have h : Measurable (blockReferenceCost unitGaussianCost : (Fin n → ℝ) → ℝ) := by
    unfold blockReferenceCost
    exact Finset.measurable_sum _ fun i _ ↦ measurable_unitGaussianCost.comp (measurable_pi_apply i)
  exact (h.comp measurable_fst).add (h.comp measurable_snd)

/-- Each message's unit-Gaussian reference entropy equals the joint differential
entropy given by the triangular causal transformation. -/
private theorem outputLaw_reference_entropy (code : RelayCode n M) (a b : ℝ) (m : Fin M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let P := code.outputsLaw a b m
    let Q := (awgnNoise n 1).prod (awgnNoise n 1)
    (∫ p, pairedGaussianCost p ∂P) - (klDiv P Q).toReal =
      (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
  intro P Q
  let V := (volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ))
  let d (z : Fin n → ℝ) := ∏ i : Fin n, gaussianPdf1D 1 (z i)
  let q (p : OutputPair n) := d p.1 * d p.2
  have hD : Measurable d := Finset.measurable_prod _ fun _ _ ↦ by unfold gaussianPdf1D; fun_prop
  have hDpos (z : Fin n → ℝ) : 0 < d z := Finset.prod_pos fun i _ ↦ gaussianPdf1D_pos zero_lt_one (z i)
  have hQ : Q = V.withDensity (fun p ↦ ENNReal.ofReal (q p)) := by
    have hW : awgnNoise n 1 = volume.withDensity (fun z ↦ ENNReal.ofReal (d z)) :=
      awgnNoise_eq_withDensity_gaussianPdf1D zero_lt_one
    have : SigmaFinite (volume.withDensity (fun z ↦ ENNReal.ofReal (d z))) := by rw [← hW]; infer_instance
    dsimp only [Q, V]
    rw [hW, prod_withDensity_eq volume volume hD.ennreal_ofReal hD.ennreal_ofReal]
    congr 1
    funext p
    exact (ENNReal.ofReal_mul (hDpos p.1).le).symm
  have hq : Measurable q := (hD.comp measurable_fst).mul (hD.comp measurable_snd)
  have hqPos (p : OutputPair n) : 0 < q p := mul_pos (hDpos p.1) (hDpos p.2)
  have hLogD (z : Fin n → ℝ) : -Real.log (d z) = blockReferenceCost unitGaussianCost z := by
    unfold d blockReferenceCost
    rw [Real.log_prod (fun i _ ↦ (gaussianPdf1D_pos zero_lt_one (z i)).ne'), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [log_gaussianPdf1D zero_lt_one]
    unfold unitGaussianCost
    simp only [mul_one]
    ring
  have hLog (p : OutputPair n) : -Real.log (q p) = pairedGaussianCost p := by
    unfold q pairedGaussianCost
    rw [Real.log_mul (hDpos p.1).ne' (hDpos p.2).ne', ← hLogD, ← hLogD]
    ring
  have hInt : Integrable (fun z ↦ -Real.log (q z)) P := by
    simp_rw [hLog]
    unfold pairedGaussianCost blockReferenceCost
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).1).add
        (integrable_finsetSum _ fun i _ ↦
          integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).2)
  have hKL : klDiv P Q ≠ ⊤ := code.outputsLaw_kl_finite_of_power a b m hPow
  have hCan := canonical_entropy_eq_positive_reference V Q q hq hqPos hQ P hKL hInt
  simp_rw [hLog] at hCan
  have hAV : P ≪ V := (klDiv_ne_top_iff.mp hKL).1.trans
    (hQ ▸ withDensity_absolutelyContinuous _ _)
  have hSame : canonicalDensityEntropy V P = entropyRelativeTo P V := by
    unfold canonicalDensityEntropy entropyRelativeTo
    rw [← integral_rnDeriv_smul hAV]
    rfl
  rw [← hCan, hSame]
  exact (code.outputsLaw_entropy a b m).2

/-- Joint entropy of both outputs conditional on the uniform code message,
with the exact Gaussian normalization in nats. -/
theorem relay_joint_conditional_entropy (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := (awgnNoise n 1).prod (awgnNoise n 1)
    let μ := (uniformFin hM).toMeasure
    let J := (μ.prod Q).map (fun p ↦ (p.1, code.outputs a b p.1 p.2))
    conditionalReferenceEntropy J Q pairedGaussianCost = (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
  intro Q μ J
  have hOut := code.measurable_outputs_on_message a b
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hOut).aemeasurable).mpr inferInstance
  have hFst : J.fst = μ := by
    dsimp only [J]
    rw [Measure.fst_map_prodMk₀ measurable_fst.aemeasurable hOut.aemeasurable]
    exact Measure.fst_prod
  have hKL : conditionalReferenceKL J Q ≠ ⊤ := by
    rw [conditionalReferenceKL, hFst]
    exact code.joint_outputsLaw_kl_finite a b hM hPow
  have hInt (m : Fin M) : Integrable pairedGaussianCost (code.outputsLaw a b m) := by
    unfold pairedGaussianCost blockReferenceCost
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).1).add
      (integrable_finsetSum _ fun i _ ↦
        integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).2)
  have hCost : Integrable pairedGaussianCost J.snd := by
    dsimp only [J]
    rw [Measure.snd_map_prodMk₀ measurable_fst.aemeasurable hOut.aemeasurable]
    exact (integrable_map_measure measurable_pairedGaussianCost.aestronglyMeasurable hOut.aemeasurable).mpr
      (code.outputs_marginal_integrable a b hM pairedGaussianCost measurable_pairedGaussianCost hInt)
  have hDis : J = J.fst ⊗ₘ code.outputsKernel a b := by
    rw [hFst]
    exact code.joint_outputsLaw_eq_compProd a b hM
  have hCond := eq_condKernel_of_measure_eq_compProd (code.outputsKernel a b) hDis
  rw [conditionalReferenceEntropy_eq_kernel_integral J Q pairedGaussianCost measurable_pairedGaussianCost hCost hKL]
  have hVal : (fun m ↦ (∫ y, pairedGaussianCost y ∂J.condKernel m) - (klDiv (J.condKernel m) Q).toReal) =ᵐ[J.fst]
      fun _ ↦ (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
    filter_upwards [hCond] with m hm
    change (∫ y, pairedGaussianCost y ∂J.condKernel m) - (klDiv (J.condKernel m) Q).toReal = _
    rw [← hm, code.outputsKernel_apply a b m]
    exact code.outputLaw_reference_entropy a b m hPow
  rw [integral_congr_ae hVal, integral_const]
  simp

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
