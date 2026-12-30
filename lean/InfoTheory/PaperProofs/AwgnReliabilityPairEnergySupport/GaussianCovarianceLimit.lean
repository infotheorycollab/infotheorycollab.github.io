import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSoftMaximum
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianIntegrationByParts

/-! Passage from the smooth likelihood expectation to the actual ML error. -/

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

/-- The smooth likelihood expectations converge to the ML success
probability multiplied by the message count. -/
theorem tendsto_awgn_smooth_likelihood_expectation {n M : ℕ} (hM : 1 ≤ M)
    (x : Fin M → Fin n → ℝ) :
    Tendsto (fun β : ℝ => ∫ z, gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (x i) z)
        ∂awgnRefLaw n 1)
      atTop (𝓝 ((M : ℝ) * (1 - PeML x))) := by
  let μ := awgnRefLaw n 1
  let w (z : Fin n → ℝ) (i : Fin M) := awgnBlockLLR 1 1 (x i) z
  let K := ∑ i, ∑ j, |x i j|
  let E (z : Fin n → ℝ) := Real.exp (K * ∑ j, |z j|)
  have hMPos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hForm (z i) : w z i = innerProd (x i) z - sqNorm (x i) / 2 := by
    simp only [w, awgnBlockLLR, InfoTheory.PaperProofs.AwgnZeroRateConverse.letterLLR_eq,
      innerProd, sqNorm, Finset.sum_sub_distrib, Finset.sum_div]
  have hW (i : Fin M) : Continuous (fun z => w z i) := by
    simp_rw [hForm]
    unfold innerProd
    have hTerm (j : Fin n) : Continuous (fun z : Fin n → ℝ => x i j * z j) :=
      continuous_const.mul (continuous_apply j)
    exact (continuous_finsetSum Finset.univ fun j _ => hTerm j).sub continuous_const
  have hCoeff (i j) : |x i j| ≤ K := by
    calc
      |x i j| ≤ ∑ l, |x i l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (x i l)) (Finset.mem_univ j)
      _ ≤ K :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (x k l))
          (Finset.mem_univ i)
  have hExp (z i) : Real.exp (w z i) ≤ E z := by
    apply Real.exp_le_exp.mpr
    rw [hForm]
    refine (sub_le_self _ (by positivity [sqNorm_nonneg (x i)] : 0 ≤ sqNorm (x i) / 2)).trans ?_
    unfold innerProd
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc x i j * z j ≤ |x i j * z j| := le_abs_self _
      _ = |x i j| * |z j| := abs_mul _ _
      _ ≤ K * |z j| := mul_le_mul_of_nonneg_right (hCoeff i j) (abs_nonneg _)
  have hEnvelope : Integrable E μ := integrable_awgnRefLaw_exp_sum_abs n K
  have hEnvelopeFinite : (∫⁻ z, ENNReal.ofReal (E z) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hEnvelope.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr hEnvelope
  have hMaxFinite : (∫⁻ z, Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i))) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hEnvelopeFinite <| lintegral_mono fun z =>
      Finset.sup_le fun i _ => ENNReal.ofReal_le_ofReal (hExp z i)
  have hLimit := tendsto_gaussianSoftMax_lintegral μ hM w hMaxFinite
  have hTarget : (∫⁻ z, Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i))) ∂μ).toReal =
      (M : ℝ) * (1 - PeML x) := by
    have hOpt := PeML_eq_reference_likelihood_sup hM x
    change 1 - PeML x =
      (∫⁻ z, Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i))) ∂μ).toReal / (M : ℝ)
      at hOpt
    exact (div_eq_iff hMPos.ne').mp hOpt.symm |>.trans (mul_comm _ _)
  rw [hTarget] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  let F (z : Fin n → ℝ) := gaussianSoftMax β (w z)
  have hF₀ (z) : 0 ≤ F z := by unfold F gaussianSoftMax; positivity
  have hContinuous : Continuous F :=
    (continuous_finsetSum Finset.univ fun i _ =>
      Real.continuous_exp.comp (continuous_const.mul (hW i))).rpow_const (fun _ => Or.inr (by positivity))
  let A := (M : ℝ) ^ (1 / β) * (M : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBound (z) : F z ≤ A * E z := by
    refine (gaussianSoftMax_le_exp_sum hM hβ (w z)).trans ?_
    calc
      _ ≤ (M : ℝ) ^ (1 / β) * ∑ _i : Fin M, E z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hExp z i) (by positivity)
      _ = _ := by simp [A, mul_assoc]
  have hInt := integrable_awgnRefLaw_of_exp_bound hContinuous.measurable hA
    (fun z => by simpa only [abs_of_nonneg (hF₀ z)] using hBound z)
  change (∫⁻ z, ENNReal.ofReal (F z) ∂μ).toReal = ∫ z, F z ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hF₀),
    ENNReal.toReal_ofReal (integral_nonneg hF₀)]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
