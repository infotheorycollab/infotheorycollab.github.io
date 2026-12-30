import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators

/-! An affine estimator bound for the actual channel MMSE. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

set_option maxHeartbeats 900000 in
/-- The channel MMSE deficit is nonnegative for the actual observations, by
using only the channel observation in a linear estimator of `G`. -/
theorem dualSnrChannelMmse_le_linear {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ ω, (dualSnrChannelCovariance code t s ω).trace ∂(dualSnrMeasure code)) / (k : ℝ) ≤
      ((n : ℝ) / (k : ℝ)) / (1 + s) := by
  let μ := dualSnrMeasure code
  let H := dualSnrSigma code t s
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let G := dualSnrStrongOutput (code := code)
  let W (ω : DualSnrSample code) := ω.2.2
  let α := (1 + s)⁻¹
  let β := -(Real.sqrt s / (1 + s))
  let estimate (ω : DualSnrSample code) :=
    (Real.sqrt s / (1 + s)) • (dualSnrObservation (code := code) t s ω).2
  have hd : 0 < 1 + s := by positivity
  have hGBase : Measurable (fun ω : code.Ω =>
      (Real.sqrt (P + N1))⁻¹ • (code.X ω + code.Z 0 ω)) := by
    change Measurable ((Real.sqrt (P + N1))⁻¹ • (code.X + code.Z 0))
    exact (code.X_meas.add (code.Z_meas 0)).const_smul _
  have hGEq : G = (fun ω : code.Ω =>
      (Real.sqrt (P + N1))⁻¹ • (code.X ω + code.Z 0 ω)) ∘ Prod.fst := by
    funext ω i
    change (code.X ω.1 i + code.Z 0 ω.1 i) / Real.sqrt (P + N1) =
      (Real.sqrt (P + N1))⁻¹ * (code.X ω.1 i + code.Z 0 ω.1 i)
    rw [div_eq_mul_inv, mul_comm]
  have hGMeas : Measurable G := by
    rw [hGEq]
    exact hGBase.comp measurable_fst
  have hWMeas : Measurable W := measurable_snd.comp measurable_snd
  have hWLaw : MeasurePreserving W μ (awgnNoise n 1) :=
    (MeasureTheory.measurePreserving_snd (μ := awgnNoise k 1)).comp
      (MeasureTheory.measurePreserving_snd (μ := code.prob))
  have hIndep : IndepFun G W μ := by
    rw [hGEq]
    exact (dualSnr_noises_independent_of_code code).comp hGBase measurable_snd
  have hLpG (i : Fin n) : MemLp (fun ω => G ω i) 2 μ := dualSnrStrongOutput_memLp code i
  have hLpW (i : Fin n) : MemLp (fun ω => W ω i) 2 μ :=
    (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp hWMeas).aestronglyMeasurable).mpr
      (hWLaw.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise 1 i))
  have hObsH : @Measurable (DualSnrSample code) _ H inferInstance
      (dualSnrObservation (code := code) t s) := Measurable.of_comap_le le_rfl
  have hEstMeas (i : Fin n) : StronglyMeasurable[H] (fun ω => estimate ω i) :=
    (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp hObsH))).stronglyMeasurable
  have hEstLp (i : Fin n) : MemLp (fun ω => estimate ω i) 2 μ :=
    (((hLpG i).const_smul (Real.sqrt s)).add (hLpW i)).const_smul (Real.sqrt s / (1 + s))
  have hTrace : (∫ ω, (dualSnrChannelCovariance code t s ω).trace ∂μ) ≤
      ∫ ω, vecNormSq (G ω - estimate ω) ∂μ :=
    conditionalTrace_integral_le_estimatorMse (dualSnrSigma_le code t s) hLpG hEstLp hEstMeas
  have hErr (ω : DualSnrSample code) : G ω - estimate ω = α • G ω + β • W ω := by
    funext i
    change G ω i - (Real.sqrt s / (1 + s)) * (Real.sqrt s * G ω i + W ω i) =
      (1 + s)⁻¹ * G ω i + (-(Real.sqrt s / (1 + s))) * W ω i
    field_simp [hd.ne']
    nlinarith only [Real.sq_sqrt hs, congrArg (fun x : ℝ => x * G ω i) (Real.sq_sqrt hs)]
  have hWPush {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
      (∫ ω, f (W ω) ∂μ) = ∫ z, f z ∂(awgnNoise n 1) := by
    rw [← hWLaw.map_eq, integral_map hWLaw.measurable.aemeasurable hf.aestronglyMeasurable]
  have hWInt (i : Fin n) : (∫ ω, (W ω i) ^ 2 ∂μ) = 1 :=
    (hWPush ((measurable_pi_apply i).pow_const 2)).trans
      (Bridge.integral_sq_coord_awgnNoise zero_le_one i)
  have hWMean (i : Fin n) : (∫ ω, W ω i ∂μ) = 0 :=
    (hWPush (measurable_pi_apply i)).trans (awgnNoise_integral_coord 1 i)
  have hNoiseEnergy : (∫ ω, vecNormSq (W ω) ∂μ) = (n : ℝ) := by
    unfold vecNormSq
    rw [integral_finsetSum Finset.univ (fun i _ => (hLpW i).integrable_sq)]
    simp only [hWInt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hScaledG : Integrable (fun ω => vecNormSq (α • G ω)) μ := by
    unfold vecNormSq
    exact integrable_finsetSum (μ := μ) Finset.univ fun i _ => ((hLpG i).const_smul α).integrable_sq
  have hScaledW : Integrable (fun ω => vecNormSq (β • W ω)) μ := by
    unfold vecNormSq
    exact integrable_finsetSum (μ := μ) Finset.univ fun i _ => ((hLpW i).const_smul β).integrable_sq
  have hScaledMean (i : Fin n) : (∫ ω, (β • W ω) i ∂μ) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hWMean, mul_zero]
  have hSum := integral_vecNormSq_add_of_independent (hGMeas.const_smul α)
    (hWMeas.const_smul β)
    (hIndep.comp (measurable_const_smul α) (measurable_const_smul β))
    hScaledG hScaledW hScaledMean
  change (∫ ω, vecNormSq (α • G ω + β • W ω) ∂μ) =
    (∫ ω, vecNormSq (α • G ω) ∂μ) + (∫ ω, vecNormSq (β • W ω) ∂μ) at hSum
  have hError : (∫ ω, vecNormSq (G ω - estimate ω) ∂μ) ≤ (n : ℝ) / (1 + s) := by
    simp_rw [hErr]
    rw [hSum]
    simp_rw [vecNormSq_smul, integral_const_mul, hNoiseEnergy]
    calc
      _ ≤ α ^ 2 * (n : ℝ) + β ^ 2 * (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (dualSnrStrongOutput_energy_le code hn hP hN1)
          (sq_nonneg α)) le_rfl
      _ = _ := by
        dsimp only [α, β]
        rw [neg_pow_two, div_pow, Real.sq_sqrt hs]
        field_simp [hd.ne']
        <;> ring
  rw [div_right_comm (n : ℝ) (k : ℝ) (1 + s)]
  exact div_le_div_of_nonneg_right (hTrace.trans hError) (Nat.cast_nonneg k)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
