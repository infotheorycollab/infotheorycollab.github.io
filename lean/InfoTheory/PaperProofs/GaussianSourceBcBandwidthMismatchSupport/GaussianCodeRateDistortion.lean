import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPhysicalReceiver
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRateDistortion

/-! Gaussian rate-distortion for the physical decoder inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

/-- The Gaussian rate-distortion lower bound for the actual decoder,
including when its input is reported in scaled units. -/
theorem JsccCode.receiverRateDistortion {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (hk : 0 < k) (j : Fin K) (hN : 0 < N j)
    {a : ℝ} (ha : a ≠ 0) :
    let J := code.receiverJointLaw j a
    ENNReal.ofReal ((k : ℝ) / 2 * Real.log (1 / code.distortion j)) ≤
      klDiv J ((awgnNoise k 1).prod (J.map Prod.snd)) := by
  intro J
  let input (ω : code.Ω) := a • (code.X ω + code.Z j ω)
  let f (ω : code.Ω) := (code.S ω, input ω)
  let estimate (y : Fin n → ℝ) := code.g j (a⁻¹ • y)
  have hInput : Measurable input := (code.X_meas.add (code.Z_meas j)).const_smul a
  have hf : Measurable f := code.S_meas.prodMk hInput
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hJ : Measure.map f code.prob = J := rfl
  have hSource : J.map Prod.fst = awgnNoise k 1 := by
    rw [← hJ, Measure.map_map measurable_fst hf]
    exact code.S_law
  have hMeas : Measurable estimate := (code.g_meas j).comp (measurable_const_smul _)
  have hLoss : Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn (p.1 - estimate p.2)) :=
    GaussianIcWeakGainSumrate.measurable_sqn.comp
      (measurable_fst.sub (hMeas.comp measurable_snd))
  have hLossEq (ω : code.Ω) :
      sqn ((f ω).1 - estimate (f ω).2) = vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)) := by
    change sqn (code.S ω - code.g j (a⁻¹ • (a • (code.X ω + code.Z j ω)))) = _
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    rfl
  have hInt : Integrable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn (p.1 - estimate p.2)) J := by
    rw [← hJ, integrable_map_measure hLoss.aestronglyMeasurable hf.aemeasurable]
    exact (code.dist_sq_int j).congr (ae_of_all _ fun ω => (hLossEq ω).symm)
  have hValue : (∫ p, sqn (p.1 - estimate p.2) ∂J) / (k : ℝ) = code.distortion j := by
    rw [← hJ, integral_map hf.aemeasurable hLoss.aestronglyMeasurable]
    exact congrArg (fun r => r / (k : ℝ)) (integral_congr_ae (ae_of_all _ hLossEq))
  exact gaussianRateDistortion_le_jointInformation hk J hSource hMeas hInt
    (code.distortion_pos hk j hN) hValue.le

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
