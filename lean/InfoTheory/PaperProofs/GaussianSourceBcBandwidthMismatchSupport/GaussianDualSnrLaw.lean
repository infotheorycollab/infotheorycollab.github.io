import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProductObservation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianResidualLaw

/-! The actual dual-SNR observations as independent Gaussian channels given the source and encoder. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The actual source and channel observations form the independent
Gaussian observation blocks with the original latent source and encoder output. -/
theorem dualSnrObservation_jointLaw_eq_productChannel {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let μ := Measure.map (fun ω => (code.S ω, code.X ω)) code.prob
    let u : (Fin k → ℝ) × (Fin n → ℝ) → Fin k → ℝ := fun p => sqrt t • p.1
    let v : (Fin k → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p => (sqrt s / sqrt (P + N1)) • p.2
    let N := 1 + s * (1 - cParam P N1)
    (dualSnrMeasure code).map
      (fun ω => ((code.S ω.1, code.X ω.1), dualSnrObservation (code := code) t s ω)) =
        μ ⊗ₘ (gaussianShiftKernel u ((measurable_const_smul (sqrt t)).comp measurable_fst) 1 ×ₖ
          gaussianShiftKernel v ((measurable_const_smul (sqrt s / sqrt (P + N1))).comp measurable_snd) N) := by
  intro μ u v N
  let a := sqrt s * sqrt (1 - cParam P N1)
  let b := sqrt (1 + a ^ 2)
  let W := awgnNoise n 1
  let V := awgnNoise k 1
  let X (ω : code.Ω) := (code.S ω, code.X ω)
  have hX : Measurable X := code.S_meas.prodMk code.X_meas
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hc := cParam_lt_one hP hN1
  have ha : a ^ 2 = s * (1 - cParam P N1) := by
    dsimp only [a]
    rw [mul_pow, sq_sqrt hs, sq_sqrt (sub_nonneg.mpr hc.le)]
  have hb : b ^ 2 = N := by
    dsimp only [b, N]
    rw [sq_sqrt (by positivity), ha]
  have hb₀ : 0 < b := sqrt_pos.mpr (by positivity)
  have hScale : MeasurePreserving (fun z : Fin n → ℝ => b • z) W (awgnNoise n N) :=
    ⟨measurable_const_smul _, by rw [GaussianIcWeakGainSumrate.noise_scale _ zero_le_one, mul_one, hb]⟩
  have hDrop : MeasurePreserving Prod.fst (W.prod W) W := measurePreserving_fst
  let f (ω : DualSnrSample code) := (X ω.1, (ω.2.1, b • (dualSnrRotatedNoise code a ω).1))
  have hMP : MeasurePreserving f (dualSnrMeasure code) (μ.prod (V.prod (awgnNoise n N))) :=
    (measurePreserving_prodAssoc μ V (awgnNoise n N)).comp
      (((MeasurePreserving.id (μ.prod V)).prod (hScale.comp hDrop)).comp
        (dualSnrRotatedNoise_jointLaw code hN1 a))
  let g (p : ((Fin k → ℝ) × (Fin n → ℝ)) × ((Fin k → ℝ) × (Fin n → ℝ))) :=
    (p.1, (u p.1 + p.2.1, v p.1 + p.2.2))
  have hg : Measurable g := measurable_fst.prodMk
    ((((measurable_fst.comp measurable_fst).const_smul (sqrt t)).add
        (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_snd.comp measurable_fst).const_smul (sqrt s / sqrt (P + N1))).add
        (measurable_snd.comp measurable_snd)))
  have hGain : a * (sqrt N1)⁻¹ = sqrt s / sqrt (P + N1) := by
    dsimp only [a]
    rw [one_sub_cParam hP hN1, sqrt_div hN1.le]
    field_simp [(sqrt_pos.mpr hN1).ne', (sqrt_pos.mpr (add_pos hP hN1)).ne']
  have hRead (ω : DualSnrSample code) :
      g (f ω) = (X ω.1, dualSnrObservation (code := code) t s ω) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        change (sqrt s / sqrt (P + N1)) * code.X ω.1 j + b *
            ((ω.2.2 j + a * ((sqrt N1)⁻¹ * code.Z 0 ω.1 j)) / b) =
          sqrt s * ((code.X ω.1 j + code.Z 0 ω.1 j) / sqrt (P + N1)) + ω.2.2 j
        rw [mul_div_cancel₀ _ hb₀.ne', ← mul_assoc a, hGain]
        ring
  rw [gaussianShiftKernel_prod_compProd_eq_map, ← hMP.map_eq, Measure.map_map hg hMP.measurable]
  exact congrArg (fun f => (dualSnrMeasure code).map f) (funext hRead).symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
