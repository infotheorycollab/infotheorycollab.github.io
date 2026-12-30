import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianResidualLaw

/-! The weak physical receiver and the canonical Gaussian auxiliary observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The canonical observation at `w` has the same joint law with the source,
encoder output, and source-side observation as the scaled weak receiver output. -/
theorem dualSnrWeakObservation_eq_scaledReceiverLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    (hN12 : N1 < N2) (t : ℝ) :
    let w := wParam P N1 N2
    let scale := (Real.sqrt (N2 - N1))⁻¹
    let μ := dualSnrMeasure code
    Measure.map (fun ω : DualSnrSample code =>
        ((code.S ω.1, code.X ω.1), dualSnrObservation t w ω)) μ =
      Measure.map (fun ω : DualSnrSample code =>
        ((code.S ω.1, code.X ω.1),
          ((dualSnrObservation t w ω).1, scale • (code.X ω.1 + code.Z 1 ω.1)))) μ := by
  intro w scale μ
  let Δ := N2 - N1
  let a := Real.sqrt (N1 / Δ)
  let b := Real.sqrt (1 + a ^ 2)
  let ν := awgnNoise n 1
  let σ := awgnNoise k 1
  let SX (ω : code.Ω) := (code.S ω, code.X ω)
  let data := Measure.map SX code.prob
  have hΔ : 0 < Δ := sub_pos.mpr hN12
  have hN2 : 0 < N2 := hN1.trans hN12
  have hPN := add_pos hP hN1
  letI : IsProbabilityMeasure data :=
    (Measure.isProbabilityMeasure_map_iff (code.S_meas.prodMk code.X_meas).aemeasurable).mpr inferInstance
  have hCanonical : MeasurePreserving (fun ω : DualSnrSample code =>
      ((SX ω.1, ω.2.1), (dualSnrRotatedNoise code a ω).1)) μ ((data.prod σ).prod ν) := by
    have hFirst : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
    exact ((MeasurePreserving.id (data.prod σ)).prod hFirst).comp
      (dualSnrRotatedNoise_jointLaw code hN1 a)
  let W₂ (ω : code.Ω) := (Real.sqrt N2)⁻¹ • code.Z 1 ω
  have hNormalized₂ : MeasurePreserving W₂ code.prob ν := by
    have hZ₂ : MeasurePreserving (code.Z 1) code.prob (awgnNoise n N2) :=
      ⟨code.Z_meas 1, by simpa [noisePair] using code.Z_law 1⟩
    have hScale : MeasurePreserving (fun z : Fin n → ℝ => (Real.sqrt N2)⁻¹ • z)
        (awgnNoise n N2) ν := by
      refine ⟨by fun_prop, ?_⟩
      rw [GaussianIcWeakGainSumrate.noise_scale _ hN2.le, inv_pow, Real.sq_sqrt hN2.le,
        inv_mul_cancel₀ hN2.ne']
    exact hScale.comp hZ₂
  have hSX : Measurable SX := code.S_meas.prodMk code.X_meas
  have hIndep : IndepFun SX W₂ code.prob := (code.indep_Z 1).comp measurable_id (by fun_prop)
  have hCode₂ : MeasurePreserving (fun ω => (SX ω, W₂ ω)) code.prob (data.prod ν) := by
    refine ⟨hSX.prodMk hNormalized₂.measurable, ?_⟩
    rw [hIndep.map_prod_eq_prod_map_map hSX.aemeasurable hNormalized₂.measurable.aemeasurable,
      hNormalized₂.map_eq]
  have hSourceNoise : MeasurePreserving Prod.fst (σ.prod ν) σ := measurePreserving_fst
  have hAssoc := measurePreserving_prodAssoc data ν σ
  have hSwap := (MeasurePreserving.id data).prod (Measure.measurePreserving_swap (μ := ν) (ν := σ))
  have hReshape := (measurePreserving_prodAssoc data σ ν).symm
  have hPhysical : MeasurePreserving (fun ω : DualSnrSample code => ((SX ω.1, ω.2.1), W₂ ω.1))
      μ ((data.prod σ).prod ν) :=
    hReshape.comp (hSwap.comp (hAssoc.comp (hCode₂.prod hSourceNoise)))
  let report (p : (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin k → ℝ)) × (Fin n → ℝ)) :=
    (p.1.1, (fun i => Real.sqrt t * p.1.1.1 i + p.1.2 i,
      fun j => scale * p.1.1.2 j + b * p.2 j))
  have hReport : Measurable report := by unfold report; fun_prop
  have hΔSqrt : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hPNsqrt : Real.sqrt (P + N1) ≠ 0 := (Real.sqrt_pos.mpr hPN).ne'
  have hStrongSqrt : Real.sqrt N1 ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
  have hWeakSqrt : Real.sqrt N2 ≠ 0 := (Real.sqrt_pos.mpr hN2).ne'
  have hGain : Real.sqrt w / Real.sqrt (P + N1) = scale := by
    change Real.sqrt ((P + N1) / Δ) / Real.sqrt (P + N1) = (Real.sqrt Δ)⁻¹
    rw [Real.sqrt_div hPN.le]
    field_simp [hΔSqrt, hPNsqrt]
  have hStrongCoeff : a * (Real.sqrt N1)⁻¹ = scale := by
    change Real.sqrt (N1 / Δ) * (Real.sqrt N1)⁻¹ = (Real.sqrt Δ)⁻¹
    rw [Real.sqrt_div hN1.le]
    field_simp [hΔSqrt, hStrongSqrt]
  have hbArg : 1 + a ^ 2 = N2 / Δ := by
    dsimp only [a]
    rw [Real.sq_sqrt (div_nonneg hN1.le hΔ.le)]
    field_simp [hΔ.ne']
    dsimp only [Δ]
    ring
  have hWeakCoeff : b * (Real.sqrt N2)⁻¹ = scale := by
    change Real.sqrt (1 + a ^ 2) * (Real.sqrt N2)⁻¹ = (Real.sqrt Δ)⁻¹
    rw [hbArg, Real.sqrt_div hN2.le]
    field_simp [hΔSqrt, hWeakSqrt]
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < 1 + a ^ 2)).ne'
  have hCanonicalValue (ω : DualSnrSample code) :
      report ((SX ω.1, ω.2.1), (dualSnrRotatedNoise code a ω).1) =
        (SX ω.1, dualSnrObservation (code := code) t w ω) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        change scale * code.X ω.1 j + b *
          ((ω.2.2 j + a * ((Real.sqrt N1)⁻¹ * code.Z 0 ω.1 j)) / b) =
            Real.sqrt w * ((code.X ω.1 j + code.Z 0 ω.1 j) / Real.sqrt (P + N1)) + ω.2.2 j
        rw [mul_div_cancel₀ _ hb, ← mul_assoc a, hStrongCoeff]
        calc
          _ = scale * (code.X ω.1 j + code.Z 0 ω.1 j) + ω.2.2 j := by ring
          _ = _ := by rw [← hGain]; ring
  have hPhysicalValue (ω : DualSnrSample code) : report ((SX ω.1, ω.2.1), W₂ ω.1) =
      (SX ω.1, ((dualSnrObservation (code := code) t w ω).1, scale • (code.X ω.1 + code.Z 1 ω.1))) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        change scale * code.X ω.1 j + b * ((Real.sqrt N2)⁻¹ * code.Z 1 ω.1 j) =
          scale * (code.X ω.1 j + code.Z 1 ω.1 j)
        rw [← mul_assoc b, hWeakCoeff, mul_add]
  calc
    _ = Measure.map report ((data.prod σ).prod ν) := by
      rw [← hCanonical.map_eq, Measure.map_map hReport hCanonical.measurable]
      congr 1
      funext ω
      exact (hCanonicalValue ω).symm
    _ = _ := by
      rw [← hPhysical.map_eq, Measure.map_map hReport hPhysical.measurable]
      congr 1
      funext ω
      exact hPhysicalValue ω

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
