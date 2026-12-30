import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ConditionalTrace
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTowerTrace

/-! Expected projected traces on the actual weak-receiver coupling. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- With the projection evaluated on the degraded observation and the weak
posterior on its original observation, the projected trace obeys the
comparison in the proof of Corollary 1(a). -/
theorem dualSnrDegradedPosterior_projection_integral_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w)
    (Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ)
    (hQm : ∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j))
    (hQp : ∀ᵐ ω ∂dualSnrMeasure code, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω) :
    letI : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
      (DualSnrSample code) (Fin n → ℝ)
      (@Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance)
      inferInstance
    let μ := degradedSnrMeasure code
    let mix := mixDegradedSnrSample (code := code) w s
    (∫ ω, (Q ω * dualSnrSourceCovariance code t s ω).trace ∂dualSnrMeasure code) ≤
      (∫ ω, (dualSnrSourceCovariance code t s ω).trace ∂dualSnrMeasure code) -
      (∫ ω, (dualSnrSourceCovariance code t w ω).trace ∂dualSnrMeasure code) +
      (∫ ω, (Q (mix ω) * dualSnrSourceCovariance code t w ω.1).trace ∂μ) := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI mΩ : MeasurableSpace (DegradedSnrSample code) :=
    @Prod.instMeasurableSpace (DualSnrSample code) (Fin n → ℝ) inferInstance inferInstance
  let ν := dualSnrMeasure code
  let μ := degradedSnrMeasure code
  let mix := mixDegradedSnrSample (code := code) w s
  let H := MeasurableSpace.comap (degradedSnrObservation (code := code) t w s) inferInstance
  letI : MeasurableSpace (DegradedSnrSample code) := mΩ
  let A := dualSnrSourceCovariance code t s
  let A₂ := dualSnrSourceCovariance code t w
  let B := A ∘ mix
  let W := A₂ ∘ (Prod.fst : DegradedSnrSample code → DualSnrSample code)
  let E := conditionalMatrixMean μ H W
  let R := Q ∘ mix
  have hMP : MeasurePreserving mix μ ν := mixDegradedSnrSample_preserving code hw hs hsw
  have hFst : MeasurePreserving Prod.fst μ ν := measurePreserving_fst
  have hSigma : (dualSnrSigma code t s).comap mix = H := by
    unfold dualSnrSigma
    rw [MeasurableSpace.comap_comp, degradedSnrObservation_eq code t hw hs]
  have hH : H ≤ mΩ := by
    rw [← hSigma]
    exact (MeasurableSpace.comap_mono (dualSnrSigma_le code t s)).trans hMP.measurable.comap_le
  have hComp : @Measurable (DegradedSnrSample code) (DualSnrSample code) H
      (dualSnrSigma code t s) mix := Measurable.of_comap_le hSigma.le
  have hR (i j : Fin k) : StronglyMeasurable[H] (fun ω => R ω i j) :=
    (hQm i j).comp_measurable hComp
  have hRp : ∀ᵐ ω ∂μ, (R ω).IsSymm ∧ R ω * R ω = R ω :=
    hMP.quasiMeasurePreserving.ae (p := fun ω => (Q ω).IsSymm ∧ Q ω * Q ω = Q ω) hQp
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hEntry (u : ℝ) (i j : Fin k) :
      Integrable (fun ω => dualSnrSourceCovariance code t u ω i j) ν :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code t u) i j (hS i) (hS j)).integrable
      (by norm_num)
  have hW (i j : Fin k) : Integrable (fun ω => W ω i j) μ :=
    hFst.integrable_comp_of_integrable (hEntry w i j)
  have hE (i j : Fin k) : Integrable (fun ω => E ω i j) μ := by
    change Integrable (μ[fun ω => W ω i j | H]) μ
    exact integrable_condExp
  have hTrace (u : ℝ) : Integrable (fun ω => (dualSnrSourceCovariance code t u ω).trace) ν :=
    integrable_finsetSum Finset.univ fun i _ => hEntry u i i
  have hTraceB : Integrable (fun ω => (B ω).trace) μ :=
    hMP.integrable_comp_of_integrable (hTrace s)
  have hTraceE : Integrable (fun ω => (E ω).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ => hE i i
  have hAproj : Integrable (fun ω => (Q ω * A ω).trace) ν :=
    integralTraceProjection_integrable
      (fun i j => ((hQm i j).mono (dualSnrSigma_le code t s)).aestronglyMeasurable) hQp (hEntry s)
  have hL : Integrable (fun ω => (R ω * B ω).trace) μ :=
    hMP.integrable_comp_of_integrable hAproj
  have hWeightedE : Integrable (fun ω => (R ω * E ω).trace) μ :=
    integralTraceProjection_integrable (fun i j => ((hR i j).mono hH).aestronglyMeasurable) hRp hE
  have hOrder : ∀ᵐ ω ∂μ, (R ω * B ω).trace ≤
      (B ω).trace - (E ω).trace + (R ω * E ω).trace := by
    filter_upwards [dualSnrSourceCovariance_degraded_posSemidef code t hw hs hsw, hRp] with
      ω hω hProj
    change (B ω - E ω).PosSemidef at hω
    exact trace_projection_mul_le_trace_sub_add hProj.1 hProj.2 hω
  have hExpected := integral_mono_ae hL ((hTraceB.sub hTraceE).add hWeightedE) hOrder
  have hExpand : (∫ ω, (B ω).trace - (E ω).trace + (R ω * E ω).trace ∂μ) =
      (∫ ω, (B ω).trace ∂μ) - (∫ ω, (E ω).trace ∂μ) + (∫ ω, (R ω * E ω).trace ∂μ) := by
    calc
      _ = (∫ ω, (B ω).trace - (E ω).trace ∂μ) + (∫ ω, (R ω * E ω).trace ∂μ) :=
        integral_add (hTraceB.sub hTraceE) hWeightedE
      _ = _ := by rw [integral_sub hTraceB hTraceE]
  have hMap {f : DualSnrSample code → ℝ} (hf : Integrable f ν) :
      (∫ ω, f (mix ω) ∂μ) = ∫ ω, f ω ∂ν := by
    have hMeas : AEStronglyMeasurable f (Measure.map mix μ) := hMP.map_eq.symm ▸ hf.aestronglyMeasurable
    rw [← integral_map hMP.measurable.aemeasurable hMeas, hMP.map_eq]
  change (∫ ω, (Q ω * A ω).trace ∂ν) ≤ (∫ ω, (A ω).trace ∂ν) -
    (∫ ω, (A₂ ω).trace ∂ν) + (∫ ω, (R ω * W ω).trace ∂μ)
  have hTower : (∫ ω, (R ω * E ω).trace ∂μ) = ∫ ω, (R ω * W ω).trace ∂μ :=
    integral_trace_mul_condExp_projection hH (fun i j => (hR i j).aestronglyMeasurable) hRp hW
  have hETrace : (∫ ω, (E ω).trace ∂μ) = ∫ ω, (A₂ ω).trace ∂ν :=
    dualSnrDegradedPosterior_integral_trace code t hw hs hsw
  calc
    _ = ∫ ω, (R ω * B ω).trace ∂μ := (hMap hAproj).symm
    _ ≤ (∫ ω, (B ω).trace ∂μ) - (∫ ω, (E ω).trace ∂μ) + (∫ ω, (R ω * E ω).trace ∂μ) :=
      hExpected.trans_eq hExpand
    _ = _ := congrArg₂ (· + ·) (congrArg₂ (· - ·) (hMap (hTrace s)) hETrace) hTower

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
