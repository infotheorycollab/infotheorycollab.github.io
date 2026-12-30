import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCenteredMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior

/-! Deterministic centering of the actual finite-dimensional diagonal Gaussian experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The deterministic shift in the diagonal model has zero source
coordinates and the normalized strong-output mean in the other block. -/
def dualSnrDiagonalMean {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) : Fin (k + n) → ℝ :=
  Fin.append 0 (dualSnrStrongMean code)

/-- The actual centered diagonal input in Appendix A. -/
def dualSnrCenteredDiagonalInput {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (ω : code.Ω) : Fin (k + n) → ℝ :=
  dualSnrDiagonalInput code ω - dualSnrDiagonalMean code

theorem dualSnrCenteredDiagonalInput_eq_append {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (ω : DualSnrSample code) :
    dualSnrCenteredDiagonalInput code ω.1 =
      Fin.append (code.S ω.1) (dualSnrCenteredStrongOutput code ω) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [dualSnrCenteredDiagonalInput, dualSnrDiagonalMean, dualSnrDiagonalInput]
  · intro j
    simp [dualSnrCenteredDiagonalInput, dualSnrDiagonalMean, dualSnrDiagonalInput,
      dualSnrCenteredStrongOutput, dualSnrStrongOutput]

theorem dualSnrCenteredDiagonalInput_measurable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) : Measurable (dualSnrCenteredDiagonalInput code) :=
  (dualSnrDiagonalInput_measurable code).sub measurable_const

/-- The diagonal observation translation that implements centering of its
input on the same Gaussian noise sample. -/
def dualSnrCenteredDiagonalObservation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ)
    (ω : DualSnrSample code) : Fin (k + n) → ℝ :=
  dualSnrDiagonalObservation code γ ω - diagonalGaussianDrift γ (dualSnrDiagonalMean code)

theorem dualSnrCenteredDiagonalObservation_eq_shift_add {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) (ω : DualSnrSample code) :
    dualSnrCenteredDiagonalObservation code γ ω =
      diagonalGaussianDrift γ (dualSnrCenteredDiagonalInput code ω.1) + Fin.append ω.2.1 ω.2.2 := by
  funext i
  simp only [dualSnrCenteredDiagonalObservation, dualSnrDiagonalObservation, diagonalGaussianDrift,
    dualSnrCenteredDiagonalInput, Pi.sub_apply, Pi.add_apply]
  ring

/-- The centered input and centered observation satisfy the exact diagonal
additive Gaussian channel law. -/
theorem dualSnrCenteredDiagonalObservation_jointLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) :
    Measure.map (fun ω : DualSnrSample code =>
        (dualSnrCenteredDiagonalInput code ω.1, dualSnrCenteredDiagonalObservation code γ ω))
      (dualSnrMeasure code) =
      gaussianObservationJoint (Measure.map (dualSnrCenteredDiagonalInput code) code.prob)
        (diagonalGaussianDrift γ) 1 := by
  have hInput := dualSnrCenteredDiagonalInput_measurable code
  have hInputPreserve : MeasurePreserving (dualSnrCenteredDiagonalInput code) code.prob
      (Measure.map (dualSnrCenteredDiagonalInput code) code.prob) := ⟨hInput, rfl⟩
  have hPair := hInputPreserve.prod (awgnNoise_append_preserving k n 1)
  have hShift := diagonalGaussianDrift_measurable γ
  have hOut : Measurable (fun p : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) =>
      (p.1, diagonalGaussianDrift γ p.1 + p.2)) :=
    measurable_fst.prodMk ((hShift.comp measurable_fst).add measurable_snd)
  unfold gaussianObservationJoint
  rw [← hPair.map_eq, Measure.map_map hOut hPair.measurable]
  congr 1
  funext ω
  apply Prod.ext
  · rfl
  · exact dualSnrCenteredDiagonalObservation_eq_shift_add code γ ω

/-- The covariance in the centered likelihood experiment is almost surely
the covariance of the original diagonal experiment. -/
theorem dualSnrCenteredDiagonalCovariance_ae_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) :
    let H := MeasurableSpace.comap (dualSnrCenteredDiagonalObservation code γ) inferInstance
    let U := dualSnrCenteredDiagonalInput code ∘ (Prod.fst : DualSnrSample code → code.Ω)
    letI : MeasurableSpace (DualSnrSample code) :=
      @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
    conditionalCrossCovariance (dualSnrMeasure code) H U U =ᵐ[dualSnrMeasure code]
      dualSnrDiagonalCovariance code γ := by
  intro H U
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let m := diagonalGaussianDrift γ (dualSnrDiagonalMean code)
  let Y := dualSnrDiagonalObservation code γ
  let σ := MeasurableSpace.comap Y inferInstance
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hY : Measurable Y := by
    have hU := dualSnrDiagonalInput_measurable code
    have hV := (awgnNoise_append_preserving k n 1).measurable
    exact ((diagonalGaussianDrift_measurable γ).comp (hU.comp measurable_fst)).add
      (hV.comp measurable_snd)
  have hF : dualSnrCenteredDiagonalObservation code γ = (fun y => y - m) ∘ Y := rfl
  have hG : Y = (fun y => y + m) ∘ dualSnrCenteredDiagonalObservation code γ := by
    funext ω
    change Y ω = Y ω - m + m
    abel
  have hEq : H = σ := by
    apply le_antisymm
    · unfold H σ
      rw [hF, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.sub measurable_const).comap_le
    · unfold H σ
      rw [hG, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.add measurable_const).comap_le
  have hσ : σ ≤ inferInstanceAs (MeasurableSpace (DualSnrSample code)) := hY.comap_le
  have hWhen (i : Fin (k + n)) : MemLp
      (fun ω : DualSnrSample code => dualSnrDiagonalInput code ω.1 i) 2 (dualSnrMeasure code) :=
    (dualSnrDiagonalInput_coord_memLp code i).comp_measurePreserving (dualSnrMeasure_preserving_fst code)
  rw [hEq]
  exact conditionalCrossCovariance_sub_const hσ hWhen hWhen _ _

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
