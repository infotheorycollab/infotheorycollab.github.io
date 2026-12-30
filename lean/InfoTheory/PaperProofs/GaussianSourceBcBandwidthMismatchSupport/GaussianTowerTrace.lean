import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd

/-! Trace preservation for conditional posterior averaging. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- An entrywise conditional expectation preserves the expected trace. -/
theorem integral_trace_conditionalMatrixMean {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {A : Ω → Matrix ι ι ℝ} (hA : ∀ i, Integrable (fun ω => A ω i i) μ) :
    (∫ ω, (@conditionalMatrixMean Ω ι ι mΩ μ H A ω).trace ∂μ) =
      ∫ ω, (A ω).trace ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  have hCond (i : ι) : Integrable (μ[fun ω => A ω i i | H]) μ := integrable_condExp
  simp only [Matrix.trace, Matrix.diag, conditionalMatrixMean]
  rw [integral_finsetSum Finset.univ (fun i _ => hCond i),
    integral_finsetSum Finset.univ (fun i _ => hA i)]
  exact Finset.sum_congr rfl fun i _ => integral_condExp hH

/-- The averaged weak posterior on the degraded coupling preserves the
expected trace at the weak receiver's SNR. -/
theorem dualSnrDegradedPosterior_integral_trace {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w) :
    let H := MeasurableSpace.comap (degradedSnrObservation (code := code) t w s) inferInstance
    letI : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
      (DualSnrSample code) (Fin n → ℝ)
      (@Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance)
      inferInstance
    let μ := degradedSnrMeasure code
    (∫ ω, (conditionalMatrixMean μ H (dualSnrSourceCovariance code t w ∘ Prod.fst) ω).trace ∂μ) =
      ∫ ω, (dualSnrSourceCovariance code t w ω).trace ∂dualSnrMeasure code := by
  intro H
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
    (DualSnrSample code) (Fin n → ℝ) inferInstance inferInstance
  let μ := degradedSnrMeasure code
  let A := dualSnrSourceCovariance code t w
  have hMP : MeasurePreserving Prod.fst μ (dualSnrMeasure code) := measurePreserving_fst
  have hObs : Measurable (degradedSnrObservation (code := code) t w s) := by
    rw [← degradedSnrObservation_eq code t hw hs]
    exact (dualSnrObservation_measurable code t s).comp
      (mixDegradedSnrSample_preserving code hw hs hsw).measurable
  have hH : H ≤ inferInstanceAs (MeasurableSpace (DegradedSnrSample code)) := hObs.comap_le
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hEntry (i : Fin k) : Integrable (fun ω => A ω i i) (dualSnrMeasure code) :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code t w) i i (hS i) (hS i)).integrable
      (by norm_num)
  have hEntry' (i : Fin k) : Integrable (fun ω : DegradedSnrSample code => A ω.1 i i) μ :=
    hMP.integrable_comp_of_integrable (hEntry i)
  have hTrace : Integrable (fun ω => (A ω).trace) (dualSnrMeasure code) :=
    integrable_finsetSum Finset.univ fun i _ => hEntry i
  have hTraceMap : AEStronglyMeasurable (fun ω => (A ω).trace) (Measure.map Prod.fst μ) :=
    hMP.map_eq.symm ▸ hTrace.aestronglyMeasurable
  have hPullback : (∫ ω : DegradedSnrSample code, (A ω.1).trace ∂μ) =
      ∫ ω, (A ω).trace ∂dualSnrMeasure code := by
    rw [← integral_map hMP.measurable.aemeasurable hTraceMap, hMP.map_eq]
  exact (integral_trace_conditionalMatrixMean hH hEntry').trans hPullback

private theorem projection_posSemidef {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsSymm) (hIdempotent : Q * Q = Q) : Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq, hIdempotent] at h

/-- The projected trace of a positive semidefinite matrix is nonnegative. -/
theorem trace_projection_mul_nonneg {k : ℕ} {Q A : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsSymm) (hIdempotent : Q * Q = Q) (hA : A.PosSemidef) :
    0 ≤ (Q * A).trace :=
  trace_mul_nonneg_of_posSemidef (projection_posSemidef hQ hIdempotent) hA

/-- An orthogonal projection cannot increase the trace of a positive
semidefinite matrix. -/
theorem trace_projection_mul_le_trace {k : ℕ} {Q A : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsSymm) (hIdempotent : Q * Q = Q) (hA : A.PosSemidef) :
    (Q * A).trace ≤ A.trace := by
  have hComplement : (1 - Q) * (1 - Q) = 1 - Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hIdempotent]
    abel
  have hComplementSymm : (1 - Q).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_sub, hQ.eq]
  have h := trace_projection_mul_nonneg hComplementSymm hComplement hA
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub] at h
  exact sub_nonneg.mp h

/-- A measurable orthogonal projection of a positive semidefinite field has
integrable trace whenever the full trace is integrable. -/
theorem trace_projection_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {Q A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, Measurable (fun ω => Q ω i j)) (hAm : ∀ i j, Measurable (fun ω => A ω i j))
    (hQ : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω) (hA : ∀ᵐ ω ∂μ, (A ω).PosSemidef)
    (hTrace : Integrable (fun ω => (A ω).trace) μ) : Integrable (fun ω => (Q ω * A ω).trace) μ := by
  have hMeas : Measurable (fun ω => (Q ω * A ω).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop
  apply hTrace.mono' hMeas.aestronglyMeasurable
  filter_upwards [hQ, hA] with ω ⟨hSymm, hIdempotent⟩ hPos
  rw [Real.norm_of_nonneg (trace_projection_mul_nonneg hSymm hIdempotent hPos)]
  exact trace_projection_mul_le_trace hSymm hIdempotent hPos

/-- The projected source covariance trace is bounded by the full trace difference
plus the projected trace of the averaged weak posterior. -/
theorem trace_projection_mul_le_trace_sub_add {k : ℕ} {Q A E : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsSymm) (hIdempotent : Q * Q = Q) (hDiff : (A - E).PosSemidef) :
    (Q * A).trace ≤ A.trace - E.trace + (Q * E).trace := by
  have h := trace_projection_mul_le_trace hQ hIdempotent hDiff
  simp only [Matrix.mul_sub, Matrix.trace_sub] at h
  linarith only [h]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
