import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFrobeniusBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MeasurableCompactChoice

/-! The measurable rank refinement for the actual covariance comparison. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The trace of an idempotent real matrix is the dimension of its image. -/
theorem idempotent_matrix_rank_eq_of_trace {k n : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hIdempotent : Q * Q = Q) (hTrace : Q.trace = (n : ℝ)) : Q.rank = n := by
  have hLinear : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin.comp Q.mulVecLin = Q.mulVecLin
    rw [← Matrix.mulVecLin_mul, hIdempotent]
  have hTraceLinear := ((LinearMap.isProj_range_iff_isIdempotentElem Q.mulVecLin).2 hLinear).trace
  change LinearMap.trace ℝ (Fin k → ℝ) Q.mulVecLin = (Q.rank : ℝ) at hTraceLinear
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, hTrace] at hTraceLinear
  exact_mod_cast hTraceLinear.symm

/-- The rank refinement has an exactly measurable projection in the sigma
algebra of the two observations. -/
theorem dualSnrCovariance_rank_refinement {P N1 N2 : ℝ} {k n : ℕ} (hnk : n < k)
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    let c := cParam P N1
    ∃ Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ) ∧ (Q ω).rank = n) ∧
      ∀ᵐ ω ∂dualSnrMeasure code,
        (1 + s) * frobNormSq (dualSnrCrossCovariance code t s ω) ≤
          (c / (1 + s * (1 - c))) * (Q ω * dualSnrSourceCovariance code t s ω).trace +
            frobNorm (dualSnrSourceCovariance code t s ω) * frobNorm (dualSnrChannelDeviation code t s ω) := by
  intro c
  let μ := dualSnrMeasure code
  let A := dualSnrSourceCovariance code t s
  let B := dualSnrChannelCovariance code t s
  let C := dualSnrCrossCovariance code t s
  let D := dualSnrChannelDeviation code t s
  let H := dualSnrSigma code t s
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let α := c / (1 + s * (1 - c))
  let L (ω : DualSnrSample code) :=
    ((1 + s) * frobNormSq (C ω) - frobNorm (A ω) * frobNorm (D ω)) / α
  have hc := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hd : 0 < 1 + s * (1 - c) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hs (sub_nonneg.mpr hc₁.le))
  have hα : 0 < α := div_pos hc hd
  obtain ⟨hA, hB, hC⟩ := dualSnrCovarianceEntries_stronglyMeasurable code t s
  have hL : @Measurable (DualSnrSample code) ℝ H inferInstance L := by
    letI : MeasurableSpace (DualSnrSample code) := H
    have hA' (i j : Fin k) : Measurable (fun ω => A ω i j) := (hA i j).measurable
    have hB' (i j : Fin n) : Measurable (fun ω => B ω i j) := (hB i j).measurable
    have hC' (i : Fin k) (j : Fin n) : Measurable (fun ω => C ω i j) := (hC i j).measurable
    unfold L frobNorm frobNormSq D dualSnrChannelDeviation
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hPoint : ∀ᵐ ω ∂μ, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧ L ω ≤ (Q * A ω).trace := by
    filter_upwards [dualSnrCovarianceBlock_posSemidef code t s,
      dualSnrChannelCovariance_noiseSplit code hP hN1 t hs,
      dualSnrCovarianceBlock_noisePeeled code hP hN1 t hs] with ω hBlock hSplit hPeeled
    have hSymB := posSemidef_isSymm (posSemidef_fromBlocks_botRight hBlock)
    have hSymD : (D ω).IsSymm := by
      simp [D, dualSnrChannelDeviation, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hSymB.eq]
    obtain ⟨Q, hSym, hProj, hTrace, hIneq⟩ := block_psd_frob_bound_proj hnk hPeeled hs hα.le hSymD
      (scaled_B1_identity hc₁ hs hSplit)
    refine ⟨Q, hSym, hProj, hTrace, (div_le_iff₀ hα).2 ?_⟩
    change (1 + s) * frobNormSq (C ω) - frobNorm (A ω) * frobNorm (D ω) ≤
      (Q * A ω).trace * α
    rw [mul_comm (Q * A ω).trace α]
    linarith only [hIneq]
  obtain ⟨Q, hQm, hQp, hQ⟩ := exists_measurable_projection_trace_bound hnk
    (fun i j => (hA i j).measurable) hL hPoint
  refine ⟨Q, fun i j => (hQm i j).stronglyMeasurable, ?_, ?_⟩
  · intro ω
    obtain ⟨hSym, hIdem, hTrace⟩ := hQp ω
    exact ⟨hSym, hIdem, hTrace, idempotent_matrix_rank_eq_of_trace hIdem hTrace⟩
  · filter_upwards [hQ] with ω hω
    have h := (div_le_iff₀ hα).1 hω
    rw [mul_comm (Q ω * A ω).trace α] at h
    linarith only [h]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
