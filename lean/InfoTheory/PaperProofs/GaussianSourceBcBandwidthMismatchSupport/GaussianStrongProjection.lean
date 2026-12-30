import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRankBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTowerTrace
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ConditionalTrace

/-! The strong-posterior projection for the compression comparison. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Conditional averaging preserves positive semidefiniteness of an
entrywise integrable matrix field. -/
theorem conditionalMatrixMean_posSemidef {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {A : Ω → Matrix ι ι ℝ} (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ)
    (hA : ∀ᵐ ω ∂μ, (A ω).PosSemidef) :
    ∀ᵐ ω ∂μ, (@conditionalMatrixMean Ω ι ι mΩ μ H A ω).PosSemidef := by
  letI : MeasurableSpace Ω := mΩ
  have hInt : Integrable (fun ω i j => A ω i j) μ :=
    Integrable.of_eval fun i => Integrable.of_eval fun j => hAi i j
  have hConvex : Convex ℝ {B : ι → ι → ℝ | (show Matrix ι ι ℝ from B).PosSemidef} := by
    intro A hA B hB a b ha hb _
    exact (Matrix.PosSemidef.smul hA ha).add (Matrix.PosSemidef.smul hB hb)
  have hClosed : IsClosed {B : ι → ι → ℝ | (show Matrix ι ι ℝ from B).PosSemidef} :=
    isClosed_setOfPred_posSemidef
  have hPsd := hConvex.condExp_mem hH hInt hClosed hA
  have hCoord (i j : ι) :
      (fun ω => μ[fun ω i j => A ω i j | H] ω i j) =ᵐ[μ]
        fun ω => conditionalMatrixMean μ H A ω i j := by
    let row : (ι → ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.proj (φ := fun _ => ι → ℝ) i
    let entry : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (φ := fun _ => ℝ) j
    exact (entry.comp row).comp_condExp_comm hInt
  filter_upwards [hPsd, ae_all_iff.mpr fun i => ae_all_iff.mpr (hCoord i)] with ω hPsdω hω
  have hEq : (μ[fun ω i j => A ω i j | H] ω : Matrix ι ι ℝ) = conditionalMatrixMean μ H A ω :=
    Matrix.ext hω
  exact hEq ▸ hPsdω

/-- The posterior after observing the strong output and source side
information has integrable entries and is positive semidefinite. -/
theorem dualSnrStrongPosteriorCovariance_moments {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) :
    (∀ i j, Integrable (fun ω => dualSnrStrongPosteriorCovariance code t ω i j) (dualSnrMeasure code)) ∧
      ∀ᵐ ω ∂dualSnrMeasure code, (dualSnrStrongPosteriorCovariance code t ω).PosSemidef := by
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let μ := dualSnrMeasure code
  let ν := code.prob.prod (awgnNoise k 1)
  let H := MeasurableSpace.comap (strongSnrObservation code t) inferInstance
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  let S := code.S ∘ (Prod.fst : StrongSnrSample code → code.Ω)
  let f (ω : DualSnrSample code) : StrongSnrSample code := (ω.1, ω.2.1)
  have hF : MeasurePreserving f μ ν := by
    exact measurePreserving_fst.comp (measurePreserving_prodAssoc code.prob (awgnNoise k 1) (awgnNoise n 1)).symm
  have hH := (strongSnrObservation_measurable code t).comap_le
  have hSourceLaw : MeasurePreserving code.S code.prob (awgnNoise k 1) :=
    ⟨code.S_meas, code.S_law⟩
  have hSource (i : Fin k) : MemLp (fun ω => code.S ω i) 4 code.prob :=
    ((memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i)).comp_measurePreserving hSourceLaw
  have hS (i : Fin k) : MemLp (fun ω => S ω i) 4 ν :=
    (hSource i).comp_measurePreserving measurePreserving_fst
  constructor
  · intro i j
    exact hF.integrable_comp_of_integrable
      ((conditionalCrossCovariance_entry_memLp H i j (hS i) (hS j)).integrable (by norm_num))
  · exact hF.quasiMeasurePreserving.ae
      (conditionalCovariance_posSemidef hH (fun i => (hS i).mono_exponent (by norm_num)))

/-- The difference between the source posterior and the conditionally
averaged strong posterior, evaluated on the actual observations. -/
def dualSnrStrongPosteriorDifference {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ)
    (ω : DualSnrSample code) : Matrix (Fin k) (Fin k) ℝ :=
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  dualSnrSourceCovariance code t s ω -
    conditionalMatrixMean (dualSnrMeasure code) (dualSnrSigma code t s)
      (dualSnrStrongPosteriorCovariance code t) ω

/-- The compression argument has an observation-measurable rank-`n`
projection realizing its strong-posterior covariance comparison. -/
theorem dualSnrStrongPosterior_projection_bound {P N1 N2 : ℝ} {k n : ℕ}
    (hnk : n < k) (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ) ∧ (Q ω).rank = n) ∧
      ∀ᵐ ω ∂dualSnrMeasure code,
        (1 + s) * frobNormSq (dualSnrCrossCovariance code t s ω) ≤
          (Q ω * dualSnrStrongPosteriorDifference code t s ω).trace +
            frobNorm (dualSnrSourceCovariance code t s ω) * frobNorm (dualSnrChannelDeviation code t s ω) := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let μ := dualSnrMeasure code
  let H := dualSnrSigma code t s
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let F := dualSnrStrongPosteriorDifference code t s
  let A := dualSnrSourceCovariance code t s
  let B := dualSnrChannelCovariance code t s
  let C := dualSnrCrossCovariance code t s
  let D := dualSnrChannelDeviation code t s
  let L (ω : DualSnrSample code) :=
    (1 + s) * frobNormSq (C ω) - frobNorm (A ω) * frobNorm (D ω)
  have hH := dualSnrSigma_le code t s
  obtain ⟨hA, hB, hC⟩ := dualSnrCovarianceEntries_stronglyMeasurable code t s
  have hFm (i j : Fin k) : StronglyMeasurable[H] (fun ω => F ω i j) :=
    (hA i j).sub stronglyMeasurable_condExp
  have hLm : @Measurable (DualSnrSample code) ℝ H inferInstance L := by
    letI : MeasurableSpace (DualSnrSample code) := H
    have hA' (i j : Fin k) : Measurable (fun ω => A ω i j) := (hA i j).measurable
    have hB' (i j : Fin n) : Measurable (fun ω => B ω i j) := (hB i j).measurable
    have hC' (i : Fin k) (j : Fin n) : Measurable (fun ω => C ω i j) := (hC i j).measurable
    unfold L frobNorm frobNormSq D dualSnrChannelDeviation
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨hA₁Int, hA₁Psd⟩ := dualSnrStrongPosteriorCovariance_moments code t
  have hMean := conditionalMatrixMean_posSemidef hH hA₁Int hA₁Psd
  have hPoint : ∀ᵐ ω ∂μ, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧ L ω ≤ (Q * F ω).trace := by
    filter_upwards [dualSnrStrongPosteriorCovariance_block_posSemidef code t s, hMean] with ω hBlock hMeanω
    change (Matrix.fromBlocks (F ω) (C ω) (C ω)ᵀ (B ω)).PosSemidef at hBlock
    have hF := posSemidef_fromBlocks_topLeft hBlock
    have hAminus : (A ω - F ω).PosSemidef := by
      have hEq : A ω - F ω = conditionalMatrixMean μ H (dualSnrStrongPosteriorCovariance code t) ω := by
        change A ω - (A ω - _) = _
        abel
      rwa [hEq]
    have hAω : (A ω).PosSemidef := by
      have h := hF.add hAminus
      rwa [show F ω + (A ω - F ω) = A ω by abel] at h
    have hFrob := frobNorm_mono_of_posSemidef hF hAω hAminus
    have hBsymm : (dualSnrChannelCovariance code t s ω).IsSymm :=
      posSemidef_isSymm (posSemidef_fromBlocks_botRight hBlock)
    have hDsymm : (D ω).IsSymm := by
      simp [D, dualSnrChannelDeviation, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_smul, hBsymm.eq]
    have hBd : (1 + s) • B ω = (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + D ω := by
      simp only [D, dualSnrChannelDeviation, one_smul]
      abel
    obtain ⟨Q, hSym, hIdem, hTrace, h⟩ := block_psd_frob_bound_proj hnk hBlock hs zero_le_one hDsymm hBd
    have hMul : frobNorm (F ω) * frobNorm (D ω) ≤ frobNorm (A ω) * frobNorm (D ω) :=
      mul_le_mul_of_nonneg_right hFrob (Real.sqrt_nonneg _)
    refine ⟨Q, hSym, hIdem, hTrace, ?_⟩
    change (1 + s) * frobNormSq (C ω) - frobNorm (A ω) * frobNorm (D ω) ≤ (Q * F ω).trace
    simp only [one_mul] at h
    linarith only [h, hMul]
  obtain ⟨Q, hQm, hQ, hBound⟩ := exists_measurable_projection_trace_bound hnk
    (fun i j => (hFm i j).measurable) hLm hPoint
  refine ⟨Q, fun i j => (hQm i j).stronglyMeasurable, ?_, ?_⟩
  · intro ω
    obtain ⟨hSym, hIdem, hTrace⟩ := hQ ω
    exact ⟨hSym, hIdem, hTrace, idempotent_matrix_rank_eq_of_trace hIdem hTrace⟩
  · filter_upwards [hBound] with ω hω
    dsimp only [L] at hω
    linarith only [hω]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
