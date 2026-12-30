import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongProjection

/-! Integrated versions of the two projected covariance bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem dualSnrCovariance_integrate_projected_bound {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (t s : ℝ) {T : DualSnrSample code → ℝ} (hT : Integrable T (dualSnrMeasure code))
    (hPoint : ∀ᵐ ω ∂dualSnrMeasure code,
      (1 + s) * frobNormSq (dualSnrCrossCovariance code t s ω) ≤ T ω +
        frobNorm (dualSnrSourceCovariance code t s ω) * frobNorm (dualSnrChannelDeviation code t s ω)) :
    let μ := dualSnrMeasure code
    (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
      ((∫ ω, T ω ∂μ) / (k : ℝ)) +
        Real.sqrt (frobBracket μ k (dualSnrSourceCovariance code t s) *
          frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro μ
  let A := dualSnrSourceCovariance code t s
  let C := dualSnrCrossCovariance code t s
  let D := dualSnrChannelDeviation code t s
  obtain ⟨_, hA, _, hC, hD, hProd⟩ := dualSnrCovariance_integrability code hρ t s
  change Integrable (fun ω => frobNormSq (A ω)) μ at hA
  change Integrable (fun ω => frobNormSq (C ω)) μ at hC
  change Integrable (fun ω => frobNormSq (D ω)) μ at hD
  change Integrable (fun ω => frobNorm (A ω) * frobNorm (D ω)) μ at hProd
  have hIneq : (∫ ω, (1 + s) * frobNormSq (C ω) ∂μ) ≤
      ∫ ω, T ω + frobNorm (A ω) * frobNorm (D ω) ∂μ :=
    integral_mono_ae (hC.const_mul (1 + s)) (hT.add hProd) hPoint
  rw [integral_const_mul, integral_add hT hProd] at hIneq
  have hCS := integral_sqrt_mul_sqrt_le hA hD
    (fun ω => frobNormSq_nonneg (A ω)) (fun ω => frobNormSq_nonneg (D ω)) hProd
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let a := ∫ ω, frobNormSq (A ω) ∂μ
  let d := ∫ ω, frobNormSq (D ω) ∂μ
  have ha : 0 ≤ a := integral_nonneg fun ω => frobNormSq_nonneg (A ω)
  have hd : 0 ≤ d := integral_nonneg fun ω => frobNormSq_nonneg (D ω)
  have hScale : Real.sqrt a * Real.sqrt d / (k : ℝ) =
      Real.sqrt (a / (k : ℝ) * (d / (k : ℝ))) := by
    rw [Real.sqrt_mul (div_nonneg ha hk₀.le), Real.sqrt_div ha, Real.sqrt_div hd]
    have hk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk₀.le
    field_simp [hk₀.ne', (Real.sqrt_pos.mpr hk₀).ne']
    rw [hk_sq, mul_assoc]
  change (1 + s) * ((∫ ω, frobNormSq (C ω) ∂μ) / (k : ℝ)) ≤
    ((∫ ω, T ω ∂μ) / (k : ℝ)) + Real.sqrt (a / (k : ℝ) * (d / (k : ℝ)))
  rw [← hScale, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hIneq.trans (add_le_add le_rfl hCS)) hk₀.le

/-- The actual rank refinement of the covariance inequality in Theorem 1(b),
with its `1/k` normalization and a projection measurable in the observations. -/
theorem dualSnrCovariance_integrated_rank_bound {P N1 N2 : ℝ} {k n : ℕ} (hnk : n < k)
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let c := cParam P N1
    let μ := dualSnrMeasure code
    let A := dualSnrSourceCovariance code t s
    ∃ Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) ∧
      (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
        (c / (1 + s * (1 - c))) * ((∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ)) +
          Real.sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro c μ A
  have hk : 0 < k := Nat.zero_le n |>.trans_lt hnk
  let α := c / (1 + s * (1 - c))
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  obtain ⟨Q, hQm, hQ, hPoint⟩ := dualSnrCovariance_rank_refinement hnk code hP hN1 t hs
  have hA (i j : Fin k) : Integrable (fun ω => A ω i j) μ :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code t s) i j (hS i) (hS j)).integrable
      (by norm_num)
  have hQA : Integrable (fun ω => (Q ω * A ω).trace) μ :=
    integralTraceProjection_integrable
      (fun i j => ((hQm i j).mono (dualSnrSigma_le code t s)).aestronglyMeasurable)
      (ae_of_all _ fun ω => ⟨(hQ ω).1, (hQ ω).2.1⟩) hA
  have h : (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
      (∫ ω, α * (Q ω * A ω).trace ∂μ) / (k : ℝ) +
        Real.sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s)) :=
    dualSnrCovariance_integrate_projected_bound hk code hρ t s (hQA.const_mul α) hPoint
  rw [integral_const_mul, mul_div_assoc] at h
  exact ⟨Q, hQm, fun ω => ⟨(hQ ω).1, (hQ ω).2.1, (hQ ω).2.2.2⟩, h⟩

/-- The covariance part of the first compression differential inequality,
with both traces kept on the original sample and the true strong posterior. -/
theorem dualSnrStrongPosterior_integrated_rank_bound {P N1 N2 : ℝ} {k n : ℕ} (hnk : n < k)
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let μ := dualSnrMeasure code
    let A := dualSnrSourceCovariance code t s
    let A₁ := dualSnrStrongPosteriorCovariance code t
    ∃ Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) ∧
      (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
        ((∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ)) - ((∫ ω, (Q ω * A₁ ω).trace ∂μ) / (k : ℝ)) +
          Real.sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro μ A A₁
  let ambient : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) := ambient
  have hk : 0 < k := Nat.zero_le n |>.trans_lt hnk
  let H := dualSnrSigma code t s
  letI : MeasurableSpace (DualSnrSample code) := ambient
  let E := @conditionalMatrixMean (DualSnrSample code) (Fin k) (Fin k) ambient μ H A₁
  let F := dualSnrStrongPosteriorDifference code t s
  have hH := dualSnrSigma_le code t s
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hA (i j : Fin k) : Integrable (fun ω => A ω i j) μ :=
    (conditionalCrossCovariance_entry_memLp (mΩ := ambient) H i j (hS i) (hS j)).integrable
      (by norm_num)
  have hA₁ := (dualSnrStrongPosteriorCovariance_moments code t).1
  have hE (i j : Fin k) : Integrable (fun ω => E ω i j) μ := by
    change Integrable (μ[(fun ω => A₁ ω i j) | H]) μ
    exact integrable_condExp
  have hF (i j : Fin k) : Integrable (fun ω => F ω i j) μ := (hA i j).sub (hE i j)
  obtain ⟨Q, hQm, hQ, hPoint⟩ := dualSnrStrongPosterior_projection_bound hnk code t hs
  have hProj : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω :=
    ae_of_all _ fun ω => ⟨(hQ ω).1, (hQ ω).2.1⟩
  have hQAmbient (i j : Fin k) :
      @AEStronglyMeasurable (DualSnrSample code) ℝ _ ambient ambient (fun ω => Q ω i j) μ :=
    ((hQm i j).mono hH).aestronglyMeasurable
  have hQF := integralTraceProjection_integrable hQAmbient hProj hF
  have hQA := integralTraceProjection_integrable hQAmbient hProj hA
  have hQE := integralTraceProjection_integrable hQAmbient hProj hE
  have hBound : (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
      (∫ ω, (Q ω * F ω).trace ∂μ) / (k : ℝ) +
        Real.sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s)) :=
    dualSnrCovariance_integrate_projected_bound hk code hρ t s hQF hPoint
  have hTower : (∫ ω, (Q ω * E ω).trace ∂μ) = ∫ ω, (Q ω * A₁ ω).trace ∂μ :=
    integral_trace_mul_condExp_projection hH (fun i j => (hQm i j).aestronglyMeasurable) hProj hA₁
  have hSubtract (ω : DualSnrSample code) :
      (Q ω * F ω).trace = (Q ω * A ω).trace - (Q ω * E ω).trace := by
    change (Q ω * (A ω - E ω)).trace = _
    rw [Matrix.mul_sub, Matrix.trace_sub]
  simp_rw [hSubtract] at hBound
  rw [integral_sub hQA hQE, hTower, sub_div] at hBound
  exact ⟨Q, hQm, fun ω => ⟨(hQ ω).1, (hQ ω).2.1, (hQ ω).2.2.2⟩, hBound⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
