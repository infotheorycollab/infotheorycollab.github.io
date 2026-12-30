import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd

/-! A log-determinant lower bound implies the corresponding mean-trace lower bound. -/

noncomputable section

open MeasureTheory Matrix Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Hadamard's determinant bound and the tangent bound for the logarithm at a positive d. -/
theorem gaussianLogDet_le_trace_tangent {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {d : ℝ} (hd : 0 < d) :
    log A.det ≤ (k : ℝ) * log d + A.trace / d - (k : ℝ) := by
  have hDiag : ∀ i : Fin k, 0 < A i i := posDef_diag_pos hA
  have hProd : 0 < ∏ i : Fin k, A i i := Finset.prod_pos fun i _ => hDiag i
  calc
    log A.det ≤ log (∏ i : Fin k, A i i) :=
      (log_le_log_iff hA.det_pos hProd).mpr (posDef_det_le_prod_diag hA)
    _ = ∑ i : Fin k, log (A i i) := log_prod (fun i _ => (hDiag i).ne')
    _ ≤ ∑ i : Fin k, (log d + A i i / d - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := log_le_sub_one_of_pos (div_pos (hDiag i) hd)
      rw [log_div (hDiag i).ne' hd.ne'] at h
      linarith
    _ = _ := by
      simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_div]

/-- A determinant bound on the geometric mean of a posterior covariance also
bounds its arithmetic mean. The pointwise tangent is integrated directly, so
no hypothesis on integrability of the logarithm of the trace is needed. -/
theorem gaussianTrace_ge_of_logDet_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    {A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ᵐ ω ∂μ, (A ω).PosDef)
    (hTrace : Integrable (fun ω => (A ω).trace) μ)
    (hLogDet : Integrable (fun ω => log (A ω).det) μ)
    {d : ℝ} (hd : 0 < d)
    (hLog : log d ≤ (∫ ω, log (A ω).det ∂μ) / (k : ℝ)) :
    d ≤ (∫ ω, (A ω).trace ∂μ) / (k : ℝ) := by
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hPointwise := hA.mono (fun _ h => gaussianLogDet_le_trace_tangent h hd)
  have hTangent := integral_mono_ae hLogDet
    (((integrable_const ((k : ℝ) * log d)).add (hTrace.div_const d)).sub
      (integrable_const (k : ℝ))) hPointwise
  change (∫ ω, log (A ω).det ∂μ) ≤
    ∫ ω, (k : ℝ) * log d + (A ω).trace / d - (k : ℝ) ∂μ at hTangent
  have hTraceAdd : Integrable (fun ω => (k : ℝ) * log d + (A ω).trace / d) μ :=
    (integrable_const _).add (hTrace.div_const d)
  rw [integral_sub hTraceAdd (integrable_const (k : ℝ)),
    integral_add (integrable_const _) (hTrace.div_const d), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, integral_div] at hTangent
  have hLower := (le_div_iff₀ hk₀).mp hLog
  have hRatio : (k : ℝ) ≤ (∫ ω, (A ω).trace ∂μ) / d := by linarith
  apply (le_div_iff₀ hk₀).mpr
  rw [mul_comm d]
  exact (le_div_iff₀ hd).mp hRatio

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
