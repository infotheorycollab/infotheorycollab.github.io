import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMaximalError
import Mathlib.MeasureTheory.Integral.Prod

/-! A maximal digital error guarantee also controls source-weighted error. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A maximal error bound controls any nonnegative integrable distortion
weight selected from the data independent of digital channel noise. -/
theorem awgn_maximalError_weighted_loss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {r M : ℕ} (C : AwgnCode r M)
    (N : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ m, awgnErrorProb C N m ≤ ENNReal.ofReal ε)
    (msg : Ω → Fin M) (hMsg : Measurable msg) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw₀ : ∀ ω, 0 ≤ w ω) :
    let ν := awgnNoise r N
    let E := {z : Ω × (Fin r → ℝ) | C.decoder (C.encoder (msg z.1) + z.2) ≠ msg z.1}
    let F := E.indicator (w ∘ Prod.fst)
    Integrable F (μ.prod ν) ∧ (∫ z, F z ∂(μ.prod ν)) ≤ ε * ∫ ω, w ω ∂μ := by
  intro ν E F
  have hE : MeasurableSet E := (measurableSet_eq_fun (C.measurable_decoder.comp
    (((measurable_of_finite C.encoder).comp (hMsg.comp measurable_fst)).add measurable_snd))
    (hMsg.comp measurable_fst)).compl
  have hFst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hInt : Integrable F (μ.prod ν) := (hFst.integrable_comp_of_integrable hw).indicator hE
  refine ⟨hInt, ?_⟩
  have hEach (ω : Ω) : (∫ z, F (ω, z) ∂ν) = w ω * (awgnErrorProb C N (msg ω)).toReal := by
    let A := {z : Fin r → ℝ | C.decoder (C.encoder (msg ω) + z) ≠ msg ω}
    have hA : MeasurableSet A := (measurableSet_eq_fun
      (C.measurable_decoder.comp (measurable_const.add measurable_id)) measurable_const).compl
    change (∫ z, A.indicator (fun _ => w ω) z ∂ν) = _
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rfl
  rw [integral_prod F hInt, ← integral_const_mul]
  refine integral_mono hInt.integral_prod_left (hw.const_mul ε) fun ω => ?_
  rw [hEach]
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hε (hMax (msg ω)))
    (hw₀ ω)).trans_eq (mul_comm _ _)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
