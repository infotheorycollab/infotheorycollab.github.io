import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CausalOutputPair
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport

/-! The message and joint output law of a finite relay code. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory GaussianDhtAffineBridge

variable {n M : ℕ}

/-- Given the message, the output kernel generates the actual channel observations. -/
def outputsKernel (code : RelayCode n M) (a b : ℝ) : Kernel (Fin M) (OutputPair n) :=
  (Kernel.id ×ₖ Kernel.const (Fin M) ((awgnNoise n 1).prod (awgnNoise n 1))).map
    (fun p ↦ code.outputs a b p.1 p.2)

theorem measurable_outputs_on_message (code : RelayCode n M) (a b : ℝ) :
    Measurable (fun p : Fin M × OutputPair n ↦ code.outputs a b p.1 p.2) :=
  measurable_from_prod_countable_right (code.outputs_measurable a b)

instance (code : RelayCode n M) (a b : ℝ) : IsMarkovKernel (code.outputsKernel a b) :=
  Kernel.IsMarkovKernel.map _ (code.measurable_outputs_on_message a b)

theorem outputsKernel_apply (code : RelayCode n M) (a b : ℝ) (m : Fin M) :
    code.outputsKernel a b m = code.outputsLaw a b m := by
  have hm := code.measurable_outputs_on_message a b
  rw [outputsKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm
      (show Measurable (Prod.mk m : OutputPair n → Fin M × OutputPair n) from measurable_prodMk_left)]
  rfl

/-- Sampling the message and the independent noise blocks gives this joint law. -/
theorem joint_outputsLaw_eq_compProd (code : RelayCode n M) (a b : ℝ) (hM : 0 < M) :
    ((uniformFin hM).toMeasure.prod ((awgnNoise n 1).prod (awgnNoise n 1))).map
      (fun p ↦ (p.1, code.outputs a b p.1 p.2)) = (uniformFin hM).toMeasure ⊗ₘ code.outputsKernel a b := by
  have hm := code.measurable_outputs_on_message a b
  ext S hS
  rw [Measure.map_apply (measurable_fst.prodMk hm) hS, Measure.prod_apply ((measurable_fst.prodMk hm) hS),
    Measure.compProd_apply hS]
  exact lintegral_congr fun m ↦ by
    rw [code.outputsKernel_apply a b m, outputsLaw,
      Measure.map_apply (code.outputs_measurable a b m) (measurable_prodMk_left hS)]
    rfl

/-- The joint conditional reference divergence is finite under the original average-power code constraint. -/
theorem joint_outputsLaw_kl_finite (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := (awgnNoise n 1).prod (awgnNoise n 1)
    let μ := (uniformFin hM).toMeasure
    klDiv ((μ.prod Q).map (fun p ↦ (p.1, code.outputs a b p.1 p.2))) (μ.prod Q) ≠ ⊤ := by
  intro Q μ
  rw [code.joint_outputsLaw_eq_compProd a b hM, ← Measure.compProd_const,
    klDiv_common_marginal_eq_lintegral]
  simp_rw [code.outputsKernel_apply a b, Kernel.const_apply]
  rw [lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun m _ ↦ ENNReal.mul_ne_top
    (code.outputsLaw_kl_finite_of_power a b m hPow) (measure_ne_top _ _)

/-- Finite per-message moments give a finite moment under the joint output marginal. -/
theorem outputs_marginal_integrable (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    (f : OutputPair n → ℝ) (hf : Measurable f) (hInt : ∀ m, Integrable f (code.outputsLaw a b m)) :
    let Q := (awgnNoise n 1).prod (awgnNoise n 1)
    let μ := (uniformFin hM).toMeasure
    Integrable (fun p : Fin M × OutputPair n ↦ f (code.outputs a b p.1 p.2)) (μ.prod Q) := by
  intro Q μ
  let g : Fin M × OutputPair n → Fin M × OutputPair n := fun p ↦ (p.1, code.outputs a b p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk (code.measurable_outputs_on_message a b)
  have hF : Integrable (fun p : Fin M × OutputPair n ↦ f p.2) ((μ.prod Q).map g) := by
    rw [show (μ.prod Q).map g = μ ⊗ₘ code.outputsKernel a b from code.joint_outputsLaw_eq_compProd a b hM]
    apply (Measure.integrable_compProd_iff (hf.comp measurable_snd).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun m ↦ ?_, Integrable.of_finite⟩
    change Integrable f (code.outputsKernel a b m)
    rw [code.outputsKernel_apply a b m]
    exact hInt m
  exact (integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable hg.aemeasurable).mp hF

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
