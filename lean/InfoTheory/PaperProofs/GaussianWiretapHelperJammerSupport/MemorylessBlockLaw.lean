import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.MemorylessLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodebookDraw
import Lean.Util.CollectAxioms

/-! Exact product observations for the memoryless helper code. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational.MemorylessLaw

variable (law : MemorylessLaw)

/-- One helper and one standard-noise sample, drawn independently. -/
def noisePair : Measure (ℝ × ℝ) := law.helper.prod (gaussianReal 0 1)

instance : IsProbabilityMeasure law.noisePair := by unfold noisePair; infer_instance

private def observe (b τ : ℝ) (p : law.Aux × (ℝ × ℝ)) : ℝ :=
  law.encode p.1 + b * p.2.1 + τ * p.2.2

private theorem measurable_observe (b τ : ℝ) : Measurable (law.observe b τ) :=
  ((law.measurable_encode.comp measurable_fst).add (by fun_prop)).add (by fun_prop)

private theorem observationKernel_row (a : law.Aux) (b τ : ℝ) :
    law.observationKernel b τ a = law.noisePair.map (fun z => law.observe b τ (a, z)) := by
  unfold observationKernel
  change ((Kernel.id ×ₖ Kernel.const law.Aux law.noisePair).map (law.observe b τ)) a = _
  rw [Kernel.map_apply _ (law.measurable_observe b τ), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (law.measurable_observe b τ) (by fun_prop)]
  rfl

private theorem observationJoint_sample (b τ : ℝ) :
    law.observationJoint b τ =
      (law.aux.prod law.noisePair).map (fun p => (p.1, law.observe b τ p)) := by
  have h := measurable_fst.prodMk (law.measurable_observe b τ)
  ext S hS
  rw [observationJoint, Measure.compProd_apply hS, Measure.map_apply h hS,
    Measure.prod_apply (h hS)]
  apply lintegral_congr
  intro a
  have hRow : Measurable (fun z : ℝ × ℝ => law.observe b τ (a, z)) :=
    (law.measurable_observe b τ).comp (measurable_const.prodMk measurable_id)
  rw [law.observationKernel_row a b τ, Measure.map_apply hRow (measurable_prodMk_left hS)]
  rfl

/-- The scalar observation is the pushforward of the independent auxiliary, helper,
and standard-noise samples. -/
theorem observationJoint_samples (b τ : ℝ) :
    law.observationJoint b τ = (law.aux.prod law.noisePair).map
      (fun p => (p.1, law.encode p.1 + b * p.2.1 + τ * p.2.2)) :=
  law.observationJoint_sample b τ

private def blockObserve (b τ : ℝ) {n : ℕ}
    (p : (Fin n → law.Aux) × (Fin n → ℝ × ℝ)) : Block n :=
  fun i => law.observe b τ (p.1 i, p.2 i)

private theorem measurable_blockObserve (b τ : ℝ) (n : ℕ) :
    Measurable (law.blockObserve b τ (n := n)) := by
  exact measurable_pi_iff.mpr fun i =>
    (law.measurable_observe b τ).comp (by fun_prop)

/-- Each codeword sees independent channel uses with the common helper distribution. -/
def blockKernel (b τ : ℝ) (n : ℕ) : Kernel (Fin n → law.Aux) (Block n) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → law.Aux) (Measure.pi fun _ : Fin n => law.noisePair)).map
    (law.blockObserve b τ)

instance (b τ : ℝ) (n : ℕ) : IsMarkovKernel (law.blockKernel b τ n) :=
  Kernel.IsMarkovKernel.map _ (law.measurable_blockObserve b τ n)

/-- The operational conditional output law of a fixed word is a product of rows. -/
theorem blockKernel_apply (b τ : ℝ) {n : ℕ} (a : Fin n → law.Aux) :
    law.blockKernel b τ n a = Measure.pi (fun i => law.observationKernel b τ (a i)) := by
  let f (i : Fin n) (z : ℝ × ℝ) := law.observe b τ (a i, z)
  have hf (i : Fin n) : Measurable (f i) :=
    (law.measurable_observe b τ).comp (measurable_const.prodMk measurable_id)
  let (i : Fin n) : IsProbabilityMeasure (law.noisePair.map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  unfold blockKernel
  rw [Kernel.map_apply _ (law.measurable_blockObserve b τ n), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (law.measurable_blockObserve b τ n) (by fun_prop)]
  change (Measure.pi (fun _ : Fin n => law.noisePair)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  exact (law.observationKernel_row (a i) b τ).symm

/-- The same fixed-word kernel may draw the helper block and noise block separately,
as in the operational code. -/
theorem blockKernel_apply_independent (b τ : ℝ) {n : ℕ} (a : Fin n → law.Aux) :
    law.blockKernel b τ n a = ((Measure.pi (fun _ : Fin n => law.helper)).prod (standardNoise n)).map
      (fun p i => law.encode (a i) + b * p.1 i + τ * p.2 i) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let ν := Measure.pi fun _ : Fin n => law.noisePair
  have he : ν.map e = (Measure.pi (fun _ : Fin n => law.helper)).prod (standardNoise n) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => law.helper) (fun _ => gaussianReal 0 1)).map_eq
  rw [← he, Measure.map_map (by fun_prop) e.measurable]
  unfold blockKernel
  rw [Kernel.map_apply _ (law.measurable_blockObserve b τ n), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (law.measurable_blockObserve b τ n) (by fun_prop)]
  rfl

/-- The iid auxiliary and its physical block observation are the corresponding
product of one-letter joint measures. -/
theorem blockJoint_product (b τ : ℝ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => law.aux) ⊗ₘ law.blockKernel b τ n) =
      (Measure.pi (fun _ : Fin n => law.observationJoint b τ)).map
        (MeasurableEquiv.arrowProdEquivProdArrow law.Aux ℝ (Fin n)) := by
  let μ := Measure.pi (fun _ : Fin n => law.aux)
  let ν := Measure.pi (fun _ : Fin n => law.noisePair)
  let f : law.Aux × (ℝ × ℝ) → law.Aux × ℝ := fun p => (p.1, law.observe b τ p)
  let g : (Fin n → law.Aux) × (Fin n → ℝ × ℝ) → (Fin n → law.Aux) × Block n :=
    fun p => (p.1, law.blockObserve b τ p)
  have hf : Measurable f := measurable_fst.prodMk (law.measurable_observe b τ)
  have hg : Measurable g := measurable_fst.prodMk (law.measurable_blockObserve b τ n)
  have hP : MeasurePreserving f (law.aux.prod law.noisePair) (law.observationJoint b τ) :=
    ⟨hf, (law.observationJoint_sample b τ).symm⟩
  have hProduct := MimoIcConstantDof.iid_pair_map (n := n) law.aux law.noisePair
    (law.observationJoint b τ) f hP
  let e := MeasurableEquiv.arrowProdEquivProdArrow law.Aux ℝ (Fin n)
  have hMapped : (μ.prod ν).map g = (Measure.pi (fun _ : Fin n => law.observationJoint b τ)).map e := by
    rw [← hProduct.map_eq, Measure.map_map e.measurable hProduct.measurable]
    rfl
  rw [← hMapped]
  ext S hS
  rw [Measure.compProd_apply hS, Measure.map_apply hg hS, Measure.prod_apply (hg hS)]
  apply lintegral_congr
  intro a
  unfold blockKernel
  rw [Kernel.map_apply _ (law.measurable_blockObserve b τ n), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (law.measurable_blockObserve b τ n) (by fun_prop),
    Measure.map_apply ((law.measurable_blockObserve b τ n).comp (by fun_prop))
      (measurable_prodMk_left hS)]
  rfl

open Lean in
run_cmd do
  for decl in [``blockKernel_apply, ``blockKernel_apply_independent, ``blockJoint_product] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational.MemorylessLaw
