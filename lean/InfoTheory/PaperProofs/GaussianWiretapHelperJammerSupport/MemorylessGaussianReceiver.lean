import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.MemorylessLaw
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianRegression
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Lean.Util.CollectAxioms

/-! Full support of the memoryless receiver and its product-reference law. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational.MemorylessLaw

open CascadeRateDistortion (cascade_gaussian_scalar_kl)
open GaussianDhtAffineBridge (klDiv_common_marginal_eq_lintegral)
open MimoIcConstantDof (jointMutualInformation_le_klDiv_prod)

variable (law : MemorylessLaw)

private theorem receiverKernel_apply (b : ℝ) (a : law.Aux) {S : Set ℝ} (hS : MeasurableSet S) :
    law.observationKernel b 1 a S =
      ∫⁻ j, (gaussianReal (law.encode a + b * j) 1) S ∂law.helper := by
  let F : law.Aux × (ℝ × ℝ) → ℝ := fun p => law.encode p.1 + b * p.2.1 + 1 * p.2.2
  have hF : Measurable F :=
    ((law.measurable_encode.comp measurable_fst).add (by fun_prop)).add (by fun_prop)
  change ((Kernel.id ×ₖ Kernel.const law.Aux (law.helper.prod (gaussianReal 0 1))).map F) a S = _
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hF (by fun_prop),
    Measure.map_apply (hF.comp (by fun_prop)) hS,
    Measure.prod_apply ((hF.comp (by fun_prop)) hS)]
  apply lintegral_congr
  intro j
  change gaussianReal 0 1 ((fun z => law.encode a + b * j + 1 * z) ⁻¹' S) = _
  simp only [one_mul]
  rw [← Measure.map_apply (by fun_prop) hS, gaussianReal_map_const_add, zero_add]

/-- A unit Gaussian noise mixture and Lebesgue measure have the same null sets
for every auxiliary input, including when the independent helper is discrete. -/
theorem receiverKernel_equivalent_volume (b : ℝ) (a : law.Aux) :
    law.observationKernel b 1 a ≪ volume ∧ volume ≪ law.observationKernel b 1 a := by
  refine ⟨Measure.AbsolutelyContinuous.mk ?_, Measure.AbsolutelyContinuous.mk ?_⟩
  · intro S hS hNull
    rw [law.receiverKernel_apply b a hS]
    have hAll (j : ℝ) : gaussianReal (law.encode a + b * j) 1 S = 0 :=
      gaussianReal_absolutelyContinuous _ one_ne_zero hNull
    simp only [hAll, lintegral_zero]
  · intro S hS hNull
    let F : ℝ × ℝ → ℝ := fun p => law.encode a + b * p.1 + p.2
    have hF : Measurable F := by fun_prop
    have hMeas : Measurable (fun j => gaussianReal (law.encode a + b * j) 1 S) := by
      have hEq (j : ℝ) : gaussianReal (law.encode a + b * j) 1 S =
          gaussianReal 0 1 (Prod.mk j ⁻¹' (F ⁻¹' S)) := by
        change _ = gaussianReal 0 1 ((fun z => law.encode a + b * j + z) ⁻¹' S)
        rw [← Measure.map_apply (by fun_prop) hS, gaussianReal_map_const_add, zero_add]
      simp_rw [hEq]
      exact measurable_measure_prodMk_left (hF hS)
    rw [law.receiverKernel_apply b a hS, lintegral_eq_zero_iff hMeas] at hNull
    obtain ⟨j, hj⟩ := hNull.exists
    exact gaussianReal_absolutelyContinuous' (law.encode a + b * j) one_ne_zero hj

/-- The memoryless receiver's joint law and the product of its marginals are equivalent.
This supplies the positive likelihood required by the receiver packing decoder. -/
theorem receiverJoint_equivalent_reference (b : ℝ) :
    let ρ := law.observationJoint b 1
    ρ ≪ ρ.fst.prod ρ.snd ∧ ρ.fst.prod ρ.snd ≪ ρ := by
  intro ρ
  let μ := law.aux.prod (volume : Measure ℝ)
  let K := law.observationKernel b 1
  have hρ : ρ = law.aux ⊗ₘ K := rfl
  have hFst : ρ.fst = law.aux := by rw [hρ, Measure.fst_compProd]
  have h1 : ρ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk (fun S hS hNull => ?_)
    rw [hρ, Measure.compProd_apply hS,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)]
    have hν := (Measure.measure_prod_null hS).mp hNull
    exact hν.mono fun a ha => (law.receiverKernel_equivalent_volume b a).1 ha
  have h2 : μ ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk (fun S hS hNull => ?_)
    rw [hρ, Measure.compProd_apply hS,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at hNull
    exact (Measure.measure_prod_null hS).mpr
      (hNull.mono fun a ha => (law.receiverKernel_equivalent_volume b a).2 ha)
  have hSnd : μ.snd = (volume : Measure ℝ) := Measure.snd_prod
  have hSnd1 : ρ.snd ≪ (volume : Measure ℝ) := by
    rw [← hSnd]
    exact h1.map measurable_snd
  have hSnd2 : (volume : Measure ℝ) ≪ ρ.snd := by
    rw [← hSnd]
    exact h2.map measurable_snd
  rw [hFst]
  exact ⟨h1.trans (Measure.AbsolutelyContinuous.rfl.prod hSnd2),
    (Measure.AbsolutelyContinuous.rfl.prod hSnd1).trans h2⟩

/-- Bob's single-letter mutual information is finite under the second-moment budgets. -/
private theorem receiverInformation_ne_top_of_standardBorel [StandardBorelSpace law.Aux] (b : ℝ)
    (hX : Integrable (fun a => law.encode a ^ 2) law.aux)
    (hJ : Integrable (fun j => j ^ 2) law.helper) : law.information b 1 ≠ ⊤ := by
  let μ := law.aux.prod law.helper
  let γ := gaussianReal 0 1
  let f : law.Aux × ℝ → ℝ := fun p => law.encode p.1 + b * p.2
  let K := scalarGaussianKernel f
  let J := μ ⊗ₘ K
  let g : (law.Aux × ℝ) × ℝ → law.Aux × ℝ := Prod.map Prod.fst id
  let ρ := law.observationJoint b 1
  have hf : Measurable f := (law.measurable_encode.comp measurable_fst).add (by fun_prop)
  have hKmeas : Measurable (fun p : (law.Aux × ℝ) × ℝ => f p.1 + p.2) :=
    (hf.comp measurable_fst).add measurable_snd
  haveI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hKmeas
  have hg : Measurable g := measurable_fst.prodMap measurable_id
  have hκ (u : law.Aux × ℝ) : K u = gaussianReal (f u) 1 := by
    unfold K scalarGaussianKernel
    rw [Kernel.map_apply _ hKmeas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hKmeas (by fun_prop)]
    change (gaussianReal 0 1).map (f u + ·) = gaussianReal (f u) 1
    rw [gaussianReal_map_const_add, zero_add]
  have hProjected : J.map g = ρ := by
    ext S hS
    unfold J ρ observationJoint
    rw [Measure.map_apply hg hS, Measure.compProd_apply (hg hS),
      Measure.compProd_apply hS, lintegral_prod _ (Kernel.measurable_kernel_prodMk_left (hg hS)).aemeasurable]
    apply lintegral_congr
    intro a
    rw [law.receiverKernel_apply b a (measurable_prodMk_left hS)]
    apply lintegral_congr
    intro j
    rw [hκ]
    rfl
  have hRefMap : (μ.prod γ).map g = ρ.fst.prod γ := by
    have hfst : ρ.fst = law.aux := Measure.fst_compProd _ _
    change (μ.prod γ).map (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, hfst]
    exact congrArg (fun ξ => ξ.prod γ) (Measure.fst_prod (μ := law.aux) (ν := law.helper))
  have hXm : MemLp law.encode 2 law.aux :=
    (memLp_two_iff_integrable_sq law.measurable_encode.aestronglyMeasurable).mpr hX
  have hJm : MemLp (id : ℝ → ℝ) 2 law.helper :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hJ
  have hfm : MemLp f 2 μ :=
    (hXm.comp_fst law.helper).add ((hJm.const_mul b).comp_snd law.aux)
  have hInt : Integrable (fun p => f p ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hfm
  have hK (u : law.Aux × ℝ) : klDiv (K u) γ = ENNReal.ofReal (f u ^ 2 / 2) := by
    rw [hκ, show γ = gaussianReal 0 1 from rfl,
      cascade_gaussian_scalar_kl _ _ (by norm_num) (by norm_num)]
    congr 1
    norm_num <;> ring
  have hJfin : klDiv J (μ.prod γ) ≠ ⊤ := by
    unfold J
    rw [← Measure.compProd_const, klDiv_common_marginal_eq_lintegral]
    simp_rw [Kernel.const_apply, hK]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const 2)
      (Eventually.of_forall fun p => div_nonneg (sq_nonneg (f p)) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hDPI := klDiv_map_le J (μ.prod γ) hg
  rw [hProjected, hRefMap] at hDPI
  exact ne_top_of_le_ne_top hJfin ((jointMutualInformation_le_klDiv_prod ρ γ).trans hDPI)

/-- The noisy observation depends on the auxiliary only through its real transmit symbol. -/
def signalLaw : MemorylessLaw where
  Aux := ℝ
  aux := law.aux.map law.encode
  auxProbability :=
    (Measure.isProbabilityMeasure_map_iff law.measurable_encode.aemeasurable).mpr inferInstance
  helper := law.helper
  encode := id
  measurable_encode := measurable_id

private theorem signalKernel_apply (b τ : ℝ) (a : law.Aux) :
    law.signalLaw.observationKernel b τ (law.encode a) = law.observationKernel b τ a := by
  let F : law.Aux × (ℝ × ℝ) → ℝ := fun p => law.encode p.1 + b * p.2.1 + τ * p.2.2
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p => p.1 + b * p.2.1 + τ * p.2.2
  have hF : Measurable F :=
    ((law.measurable_encode.comp measurable_fst).add (by fun_prop)).add (by fun_prop)
  have hG : Measurable G := by fun_prop
  let ν := law.helper.prod (gaussianReal 0 1)
  change ((Kernel.id ×ₖ Kernel.const ℝ ν).map G) (law.encode a) =
    ((Kernel.id ×ₖ Kernel.const law.Aux ν).map F) a
  rw [Kernel.map_apply _ hG, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.id_apply, Kernel.const_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_map hG (by fun_prop), Measure.map_map hF (by fun_prop)]
  rfl

/-- Replacing the auxiliary by its transmitted symbol preserves one-letter mutual
information, even when the original auxiliary lacks a standard Borel structure. -/
theorem signalInformation_eq (b τ : ℝ) :
    law.signalLaw.information b τ = law.information b τ := by
  let D := (law.observationJoint b τ).snd
  let K := law.observationKernel b τ
  let K' : Kernel ℝ ℝ := law.signalLaw.observationKernel b τ
  letI : IsMarkovKernel K' :=
    inferInstanceAs (IsMarkovKernel (law.signalLaw.observationKernel b τ))
  letI : IsProbabilityMeasure D :=
    inferInstanceAs (IsProbabilityMeasure (law.observationJoint b τ).snd)
  have hOutput : (law.signalLaw.observationJoint b τ).snd = D := by
    unfold D observationJoint
    rw [Measure.snd_compProd, Measure.snd_compProd]
    ext S hS
    change (K' ∘ₘ law.aux.map law.encode) S = (K ∘ₘ law.aux) S
    rw [Measure.bind_apply hS K'.aemeasurable, Measure.bind_apply hS K.aemeasurable]
    change (∫⁻ x, K' x S ∂law.aux.map law.encode) = ∫⁻ a, K a S ∂law.aux
    rw [lintegral_map (K'.measurable_coe hS) law.measurable_encode]
    exact lintegral_congr fun a => congrArg (fun μ : Measure ℝ => μ S)
      (law.signalKernel_apply b τ a)
  have hK' : Measurable (fun x => klDiv (K' x) D) := by
    simpa only [Kernel.const_apply] using
      GaussianDhtAffineBridge.measurable_conditional_kl K' (Kernel.const ℝ D)
  change klDiv (law.signalLaw.observationJoint b τ)
    ((law.signalLaw.observationJoint b τ).fst.prod (law.signalLaw.observationJoint b τ).snd) =
    klDiv (law.observationJoint b τ) ((law.observationJoint b τ).fst.prod D)
  rw [hOutput]
  change klDiv (law.signalLaw.aux ⊗ₘ K') ((law.signalLaw.aux ⊗ₘ K').fst.prod D) =
    klDiv (law.aux ⊗ₘ K) ((law.aux ⊗ₘ K).fst.prod D)
  rw [Measure.fst_compProd, Measure.fst_compProd, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_common_marginal_eq_lintegral, klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.const_apply]
  change (∫⁻ x, klDiv (K' x) D ∂law.aux.map law.encode) = ∫⁻ a, klDiv (K a) D ∂law.aux
  rw [lintegral_map hK' law.measurable_encode]
  exact lintegral_congr fun a => congrArg (fun μ => klDiv μ D) (law.signalKernel_apply b τ a)

/-- Bob's single-letter mutual information is finite under the second-moment budgets. -/
theorem receiverInformation_ne_top (b : ℝ)
    (hX : Integrable (fun a => law.encode a ^ 2) law.aux)
    (hJ : Integrable (fun j => j ^ 2) law.helper) : law.information b 1 ≠ ⊤ := by
  rw [← law.signalInformation_eq b 1]
  have hX' : Integrable (fun a => law.signalLaw.encode a ^ 2) law.signalLaw.aux := by
    change Integrable (fun x : ℝ => x ^ 2) (law.aux.map law.encode)
    exact (integrable_map_measure (by fun_prop) law.measurable_encode.aemeasurable).mpr hX
  letI : StandardBorelSpace law.signalLaw.Aux := inferInstanceAs (StandardBorelSpace ℝ)
  exact law.signalLaw.receiverInformation_ne_top_of_standardBorel b hX' hJ

open Lean in
run_cmd do
  for decl in [``receiverKernel_equivalent_volume, ``receiverJoint_equivalent_reference,
      ``receiverInformation_ne_top, ``signalInformation_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational.MemorylessLaw
