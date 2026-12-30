import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import Lean.Util.CollectAxioms

/-! A Gaussian regression divergence bound with a projected conditioning variable. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open BrascampLiebStabilityExponents (klDiv_prod_chain_fst)
open CarbonCopyingDirtyPaper (klDiv_gaussian_regression)
open CascadeRateDistortion (cascade_gaussian_scalar_kl)
open DirtyPaperWiretapCapacity (blockMutualInformation)
open GaussianDhtAffineBridge (klDiv_common_marginal_eq_lintegral)
open MimoIcConstantDof (vectorGaussian jointMutualInformation
  jointMutualInformation_add_klDiv_output jointMutualInformation_le_klDiv_prod)

/-- Projecting the latent variable of an additive Gaussian regression leaves a divergence
cost for the projected first marginal plus at most the regression cost. -/
theorem klDiv_projectedGaussian_regression {U B : Type*} [MeasurableSpace U]
    [MeasurableSpace B] {n : ℕ} (μ : Measure U) [IsProbabilityMeasure μ]
    (a : U → Fin n → ℝ) (b : U → B) (ha : Measurable a) (hb : Measurable b)
    (ν : Measure B) [IsProbabilityMeasure ν] {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (henergy : Integrable (fun u => ∑ i, a u i ^ 2) μ) :
    klDiv ((μ.prod (vectorGaussian 0 s.toNNReal)).map (fun p => (b p.1, a p.1 + p.2)))
        (ν.prod (vectorGaussian 0 v.toNNReal)) ≤
      klDiv (μ.map b) ν + ENNReal.ofReal ((n : ℝ) / 2 * (Real.log (v / s) + s / v - 1) +
        (∫ u, ∑ i, a u i ^ 2 ∂μ) / (2 * v)) := by
  let σ := vectorGaussian (0 : Fin n → ℝ) s.toNNReal
  let γ := vectorGaussian (0 : Fin n → ℝ) v.toNNReal
  let J := (μ.prod σ).map (fun p => (p.1, a p.1 + p.2))
  let P := (μ.prod σ).map (fun p => (b p.1, a p.1 + p.2))
  have hmeasJ : Measurable (fun p : U × (Fin n → ℝ) => (p.1, a p.1 + p.2)) := by fun_prop
  have hmeasP : Measurable (fun p : U × (Fin n → ℝ) => (b p.1, a p.1 + p.2)) := by
    fun_prop
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hmeasP.aemeasurable).mpr inferInstance
  have hfst : P.fst = μ.map b := by
    have hmap : (μ.prod σ).map Prod.fst = μ := Measure.fst_prod
    change P.map Prod.fst = μ.map b
    unfold P
    rw [Measure.map_map measurable_fst hmeasP]
    change (μ.prod σ).map (b ∘ Prod.fst) = μ.map b
    rw [← Measure.map_map hb measurable_fst, hmap]
  have hP : J.map (Prod.map b id) = P := by
    unfold J P
    rw [Measure.map_map (hb.prodMap measurable_id) hmeasJ]
    rfl
  have hReference : (μ.prod γ).map (Prod.map b id) = P.fst.prod γ := by
    rw [← Measure.map_prod_map _ _ hb measurable_id, Measure.map_id, hfst]
  have hDPI : klDiv P (P.fst.prod γ) ≤ klDiv J (μ.prod γ) := by
    have h := klDiv_map_le J (μ.prod γ) (hb.prodMap measurable_id)
    simpa only [hP, hReference] using h
  have hexact := klDiv_gaussian_regression μ a ha hs hv henergy
  change klDiv P (ν.prod γ) ≤ _
  rw [klDiv_prod_chain_fst P ν γ, hfst]
  gcongr
  calc
    klDiv P ((μ.map b).prod γ) ≤ klDiv J (μ.prod γ) := hfst ▸ hDPI
    _ = _ := by
      rw [hexact]
      congr 1
      ring

/-- A receiver observation reconstructed from two coordinates has at most the relative
entropy to a reference under which the message is independent of both coordinates. -/
theorem blockInformation_le_product_reference {M B : Type*} [MeasurableSpace M]
    [StandardBorelSpace M] [MeasurableSpace B] {n : ℕ}
    (μ : Measure ((M × B) × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (ν : Measure M) [IsProbabilityMeasure ν] (η : Measure B) [IsProbabilityMeasure η]
    (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ]
    (hmsg : μ.fst.fst = ν) (decodeInput : B × (Fin n → ℝ) → Fin n → ℝ)
    (hdecode : Measurable decodeInput) :
    blockMutualInformation (μ.map (fun p => (p.1.1, decodeInput (p.1.2, p.2)))) ≤
      klDiv μ ((ν.prod η).prod γ) := by
  let F : (M × B) × (Fin n → ℝ) → M × (Fin n → ℝ) :=
    fun p => (p.1.1, decodeInput (p.1.2, p.2))
  let ρ := (η.prod γ).map decodeInput
  have hF : Measurable F := by fun_prop
  haveI : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hdecode.aemeasurable).mpr inferInstance
  have hFst : (μ.map F).fst = ν := by
    unfold F
    rw [Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
    change μ.map (Prod.fst ∘ Prod.fst) = ν
    rw [← Measure.map_map measurable_fst measurable_fst]
    exact hmsg
  have hRef : ((ν.prod η).prod γ).map F = ν.prod ρ := by
    change ((ν.prod η).prod γ).map (Prod.map id decodeInput ∘ MeasurableEquiv.prodAssoc) = _
    rw [← Measure.map_map (measurable_id.prodMap hdecode) MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hdecode, Measure.map_id]
  have hAux := jointMutualInformation_le_klDiv_prod (μ.map F) ρ
  change blockMutualInformation (μ.map F) ≤ klDiv (μ.map F) ((μ.map F).fst.prod ρ) at hAux
  rw [hFst, ← hRef] at hAux
  exact hAux.trans (klDiv_map_le _ _ hF)

/-- An additive scalar channel with independent standard Gaussian noise. -/
def scalarGaussianKernel {U : Type*} [MeasurableSpace U] (a : U → ℝ) : Kernel U ℝ :=
  (Kernel.id ×ₖ Kernel.const U (gaussianReal 0 1)).map (fun p => a p.1 + p.2)

/-- Gaussian relative-entropy identity for a scalar additive-noise output. Taking the shift
`a` to be a centered lattice coordinate times `t` gives the identity in Step C. -/
theorem scalarGaussian_information_eq_power_sub_divergence {U : Type*} [MeasurableSpace U]
    [StandardBorelSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (a : U → ℝ) (ha : Measurable a) (henergy : Integrable (fun u => a u ^ 2) μ) :
    let J := μ ⊗ₘ scalarGaussianKernel a
    (jointMutualInformation J).toReal = (∫ u, a u ^ 2 ∂μ) / 2 -
      (klDiv J.snd (gaussianReal 0 1)).toReal := by
  intro J
  let γ := gaussianReal 0 1
  have hmap : Measurable (fun p : U × ℝ => a p.1 + p.2) :=
    (ha.comp measurable_fst).add measurable_snd
  haveI : IsMarkovKernel (scalarGaussianKernel a) := Kernel.IsMarkovKernel.map _ hmap
  haveI : IsProbabilityMeasure J := inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ scalarGaussianKernel a))
  have hκ (u : U) : scalarGaussianKernel a u = gaussianReal (a u) 1 := by
    unfold scalarGaussianKernel
    rw [Kernel.map_apply _ hmap, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hmap (by fun_prop)]
    change (gaussianReal 0 1).map (a u + ·) = gaussianReal (a u) 1
    rw [gaussianReal_map_const_add, zero_add]
  have hK (u : U) : klDiv (gaussianReal (a u) 1) γ = ENNReal.ofReal (a u ^ 2 / 2) := by
    unfold γ
    rw [cascade_gaussian_scalar_kl _ _ (by norm_num) (by norm_num)]
    congr 1
    norm_num <;> ring
  have hRef : klDiv J (μ.prod γ) = ENNReal.ofReal ((∫ u, a u ^ 2 ∂μ) / 2) := by
    rw [show J = μ ⊗ₘ scalarGaussianKernel a from rfl, ← Measure.compProd_const,
      klDiv_common_marginal_eq_lintegral]
    simp_rw [hκ, Kernel.const_apply, hK]
    rw [← ofReal_integral_eq_lintegral_ofReal (henergy.div_const 2)
      (Filter.Eventually.of_forall fun u => div_nonneg (sq_nonneg (a u)) (by norm_num)),
      integral_div]
  have hchain := jointMutualInformation_add_klDiv_output J γ
  change jointMutualInformation J + klDiv J.snd γ = klDiv J (J.fst.prod γ) at hchain
  rw [show J.fst = μ from Measure.fst_compProd _ _, hRef] at hchain
  have htop : jointMutualInformation J + klDiv J.snd γ ≠ ∞ := by
    rw [hchain]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hI, hD⟩ := ENNReal.add_ne_top.mp htop
  have hlog : 0 ≤ (∫ u, a u ^ 2 ∂μ) / 2 :=
    div_nonneg (integral_nonneg fun u => sq_nonneg (a u)) (by norm_num)
  have htoReal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hI hD, ENNReal.toReal_ofReal hlog] at htoReal
  linarith only [htoReal]

open Lean in
run_cmd do
  for decl in [``klDiv_projectedGaussian_regression, ``blockInformation_le_product_reference,
      ``scalarGaussian_information_eq_power_sub_divergence] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
