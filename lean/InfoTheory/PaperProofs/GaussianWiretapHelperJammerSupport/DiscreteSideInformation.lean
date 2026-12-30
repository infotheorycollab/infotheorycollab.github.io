import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.DiscreteCrossEntropyExact
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.CondDistrib
import Lean.Util.CollectAxioms

/-! Information gained from revealing a countable variable after an arbitrary observation. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open GaussianDhtAffineBridge (klDiv_common_marginal_eq_lintegral)

variable {M E U : Type*} [MeasurableSpace M] [MeasurableSpace E] [MeasurableSpace U]

/-- Information in a joint law, in nats. -/
def jointInformation (P : Measure (M × E)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

/-- Data processing for a deterministic transform of the observation. -/
theorem jointInformation_map_snd_le {M U V : Type*}
    [MeasurableSpace M] [MeasurableSpace U] [MeasurableSpace V]
    (ρ : Measure (M × U)) [IsProbabilityMeasure ρ] {f : U → V} (hf : Measurable f) :
    jointInformation (ρ.map (Prod.map id f)) ≤ jointInformation ρ := by
  have hmap : (ρ.map (Prod.map id f)).fst.prod (ρ.map (Prod.map id f)).snd =
      (ρ.fst.prod ρ.snd).map (Prod.map id f) := by
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
    congr 1
    · change (ρ.map (Prod.map id f)).map Prod.fst = ρ.map Prod.fst
      rw [Measure.map_map measurable_fst (measurable_id.prodMap hf)] <;> rfl
    · change (ρ.map (Prod.map id f)).map Prod.snd = (ρ.map Prod.snd).map f
      rw [Measure.map_map measurable_snd (measurable_id.prodMap hf), Measure.map_map hf measurable_snd]
      rfl
  unfold jointInformation
  rw [hmap]
  exact klDiv_map_le _ _ (measurable_id.prodMap hf)

private theorem measurable_atomProbability [MeasurableEq U] (κ : Kernel E U)
    [IsSFiniteKernel κ] :
    Measurable (fun p : E × U => κ p.1 {p.2}) := by
  let η : Kernel (E × U) U := κ.comap Prod.fst measurable_fst
  let D : Set ((E × U) × U) := {p | p.1.2 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun (by fun_prop) measurable_snd
  have h (p : E × U) : (Prod.mk p) ⁻¹' D = {p.2} := by
    ext u
    change p.2 = u ↔ u = p.2
    exact eq_comm
  simpa only [h, η, Kernel.comap_apply] using
    (Kernel.measurable_kernel_prodMk_left (κ := η) hD)

/-- Conditional entropy in nats of a countable variable given a possibly continuous observation. -/
def discreteConditionalEntropy [StandardBorelSpace U] [Nonempty U]
    (P : Measure (E × U)) [IsFiniteMeasure P] : ℝ≥0∞ :=
  let κ := condDistrib Prod.snd Prod.fst P
  ∫⁻ p, atomSurprisal (κ p.1 {p.2}) ∂P

private theorem reference_assoc (π : Measure M) [IsProbabilityMeasure π]
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    (η : Kernel E U) [IsMarkovKernel η] :
    (π.prod ξ ⊗ₘ η.comap Prod.snd measurable_snd).map MeasurableEquiv.prodAssoc =
      π.prod (ξ ⊗ₘ η) := by
  let κ := Kernel.const M ξ
  let ζ : Kernel (M × E) U := η.comap Prod.snd measurable_snd
  have hκζ : κ ⊗ₖ ζ = Kernel.const M (ξ ⊗ₘ η) := by
    ext m s hs
    rw [Kernel.compProd_apply hs]
    simp [κ, ζ, Measure.compProd_apply hs]
  change (π.prod ξ ⊗ₘ ζ).map MeasurableEquiv.prodAssoc = π.prod (ξ ⊗ₘ η)
  rw [← Measure.compProd_const, Measure.compProd_assoc', hκζ, Measure.compProd_const]

/-- Revealing a countable variable in addition to the observation increases information
by at most the conditional entropy of the revealed variable. -/
theorem discrete_joint_information_le_information_add_entropy [Countable U] [StandardBorelSpace U]
    [Nonempty U] (P : Measure ((M × E) × U)) [IsProbabilityMeasure P] :
    jointInformation (P.map MeasurableEquiv.prodAssoc) ≤ jointInformation P.fst +
      discreteConditionalEntropy (P.map (fun p => (p.1.2, p.2))) := by
  let ψ : (M × E) × U → E × U := fun p => (p.1.2, p.2)
  let a : ((M × E) × U) ≃ᵐ M × (E × U) := MeasurableEquiv.prodAssoc
  have hψ : Measurable ψ := by fun_prop
  letI : IsProbabilityMeasure (P.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  let κ := condDistrib Prod.snd Prod.fst P
  let η := condDistrib Prod.snd Prod.fst (P.map ψ)
  let ζ : Kernel (M × E) U := η.comap Prod.snd measurable_snd
  let ξ := P.fst.fst.prod P.fst.snd
  have hκ : P.fst ⊗ₘ κ = P := by
    simpa [κ, Measure.fst] using
      (compProd_map_condDistrib (μ := P) measurable_fst.aemeasurable measurable_snd.aemeasurable)
  have hψfst : (P.map ψ).fst = P.fst.snd := by
    change (P.map ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hψ]
    change P.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst]
    rfl
  have hη : P.fst.snd ⊗ₘ η = P.map ψ := by
    rw [← hψfst]
    simpa [η, Measure.fst] using (compProd_map_condDistrib (μ := P.map ψ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable)
  have hFirst : (P.map a).fst = P.fst.fst := by
    change (P.map a).map Prod.fst = _
    rw [Measure.map_map measurable_fst a.measurable]
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    rfl
  have hSecond : (P.map a).snd = P.map ψ := by
    change (P.map a).map Prod.snd = P.map ψ
    rw [Measure.map_map measurable_snd a.measurable] <;> rfl
  have hν : (ξ ⊗ₘ ζ).map a = (P.map a).fst.prod (P.map a).snd := by
    rw [show (ξ ⊗ₘ ζ).map a = P.fst.fst.prod (P.fst.snd ⊗ₘ η) from
      reference_assoc P.fst.fst P.fst.snd η, hη, hFirst, hSecond]
  have hchain : klDiv P (ξ ⊗ₘ ζ) = jointInformation P.fst +
      (∫⁻ x, klDiv (κ x) (ζ x) ∂P.fst) := by
    calc
      _ = klDiv (P.fst ⊗ₘ κ) (ξ ⊗ₘ ζ) := congrArg (fun μ => klDiv μ (ξ ⊗ₘ ζ)) hκ.symm
      _ = _ := by
        rw [klDiv_compProd_eq_add, klDiv_common_marginal_eq_lintegral]
        rfl
  have hDPI := klDiv_map_le P (ξ ⊗ₘ ζ) a.measurable
  rw [hν, hchain] at hDPI
  let cost : E × U → ℝ≥0∞ := fun p => atomSurprisal (η p.1 {p.2})
  have hcost : Measurable cost := measurable_atomSurprisal.comp (measurable_atomProbability η)
  have hpost : (∫⁻ x, klDiv (κ x) (ζ x) ∂P.fst) ≤ ∫⁻ p, cost p ∂P.map ψ := by
    calc
      _ ≤ ∫⁻ x, ∫⁻ u, cost (x.2, u) ∂κ x ∂P.fst :=
        lintegral_mono fun x => klDiv_le_discrete_crossEntropy (κ x) (ζ x)
      _ = ∫⁻ z, (cost ∘ ψ) z ∂(P.fst ⊗ₘ κ) :=
        (Measure.lintegral_compProd (μ := P.fst) (κ := κ) (hcost.comp hψ)).symm
      _ = _ := by rw [hκ, lintegral_map hcost hψ] <;> rfl
  exact hDPI.trans (add_le_add le_rfl hpost)

/-- Discarding the original observation after revealing a countable variable preserves
the same bound on the available information. -/
theorem discrete_information_le_information_add_entropy [Countable U] [StandardBorelSpace U]
    [Nonempty U] (P : Measure ((M × E) × U)) [IsProbabilityMeasure P] :
    jointInformation (P.map (fun p => (p.1.1, p.2))) ≤ jointInformation P.fst +
      discreteConditionalEntropy (P.map (fun p => (p.1.2, p.2))) := by
  let a : ((M × E) × U) ≃ᵐ M × (E × U) := MeasurableEquiv.prodAssoc
  letI : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff a.measurable.aemeasurable).mpr inferInstance
  have h := jointInformation_map_snd_le (P.map a) (f := Prod.snd) measurable_snd
  rw [Measure.map_map (measurable_id.prodMap measurable_snd) a.measurable] at h
  exact h.trans (discrete_joint_information_le_information_add_entropy P)

open Lean in
run_cmd do
  for decl in [``discrete_information_le_information_add_entropy,
      ``discrete_joint_information_le_information_add_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
