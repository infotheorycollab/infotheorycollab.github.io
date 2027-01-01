import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.MemorylessLaw
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Lean.Util.CollectAxioms

/-! Swapping the channel input and output preserves the exact information moments. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- Swapping the two variables preserves the KL definition of mutual information. -/
theorem information_swap {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (ρ : Measure (U × V)) [IsProbabilityMeasure ρ] :
    klDiv (ρ.map Prod.swap) ((ρ.map Prod.swap).fst.prod (ρ.map Prod.swap).snd) =
      klDiv ρ (ρ.fst.prod ρ.snd) := by
  rw [Measure.fst_map_swap, Measure.snd_map_swap]
  apply le_antisymm
  · simpa only [Measure.prod_swap] using
      klDiv_map_le ρ (ρ.fst.prod ρ.snd) measurable_swap
  · have h := klDiv_map_le (ρ.map Prod.swap) (ρ.snd.prod ρ.fst) measurable_swap
    rwa [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap,
      show Prod.swap ∘ Prod.swap = (id : U × V → U × V) from rfl, Measure.map_id] at h

namespace MemorylessLaw

variable (law : MemorylessLaw)

/-- The printed eavesdropper information moment supplies the same strict information
threshold after putting the output first, as required by the resolvability proof. -/
theorem wardenExponentialMoment_swap (τ : ℝ) (h : law.ExponentialMomentOK τ) :
    let J := (law.observationJoint 1 τ).map Prod.swap
    let Q := J.fst.prod J.snd
    klDiv J Q ≠ ∞ ∧ (klDiv J Q).toReal = (law.information 1 τ).toReal ∧
      (∃ s > 0, Integrable (fun p => Real.exp (s * llr J Q p)) J) ∧
      HasDerivWithinAt (fun s => Real.log (∫ p, Real.exp (s * llr J Q p) ∂J))
        (klDiv J Q).toReal (Set.Ici 0) 0 := by
  intro J Q
  let ρ := law.observationJoint 1 τ
  let ν := ρ.fst.prod ρ.snd
  let e : law.Aux × ℝ ≃ᵐ ℝ × law.Aux := MeasurableEquiv.prodComm
  obtain ⟨⟨s, hs, hInt⟩, hFin, hDerivative⟩ := h
  have hKL : klDiv J Q = law.information 1 τ := information_swap ρ
  have hRef : ν.map e = Q := by
    change (ρ.fst.prod ρ.snd).map Prod.swap = _
    rw [Measure.prod_swap]
    unfold Q J
    rw [Measure.fst_map_swap, Measure.snd_map_swap]
  have hAC : ρ ≪ ν := (klDiv_ne_top_iff.mp hFin).1
  have hEq : (fun p => llr J Q (e p)) =ᵐ[ρ] llr ρ ν := by
    change (fun p => llr (ρ.map e) Q (e p)) =ᵐ[ρ] llr ρ ν
    rw [← hRef]
    filter_upwards [hAC (e.measurableEmbedding.rnDeriv_map ρ ν)] with p hp
    simp only [llr, hp]
  refine ⟨by simpa only [hKL] using hFin, congrArg ENNReal.toReal hKL, ⟨s, hs, ?_⟩, ?_⟩
  · apply e.measurableEmbedding.integrable_map_iff.mpr
    refine hInt.congr ?_
    filter_upwards [hEq] with p hp
    exact congrArg (fun x => Real.exp (s * x)) hp.symm
  · have hMomentEq : (fun t => Real.log (∫ p, Real.exp (t * llr J Q p) ∂J)) = law.logMoment τ := by
      funext t
      unfold logMoment eavesdropperInformationDensity
      congr 1
      change (∫ p, Real.exp (t * llr J Q p) ∂ρ.map e) = ∫ p, Real.exp (t * llr ρ ν p) ∂ρ
      rw [e.measurableEmbedding.integral_map]
      exact integral_congr_ae (hEq.mono fun _ hp => congrArg (fun x => Real.exp (t * x)) hp)
    rw [hMomentEq, hKL]
    exact hDerivative

end MemorylessLaw

open Lean in
run_cmd do
  for decl in [``information_swap, ``MemorylessLaw.wardenExponentialMoment_swap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
