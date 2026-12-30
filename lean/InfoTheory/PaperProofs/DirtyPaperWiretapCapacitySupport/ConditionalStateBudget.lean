import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieConditionalInformation

/-! The posterior state-risk budget with the actual conditional information
of the signal and receiver observation given the message. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [StandardBorelSpace M] [Fintype M] [MeasurableSingletonClass M] {n : ℕ}

theorem state_posterior_conditional_budget
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Fin n → ℝ) (hT : Measurable T) (t : ℝ)
    (G : Ω → Fin n → ℝ) (m : Ω → M) (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) :
    let J := stateGainLaw μ T hT t G m
    let ν := μ.map (fun x => (m x, T x))
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
    let F := messageGainRate ν t
    let e := (∫ z, blockPower (z.2 - statePosterior (J.map Prod.swap) z) ∂J.map Prod.swap) / n
    let C := (gainInputConditionalInformation ν t).toReal / n
    1 / (1+t*v) ≤ e ∧ 0 < e ∧
      -Real.log e / 2 ≤ (jointInformation J).toReal / n ∧
      (jointInformation J).toReal / n ≤ C ∧ C ≤ Real.log (1+t*v)/2 - F := by
  intro J ν F e C
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  have hs : ν.snd = μ.map T := Measure.snd_map_prodMk hm hT
  have hp' : Integrable blockPower ν.snd := hs.symm ▸ hp
  have he := (gainInputConditionalInformation_eq ν hp' t).1
  have hC : C = (jointInformation (blockGainJoint (μ.map T) t)).toReal / n - F := by
    unfold C F
    rw [he, hs, sub_div] <;> rfl
  rw [hC]
  exact state_posterior_budget hn μ T hT t G m hG hm hind hstd v hv ht hp hpow

open Lean in
run_cmd do
  let result := ``state_posterior_conditional_budget
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
