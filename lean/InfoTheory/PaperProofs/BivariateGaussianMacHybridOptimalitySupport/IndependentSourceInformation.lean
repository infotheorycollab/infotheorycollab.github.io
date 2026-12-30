import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockGaussianInformation

/-! Information about two independent source modes. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CarbonCopyingDirtyPaper (klDiv_cond_superadd)
open GaussianRelayFinitePowerCapacity (mutualInformation)

/-- Information about an independent pair dominates the sum of the separate
information terms. The observation is placed first in both joint laws. -/
theorem independent_source_information_add_le {Ω E Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Fin 2 → Ω → E) (Z : Ω → Y)
    (hS : ∀ i, Measurable (S i)) (hZ : Measurable Z) (hIndep : IndepFun (S 0) (S 1) μ) :
    mutualInformation μ Z (S 0) + mutualInformation μ Z (S 1) ≤
      mutualInformation μ Z (fun z i => S i z) := by
  let Source := fun z i => S i z
  let P := μ.map (fun z => (Z z, Source z))
  let Q := fun i => μ.map (S i)
  have hSrc : Measurable Source := Measurable.of_eval hS
  have hPair := hZ.prodMk hSrc
  haveI : IsProbabilityMeasure P := inferInstance
  haveI : ∀ i, IsProbabilityMeasure (Q i) := fun _ => inferInstance
  have hMarg : μ.map Source = Measure.pi Q := by
    let e := MeasurableEquiv.piFinTwo (fun _ => E)
    have hLaw := hIndep.map_prod_eq_prod_map_map (hS 0).aemeasurable (hS 1).aemeasurable
    have hPreserving := (measurePreserving_piFinTwo Q).symm e
    rw [← hPreserving.map_eq, ← hLaw, Measure.map_map e.symm.measurable ((hS 0).prodMk (hS 1))]
    congr 1
    funext z i
    fin_cases i <;> rfl
  have hFst : P.fst = μ.map Z :=
    Measure.fst_map_prodMk₀ hZ.aemeasurable hSrc.aemeasurable
  have hEval (i : Fin 2) :
      klDiv (P.map (fun p => (p.1, p.2 i))) (P.fst.prod (Q i)) =
        mutualInformation μ Z (S i) := by
    have hMeas : Measurable (fun p : Y × (Fin 2 → E) => (p.1, p.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    rw [hFst]
    change klDiv ((μ.map (fun z => (Z z, Source z))).map (fun p => (p.1, p.2 i)))
      ((μ.map Z).prod (Q i)) = _
    rw [Measure.map_map hMeas hPair]
    rfl
  have h := klDiv_cond_superadd P Q
  rw [Fin.sum_univ_two, hEval 0, hEval 1, hFst, ← hMarg] at h
  exact h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
