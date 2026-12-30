import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalProduct
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SeededModes

/-! Group each encoder's private source and randomization on the same factor. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- Regroup four independent factors into two pairs without changing the
product law. -/
theorem measurePreserving_privateGroup {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  let first : (A × B) × (C × D) ≃ᵐ A × (B × (C × D)) := MeasurableEquiv.prodAssoc
  let tail : (B × C) × D ≃ᵐ B × (C × D) := MeasurableEquiv.prodAssoc
  let last : (A × C) × (B × D) ≃ᵐ A × (C × (B × D)) := MeasurableEquiv.prodAssoc
  have hFirst : MeasurePreserving first ((μA.prod μB).prod (μC.prod μD))
      (μA.prod (μB.prod (μC.prod μD))) := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have hTail := (measurePreserving_prodAssoc μB μC μD).symm tail
  have hSwap : MeasurePreserving (Prod.swap : B × C → C × B) (μB.prod μC) (μC.prod μB) :=
    Measure.measurePreserving_swap
  have hTail' := measurePreserving_prodAssoc μC μB μD
  have hLast := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm last
  have hGrouped := hTail'.comp ((hSwap.prod (MeasurePreserving.id μD)).comp hTail)
  have hFull := hLast.comp (((MeasurePreserving.id μA).prod hGrouped).comp hFirst)
  exact hFull

abbrev MacPrivateSample (n : ℕ) (R : Fin 2 → Type*) :=
  MacBlock n × ((MacBlock n × R 0) × (MacBlock n × R 1))

def macPrivateGrouping {n : ℕ} {R : Fin 2 → Type*} (z : MacLatents n × MacSeeds R) :
    MacPrivateSample n R :=
  (z.1 0, ((z.1 1, z.2 0), (z.1 2, z.2 1)))

theorem macPrivateGrouping_preserving {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] :
    MeasurePreserving (macPrivateGrouping (n := n) (R := R)) (macRandomizedLaw n seedLaw)
      ((stdGaussian (MacBlock n)).prod (((stdGaussian (MacBlock n)).prod (seedLaw 0)).prod
        ((stdGaussian (MacBlock n)).prod (seedLaw 1)))) := by
  let G := stdGaussian (MacBlock n)
  have hNoiseSplit := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => G) 3
  have hRemoveNoise := measurePreserving_snd.comp hNoiseSplit
  have hCommonSplit := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => G) 0
  have hSeparatePrivate := (MeasurePreserving.id G).prod (measurePreserving_piFinTwo (fun _ => G))
  have hLatents := hSeparatePrivate.comp (hCommonSplit.comp hRemoveNoise)
  have hSeeds := measurePreserving_piFinTwo seedLaw
  have hAssoc := measurePreserving_prodAssoc G (G.prod G) ((seedLaw 0).prod (seedLaw 1))
  have hGroup := (MeasurePreserving.id G).prod
    (measurePreserving_privateGroup G G (seedLaw 0) (seedLaw 1))
  exact hGroup.comp (hAssoc.comp (hLatents.prod hSeeds))

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
