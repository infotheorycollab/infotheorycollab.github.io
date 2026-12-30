import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.KLTools

/-! The mutual information chain rule for a pair of observations. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open GaussianRelayFinitePowerCapacity
  (mutualInformation conditionalMutualInformation conditionalMutualInformation_add_referenceKL)
open MimoIcConstantDof (conditionalReferenceKL jointMutualInformation
  jointMutualInformation_add_klDiv_output conditionalReferenceKL_coarsen)

private theorem referenceKL_prod_split {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] (P : Measure (U × V)) [IsProbabilityMeasure P]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure V) [IsProbabilityMeasure Q] :
    klDiv P (ν.prod Q) = klDiv P.fst ν + conditionalReferenceKL P Q := by
  have h := klDiv_compProd_eq_add P.fst ν P.condKernel (Kernel.const U Q)
  simpa only [Measure.disintegrate P P.condKernel, Measure.compProd_const,
    conditionalReferenceKL] using h

private theorem pair_referenceKL {Ω X U V : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Xof : Ω → X} {Uof : Ω → U} {Vof : Ω → V}
    (hX : Measurable Xof) (hU : Measurable Uof) (hV : Measurable Vof)
    (Q : Measure U) [IsProbabilityMeasure Q] (R : Measure V) [IsProbabilityMeasure R] :
    conditionalReferenceKL (μ.map (fun z => (Xof z, Uof z, Vof z))) (Q.prod R) =
      conditionalReferenceKL (μ.map (fun z => (Xof z, Uof z))) Q +
        conditionalReferenceKL (μ.map (fun z => ((Xof z, Uof z), Vof z))) R := by
  let P := μ.map (fun z => (Xof z, Uof z, Vof z))
  let T := μ.map (fun z => ((Xof z, Uof z), Vof z))
  let e : X × (U × V) ≃ᵐ (X × U) × V := MeasurableEquiv.prodAssoc.symm
  have hP : P.fst = μ.map Xof := Measure.fst_map_prodMk₀ hX.aemeasurable (hU.prodMk hV).aemeasurable
  have hT : T.fst = μ.map (fun z => (Xof z, Uof z)) :=
    Measure.fst_map_prodMk₀ (hX.prodMk hU).aemeasurable hV.aemeasurable
  have hE : P.map e = T := by
    unfold P
    rw [Measure.map_map e.measurable (hX.prodMk (hU.prodMk hV))]
    rfl
  have hQ : ((μ.map Xof).prod (Q.prod R)).map e = ((μ.map Xof).prod Q).prod R :=
    ((measurePreserving_prodAssoc (μ.map Xof) Q R).symm MeasurableEquiv.prodAssoc).map_eq
  have hInv := BrascampLiebStabilityExponents.klDiv_map_equiv P ((μ.map Xof).prod (Q.prod R)) e
  rw [hE, hQ] at hInv
  change klDiv P (P.fst.prod (Q.prod R)) =
    conditionalReferenceKL (μ.map (fun z => (Xof z, Uof z))) Q + conditionalReferenceKL T R
  rw [hP, ← hInv, referenceKL_prod_split T ((μ.map Xof).prod Q) R, hT]
  have hFirst : (μ.map (fun z => (Xof z, Uof z))).fst = μ.map Xof :=
    Measure.fst_map_prodMk₀ hX.aemeasurable hU.aemeasurable
  have hRef : conditionalReferenceKL (μ.map (fun z => (Xof z, Uof z))) Q =
      klDiv (μ.map (fun z => (Xof z, Uof z))) ((μ.map Xof).prod Q) := by
    unfold conditionalReferenceKL
    rw [hFirst]
  rw [hRef]

private theorem pair_marginalKL {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Uof : Ω → U} {Vof : Ω → V}
    (hU : Measurable Uof) (hV : Measurable Vof)
    (Q : Measure U) [IsProbabilityMeasure Q] (R : Measure V) [IsProbabilityMeasure R] :
    klDiv (μ.map (fun z => (Uof z, Vof z))) (Q.prod R) =
      klDiv (μ.map Uof) Q + conditionalReferenceKL (μ.map (fun z => (Uof z, Vof z))) R := by
  rw [referenceKL_prod_split,
    Measure.fst_map_prodMk₀ hU.aemeasurable hV.aemeasurable]

/-- Split the information about a pair into successive information terms.
Only the two single-output reference costs need to be supplied as finite. -/
theorem mutualInformation_pair_chain {Ω X U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Xof : Ω → X} {Uof : Ω → U} {Vof : Ω → V}
    (hX : Measurable Xof) (hU : Measurable Uof) (hV : Measurable Vof)
    (Q : Measure U) [IsProbabilityMeasure Q] (R : Measure V) [IsProbabilityMeasure R]
    (hFinU : conditionalReferenceKL (μ.map (fun z => (Xof z, Uof z))) Q ≠ ⊤)
    (hFinV : conditionalReferenceKL (μ.map (fun z => ((Uof z, Xof z), Vof z))) R ≠ ⊤) :
    mutualInformation μ Xof (fun z => (Uof z, Vof z)) =
      mutualInformation μ Xof Uof + conditionalMutualInformation μ Xof Vof Uof := by
  let P := μ.map (fun z => (Xof z, Uof z, Vof z))
  let PU := μ.map (fun z => (Xof z, Uof z))
  let T := μ.map (fun z => ((Xof z, Uof z), Vof z))
  let T' := μ.map (fun z => ((Uof z, Xof z), Vof z))
  let B := μ.map (fun z => (Uof z, Vof z))
  have hB : P.snd = B := Measure.snd_map_prodMk₀ hX.aemeasurable (hU.prodMk hV).aemeasurable
  have hUP : PU.snd = μ.map Uof := Measure.snd_map_prodMk₀ hX.aemeasurable hU.aemeasurable
  have hRefSwap : conditionalReferenceKL T R = conditionalReferenceKL T' R := by
    have hSwap : T.map (Prod.map Prod.swap id) = T' := by
      unfold T
      rw [Measure.map_map (measurable_swap.prodMap measurable_id) ((hX.prodMk hU).prodMk hV)]
      rfl
    have hSwap' : T'.map (Prod.map Prod.swap id) = T := by
      unfold T'
      rw [Measure.map_map (measurable_swap.prodMap measurable_id) ((hU.prodMk hX).prodMk hV)]
      rfl
    have h₁ := conditionalReferenceKL_coarsen T R Prod.swap measurable_swap
    have h₂ := conditionalReferenceKL_coarsen T' R Prod.swap measurable_swap
    rw [hSwap] at h₁
    rw [hSwap'] at h₂
    exact le_antisymm h₂ h₁
  have hSplit := pair_referenceKL μ hX hU hV Q R
  rw [show conditionalReferenceKL (μ.map (fun z => ((Xof z, Uof z), Vof z))) R =
    conditionalReferenceKL T' R from hRefSwap] at hSplit
  have hJ := jointMutualInformation_add_klDiv_output P (Q.prod R)
  change jointMutualInformation P + klDiv P.snd (Q.prod R) = conditionalReferenceKL P (Q.prod R) at hJ
  rw [hB, pair_marginalKL μ hU hV Q R, hSplit] at hJ
  have hJ₁ := jointMutualInformation_add_klDiv_output PU Q
  change jointMutualInformation PU + klDiv PU.snd Q = conditionalReferenceKL PU Q at hJ₁
  rw [hUP] at hJ₁
  have hJ₂ := conditionalMutualInformation_add_referenceKL μ Xof Vof Uof hX hV hU R
  change conditionalMutualInformation μ Xof Vof Uof + conditionalReferenceKL B R =
    conditionalReferenceKL T' R at hJ₂
  rw [← hJ₁, ← hJ₂, add_add_add_comm] at hJ
  have hFiniteQ := (ENNReal.add_ne_top.mp (hJ₁.symm ▸ hFinU)).2
  have hFiniteR := (ENNReal.add_ne_top.mp (hJ₂.symm ▸ hFinV)).2
  have hCancel := (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨hFiniteQ, hFiniteR⟩)).mp hJ
  have hFirst : jointMutualInformation PU = mutualInformation μ Xof Uof := by
    have hFst : PU.fst = μ.map Xof := Measure.fst_map_prodMk₀ hX.aemeasurable hU.aemeasurable
    change klDiv PU (PU.fst.prod PU.snd) = _
    rw [hFst, hUP]
    rfl
  have hFull : jointMutualInformation P = mutualInformation μ Xof (fun z => (Uof z, Vof z)) := by
    have hFst : P.fst = μ.map Xof :=
      Measure.fst_map_prodMk₀ hX.aemeasurable (hU.prodMk hV).aemeasurable
    change klDiv P (P.fst.prod P.snd) = _
    rw [hFst, hB]
    rfl
  rw [hFirst, hFull] at hCancel
  exact hCancel

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
