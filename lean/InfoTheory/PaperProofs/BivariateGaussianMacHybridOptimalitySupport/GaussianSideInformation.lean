import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockGaussianInformation

/-! Information about one mode in the presence of independent side information. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open MimoIcConstantDof (jointMutualInformation_le_klDiv_prod vectorGaussian)
open GaussianRelayFinitePowerCapacity (mutualInformation)

/-- Measurable processing of the two observations can only decrease their
mutual information. -/
theorem mutualInformation_comp_le {Ω X Y A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω → X} {y : Ω → Y} (hx : Measurable x) (hy : Measurable y)
    {f : X → A} {g : Y → B} (hf : Measurable f) (hg : Measurable g) :
    mutualInformation μ (f ∘ x) (g ∘ y) ≤ mutualInformation μ x y := by
  have h := klDiv_map_le (μ.map (fun z => (x z, y z))) ((μ.map x).prod (μ.map y))
    (hf.prodMap hg)
  rw [Measure.map_map (hf.prodMap hg) (hx.prodMk hy),
    ← Measure.map_prod_map _ _ hf hg, Measure.map_map hf hx, Measure.map_map hg hy] at h
  exact h

/-- Symmetry of mutual information under exchange of the observed variables. -/
theorem mutualInformation_comm {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {x : Ω → X} {y : Ω → Y}
    (hx : Measurable x) (hy : Measurable y) :
    mutualInformation μ y x = mutualInformation μ x y := by
  let J := μ.map (fun z => (x z, y z))
  haveI : IsProbabilityMeasure J := inferInstance
  have h := BrascampLiebStabilityExponents.klDiv_map_equiv J
    ((μ.map x).prod (μ.map y)) (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)
  change klDiv (J.map Prod.swap) (((μ.map x).prod (μ.map y)).map Prod.swap) =
    klDiv J ((μ.map x).prod (μ.map y)) at h
  rw [Measure.prod_swap, show J = μ.map (fun z => (x z, y z)) from rfl,
    Measure.map_map measurable_swap (hx.prodMk hy)] at h
  exact h

/-- An additive Gaussian block limits the information about an input component
even when the observation includes another, marginally independent component. -/
theorem block_information_with_side_le {n : ℕ} (hn : 0 < n)
    {Ω U A B : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → U} {Z : Ω → Fin n → ℝ}
    {a : U → A} {b : U → B} {f : U → Fin n → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable f) (hIndep : IndepFun X Z μ) (hNoise : μ.map Z = vectorGaussian 0 1)
    (hSide : IndepFun (b ∘ X) (a ∘ X) μ)
    (hMoment : Integrable (fun z => ∑ i, f (X z) i ^ 2) μ) :
    mutualInformation μ (b ∘ X) (fun z => (a (X z), f (X z) + Z z)) ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log ((1 : ℝ) +
        (∫ z, ∑ i, f (X z) i ^ 2 ∂μ) / (n : ℝ))) := by
  let ν := μ.map X
  let Y := fun z => f (X z) + Z z
  let J := μ.map (fun z => (X z, Y z))
  let P := μ.map (fun z => (b (X z), (a (X z), Y z)))
  let M := ∫ u, ∑ i, f u i ^ 2 ∂ν
  let v := 1 + M / (n : ℝ)
  let Q : Measure (Fin n → ℝ) := vectorGaussian 0 v.toNNReal
  let T : U × (Fin n → ℝ) → B × (A × (Fin n → ℝ)) :=
    fun z => (b z.1, (a z.1, z.2))
  have hMeasY : Measurable Y := (hf.comp hX).add hZ
  have hMeasSide : Measurable (fun z => (a (X z), Y z)) := (ha.comp hX).prodMk hMeasY
  have hMeasT : Measurable T :=
    (hb.comp measurable_fst).prodMk ((ha.comp measurable_fst).prodMk measurable_snd)
  haveI : IsProbabilityMeasure ν := inferInstance
  haveI : IsProbabilityMeasure P := inferInstance
  have hJM : Measurable (fun z => (X z, Y z)) := hX.prodMk hMeasY
  have hActual : J.map T = P := by
    unfold J
    rw [Measure.map_map hMeasT hJM]
    rfl
  have hJoint : J = (ν.prod (vectorGaussian 0 1)).map (fun p => (p.1, f p.1 + p.2)) := by
    have h := hIndep.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
    rw [hNoise] at h
    have hMap : Measurable (fun p : U × (Fin n → ℝ) => (p.1, f p.1 + p.2)) :=
      measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
    rw [← h, Measure.map_map hMap (hX.prodMk hZ)]
    rfl
  have hRef : (ν.prod Q).map T = (μ.map (b ∘ X)).prod ((μ.map (a ∘ X)).prod Q) := by
    let assoc : (B × A) × (Fin n → ℝ) ≃ᵐ B × (A × (Fin n → ℝ)) := MeasurableEquiv.prodAssoc
    let ba : U → B × A := fun u => (b u, a u)
    have hba := hb.prodMk ha
    have hPrep : (ν.prod Q).map (Prod.map ba id) = (ν.map ba).prod Q := by
      rw [← Measure.map_prod_map ν Q hba measurable_id, Measure.map_id]
    have hbaLaw : ν.map ba = (μ.map (b ∘ X)).prod (μ.map (a ∘ X)) := by
      unfold ν
      rw [Measure.map_map hba hX]
      exact hSide.map_prod_eq_prod_map_map (hb.comp hX).aemeasurable (ha.comp hX).aemeasurable
    change (ν.prod Q).map (assoc ∘ Prod.map ba id) = _
    rw [← Measure.map_map assoc.measurable (hba.prodMap measurable_id), hPrep, hbaLaw]
    exact (measurePreserving_prodAssoc (μ.map (b ∘ X)) (μ.map (a ∘ X)) Q).map_eq
  have hDP := klDiv_map_le J (ν.prod Q) hMeasT
  rw [hActual, hRef] at hDP
  have hMut : mutualInformation μ (b ∘ X) (fun z => (a (X z), Y z)) ≤
      klDiv P ((μ.map (b ∘ X)).prod ((μ.map (a ∘ X)).prod Q)) := by
    have h := jointMutualInformation_le_klDiv_prod P ((μ.map (a ∘ X)).prod Q)
    change klDiv P (P.fst.prod P.snd) ≤ klDiv P (P.fst.prod ((μ.map (a ∘ X)).prod Q)) at h
    have hFirst : P.fst = μ.map (b ∘ X) :=
      Measure.fst_map_prodMk₀ (hb.comp hX).aemeasurable hMeasSide.aemeasurable
    have hSecond : P.snd = μ.map (fun z => (a (X z), Y z)) :=
      Measure.snd_map_prodMk₀ (hb.comp hX).aemeasurable hMeasSide.aemeasurable
    rw [hFirst, hSecond] at h
    exact h
  have hMeasMoment : Measurable (fun u => ∑ i, f u i ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).pow_const 2
  have hνMoment : Integrable (fun u => ∑ i, f u i ^ 2) ν :=
    (integrable_map_measure hMeasMoment.aestronglyMeasurable hX.aemeasurable).mpr hMoment
  rw [show (∫ z, ∑ i, f (X z) i ^ 2 ∂μ) = M from
    (integral_map hX.aemeasurable hMeasMoment.aestronglyMeasurable).symm]
  refine (hMut.trans hDP).trans_eq ?_
  rw [hJoint]
  exact block_gaussian_reference_divergence hn ν f hf hνMoment

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
