import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SourceCommonMode
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.RandomizedCode

/-! The difference mode and both seeds are jointly independent of the sum and common modes. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- An independent extra coordinate can be adjoined to one side of an
independent pair. -/
theorem indepFun_pair_with_product_coordinate {Ω U V S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → U} {Y : Ω → V} (hX : Measurable X) (hY : Measurable Y)
    (hIndep : IndepFun X Y μ) :
    IndepFun (fun z : Ω × S => X z.1) (fun z => (Y z.1, z.2)) (μ.prod ν) := by
  let F := fun z : Ω × S => X z.1
  let G := fun z : Ω × S => (Y z.1, z.2)
  have hF : Measurable F := hX.comp measurable_fst
  have hG : Measurable G := (hY.comp measurable_fst).prodMk measurable_snd
  have hFm : (μ.prod ν).map F = μ.map X := by
    change (μ.prod ν).map (X ∘ Prod.fst) = _
    rw [← Measure.map_map hX measurable_fst, measurePreserving_fst.map_eq]
  have hGm : (μ.prod ν).map G = (μ.map Y).prod ν := by
    change (μ.prod ν).map (Prod.map Y id) = _
    rw [← Measure.map_prod_map μ ν hY measurable_id, Measure.map_id]
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mpr
  rw [hFm, hGm]
  let assoc : ((U × V) × S) ≃ᵐ (U × V × S) := MeasurableEquiv.prodAssoc
  have hAssoc := (measurePreserving_prodAssoc (μ.map X) (μ.map Y) ν).map_eq
  have hJoint := hIndep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hProd : (μ.map (fun z => (X z, Y z))).prod ν =
      (μ.prod ν).map (Prod.map (fun z => (X z, Y z)) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν (hX.prodMk hY) measurable_id
  rw [← hAssoc, ← hJoint, hProd,
    Measure.map_map assoc.measurable ((hX.prodMk hY).prodMap measurable_id)] <;> rfl

theorem macSumMode_measurable {n : ℕ} (ρ : ℝ) : Measurable (macSumMode (n := n) ρ) := by
  change Measurable (((Real.sqrt (2 : ℝ))⁻¹) •
    (macSource (n := n) ρ 0 + macSource ρ 1))
  exact ((macSource_measurable (n := n) ρ 0).add (macSource_measurable ρ 1)).const_smul
    ((Real.sqrt (2 : ℝ))⁻¹)

theorem macDifferenceMode_measurable {n : ℕ} (ρ : ℝ) :
    Measurable (macDifferenceMode (n := n) ρ) := by
  change Measurable (((Real.sqrt (2 : ℝ))⁻¹) •
    (macSource (n := n) ρ 0 - macSource ρ 1))
  exact ((macSource_measurable (n := n) ρ 0).sub (macSource_measurable ρ 1)).const_smul
    ((Real.sqrt (2 : ℝ))⁻¹)

theorem macRandomized_difference_seeds_independent {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (ρ : ℝ) :
    IndepFun (fun z : MacLatents n × MacSeeds R => (macSumMode ρ z.1, z.1 0))
      (fun z => (macDifferenceMode ρ z.1, z.2)) (macRandomizedLaw n seedLaw) := by
  exact indepFun_pair_with_product_coordinate
    ((macSumMode_measurable ρ).prodMk (measurable_pi_apply 0)) (macDifferenceMode_measurable ρ)
    (macDifferenceMode_independent_sum_common (n := n) ρ).symm

def macLatentRest {n : ℕ} (i : Fin 4) (z : MacLatents n) : Fin 3 → MacBlock n :=
  fun j => z (i.succAbove j)

theorem macLatentRest_measurable {n : ℕ} (i : Fin 4) :
    Measurable (macLatentRest (n := n) i) :=
  Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)

/-- Each Gaussian latent block is independent of the tuple of the other three. -/
theorem macLatent_independent_rest (n : ℕ) (i : Fin 4) :
    IndepFun (fun z : MacLatents n => z i) (macLatentRest i) (macLatentLaw n) := by
  let Q := Measure.pi fun _ : Fin 3 => stdGaussian (MacBlock n)
  have hCoord := macLatentCoordinate_preserving n i
  have hRest := macLatentRest_measurable (n := n) i
  have hPair : (macLatentLaw n).map (fun z => (z i, macLatentRest i z)) =
      (stdGaussian (MacBlock n)).prod Q :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => stdGaussian (MacBlock n)) i).map_eq
  have hMarg : (macLatentLaw n).map (macLatentRest i) = Q := by
    rw [← Measure.snd_map_prodMk₀ hCoord.aemeasurable hRest.aemeasurable, hPair,
      Measure.snd_prod]
  exact (indepFun_iff_map_prod_eq_prod_map_map hCoord.aemeasurable hRest.aemeasurable).mpr
    (by rw [hCoord.map_eq, hMarg, hPair])

/-- A latent Gaussian block remains independent of the other latent blocks
together with all private seeds. -/
theorem macRandomized_coordinate_independent_rest {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (i : Fin 4) :
    IndepFun (fun z : MacLatents n × MacSeeds R => z.1 i)
      (fun z => (macLatentRest i z.1, z.2)) (macRandomizedLaw n seedLaw) :=
  indepFun_pair_with_product_coordinate (measurable_pi_apply i) (macLatentRest_measurable i)
    (macLatent_independent_rest n i)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
