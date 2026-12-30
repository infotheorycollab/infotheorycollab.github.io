import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalEnergy
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Applying a two-observation maximal-correlation bound to a conditional mean. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

section
variable {Ω A W : Type*} [MeasurableSpace Ω] [mA : MeasurableSpace A] [mW : MeasurableSpace W]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If observing both variables adds no information about a mean beyond the
first variable, projection onto the second variable factors through the first. -/
theorem condExp_factor_through {a : Ω → A} {w : Ω → W} {X : Ω → ℝ}
    (ha : Measurable a) (hw : Measurable w)
    (hRemove : μ[X | (mA.prod mW).comap (fun z => (a z, w z))] =ᵐ[μ] μ[X | mA.comap a]) :
    μ[X | mW.comap w] =ᵐ[μ] μ[μ[X | mA.comap a] | mW.comap w] := by
  let joint := (mA.prod mW).comap (fun z => (a z, w z))
  have hSecond : mW.comap w ≤ joint := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨Prod.snd ⁻¹' t, measurable_snd ht, rfl⟩
  exact (condExp_condExp_of_le hSecond (ha.prodMk hw).comap_le).symm.trans
    (condExp_congr_ae hRemove)

/-- Transfer a contraction for measurable centered functions of the first
observation to the prediction of an arbitrary centered square-integrable variable. -/
theorem prediction_contraction_of_factors {a : Ω → A} {w : Ω → W} {X : Ω → ℝ} {c : ℝ}
    (ha : Measurable a) (hX : MemLp X 2 μ) (hCentered : ∫ z, X z ∂μ = 0)
    (hTower : μ[X | mW.comap w] =ᵐ[μ] μ[μ[X | mA.comap a] | mW.comap w])
    (hContract : ∀ g : A → ℝ, Measurable g → MemLp (g ∘ a) 2 μ →
      (∫ z, (g ∘ a) z ∂μ) = 0 →
      (∫ z, μ[g ∘ a | mW.comap w] z ^ 2 ∂μ) ≤ c * ∫ z, (g ∘ a) z ^ 2 ∂μ) :
    (∫ z, μ[X | mW.comap w] z ^ 2 ∂μ) ≤
      c * ∫ z, μ[X | mA.comap a] z ^ 2 ∂μ := by
  obtain ⟨g, hMeas, hg⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (m := mA.comap a) (f := X)).exists_eq_measurable_comp
  have hG : MemLp (g ∘ a) 2 μ := hg ▸ hX.condExp one_le_two
  have hGZero : (∫ z, (g ∘ a) z ∂μ) = 0 := by
    rw [← hg, integral_condExp ha.comap_le, hCentered]
  have hSquare : (fun z => μ[X | mW.comap w] z ^ 2) =ᵐ[μ]
      fun z => μ[μ[X | mA.comap a] | mW.comap w] z ^ 2 := by
    filter_upwards [hTower] with z hz
    rw [hz]
  rw [integral_congr_ae hSquare, hg]
  exact hContract g hMeas.measurable hG hGZero

end
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
