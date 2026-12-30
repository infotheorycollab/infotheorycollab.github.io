import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalProduct
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDegradation

/-! Removing the independent private observation from a conditional mean. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
  (condExp_comp_of_measurePreserving)

/-- Integrate the auxiliary against its marginal when it is independent of the
conditioning observation. -/
theorem condExp_of_independent_auxiliary {Ω A V : Type*} [MeasurableSpace Ω]
    [mA : MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Aof : Ω → A} {Vof : Ω → V} (hA : Measurable Aof) (hV : Measurable Vof)
    (hIndep : IndepFun Aof Vof μ) {F : A × V → ℝ} (hMeas : Measurable F)
    (hInt : Integrable (fun z => F (Aof z, Vof z)) μ) :
    μ[fun z => F (Aof z, Vof z) | mA.comap Aof] =ᵐ[μ]
      fun z => ∫ v, F (Aof z, v) ∂(μ.map Vof) := by
  let pair : Ω → A × V := fun z => (Aof z, Vof z)
  let ν := (μ.map Aof).prod (μ.map Vof)
  have hPair : MeasurePreserving pair μ ν :=
    ⟨hA.prodMk hV, hIndep.map_prod_eq_prod_map_map hA.aemeasurable hV.aemeasurable⟩
  have hMap : Integrable F ν := by
    rw [← hPair.map_eq]
    exact (integrable_map_measure hMeas.aestronglyMeasurable hPair.aemeasurable).mpr hInt
  have hFirst := condExp_comp_of_measurePreserving hPair measurable_fst.comap_le hMap
  have hSecond := condExp_private_integral (μ := μ.map Aof) (ν := μ.map Vof) hMeas hMap
  have hPullback := hPair.quasiMeasurePreserving.ae_eq_comp hSecond
  simpa only [pair, ν, MeasurableSpace.comap_comp, Function.comp_def] using hFirst.trans hPullback

/-- If the auxiliary is independent of the pair of observations, the second
observation adds no conditional information about a function of the first and the auxiliary. -/
theorem condExp_remove_independent_auxiliary {Ω A W V : Type*} [MeasurableSpace Ω]
    [mA : MeasurableSpace A] [mW : MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Aof : Ω → A} {Wof : Ω → W} {Vof : Ω → V}
    (hA : Measurable Aof) (hW : Measurable Wof) (hV : Measurable Vof)
    (hIndep : IndepFun (fun z => (Aof z, Wof z)) Vof μ) {F : A × V → ℝ}
    (hMeas : Measurable F) (hInt : Integrable (fun z => F (Aof z, Vof z)) μ) :
    μ[fun z => F (Aof z, Vof z) | (mA.prod mW).comap (fun z => (Aof z, Wof z))] =ᵐ[μ]
      μ[fun z => F (Aof z, Vof z) | mA.comap Aof] := by
  let G : (A × W) × V → ℝ := fun x => F (x.1.1, x.2)
  have hG : Measurable G :=
    hMeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hPair := condExp_of_independent_auxiliary (hA.prodMk hW) hV hIndep hG hInt
  have hMarginal : IndepFun Aof Vof μ := hIndep.comp measurable_fst measurable_id
  have hAOnly := condExp_of_independent_auxiliary hA hV hMarginal hMeas hInt
  exact hPair.trans hAOnly.symm

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
