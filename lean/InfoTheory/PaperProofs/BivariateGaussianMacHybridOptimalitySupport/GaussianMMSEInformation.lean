import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianDistortionInformation
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The Gaussian information lower bound at the actual conditional-mean distortion. -/

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CascadeRateDistortion (gaussianBlock)
open GaussianRelayFinitePowerCapacity (mutualInformation)

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem gaussian_information_ge_mmse {n : ℕ} (hn : 0 < n) {Ω Y : Type*}
    [m₀ : MeasurableSpace Ω] [mY : MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Block n} {Z : Ω → Y} {v : ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hLp : MemLp S 2 μ)
    (hv : 0 < v) (hSource : μ.map S = gaussianBlock n v)
    (hFinite : mutualInformation μ Z S ≠ ⊤) :
    let d := (∫ z, ‖S z - μ[S | mY.comap Z] z‖ ^ 2 ∂μ) / (n : ℝ)
    0 < d ∧ (n : ℝ) / 2 * Real.log (v / d) ≤ (mutualInformation μ Z S).toReal := by
  dsimp only
  let P := μ.map (fun z => (Z z, S z))
  have hPair := hZ.prodMk hS
  letI : IsProbabilityMeasure P := inferInstance
  have hMarg : P.snd = gaussianBlock n v := by
    unfold P
    rw [Measure.snd_map_prodMk₀ hZ.aemeasurable hS.aemeasurable, hSource]
  have hPF : P.fst = μ.map Z := Measure.fst_map_prodMk₀ hZ.aemeasurable hS.aemeasurable
  have hPS : P.snd = μ.map S := Measure.snd_map_prodMk₀ hZ.aemeasurable hS.aemeasurable
  have hKL : klDiv P (P.fst.prod P.snd) = mutualInformation μ Z S := by
    rw [hPF, hPS]
    rfl
  have hCond : StronglyMeasurable[mY.comap Z] (μ[S | mY.comap Z]) := stronglyMeasurable_condExp
  obtain ⟨f, hf, hF⟩ := hCond.exists_eq_measurable_comp
  let E : Y × Block n → ℝ := fun z => ‖z.2 - f z.1‖ ^ 2
  have hE : Measurable E :=
    (measurable_snd.sub (hf.measurable.comp measurable_fst)).norm.pow_const 2
  have hResidual : Integrable (fun z => ‖S z - μ[S | mY.comap Z] z‖ ^ 2) μ :=
    (hLp.sub (hLp.condExp one_le_two)).norm.integrable_sq
  have hErrFn : (fun z => E (Z z, S z)) = fun z => ‖S z - μ[S | mY.comap Z] z‖ ^ 2 := by
    rw [hF]
    rfl
  have hError : Integrable E P := by
    apply (integrable_map_measure hE.aestronglyMeasurable hPair.aemeasurable).mpr
    change Integrable (fun z => E (Z z, S z)) μ
    rwa [hErrFn]
  have hD : (∫ z, ‖S z - μ[S | mY.comap Z] z‖ ^ 2 ∂μ) = ∫ p, E p ∂P := by
    rw [← hErrFn]
    exact (integral_map hPair.aemeasurable hE.aestronglyMeasurable).symm
  have h := gaussian_information_ge_distortion hn P hv hMarg f hf.measurable hError
    (hKL.symm ▸ hFinite)
  change 0 < (∫ p, E p ∂P) / (n : ℝ) ∧
    (n : ℝ) / 2 * Real.log (v / ((∫ p, E p ∂P) / (n : ℝ))) ≤
      (klDiv P (P.fst.prod P.snd)).toReal at h
  simpa only [← hD, hKL] using h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
