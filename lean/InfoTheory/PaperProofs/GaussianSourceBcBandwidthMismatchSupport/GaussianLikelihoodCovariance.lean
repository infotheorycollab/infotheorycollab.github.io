import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers

/-! Gaussian posterior covariances computed by likelihood moments. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

/-- The likelihood experiment retains the input marginal. -/
theorem gaussianObservationJoint_fst_preserving {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (N : ℝ) :
    MeasurePreserving Prod.fst (gaussianObservationJoint μ drift N) μ := by
  have hShift : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  refine ⟨measurable_fst, ?_⟩
  rw [gaussianObservationJoint, Measure.map_map measurable_fst hShift]
  exact (measurePreserving_fst (μ := μ) (ν := awgnNoise n N)).map_eq

/-- Covariance computed by integrating the first and second moments against
the normalized Gaussian likelihood at a fixed observation. -/
def gaussianLikelihoodCrossCovariance {A ι κ : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) (drift : A → Fin n → ℝ) (N : ℝ)
    (U : A → ι → ℝ) (V : A → κ → ℝ) (y : Fin n → ℝ) : Matrix ι κ ℝ :=
  let q := gaussianObservationPosterior μ drift N y
  fun i j => (∫ x, U x i * V x j ∂q) - (∫ x, U x i ∂q) * (∫ x, V x j ∂q)

/-- Entrywise conditional covariance for the actual Gaussian experiment
equals the normalized likelihood covariance almost surely. -/
theorem gaussianObservation_condCov_eq_likelihood {A ι κ : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] [Fintype ι] [Fintype κ] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) {U : A → ι → ℝ} {V : A → κ → ℝ}
    (hUmeas : ∀ i, Measurable (fun x => U x i)) (hVmeas : ∀ j, Measurable (fun x => V x j))
    (hU : ∀ i, MemLp (fun x => U x i) 2 μ) (hV : ∀ j, MemLp (fun x => V x j) 2 μ) :
    let J := gaussianObservationJoint μ drift N
    let H := MeasurableSpace.comap (Prod.snd : A × (Fin n → ℝ) → _) inferInstance
    letI : MeasurableSpace (A × (Fin n → ℝ)) := Prod.instMeasurableSpace
    conditionalCrossCovariance J H (U ∘ Prod.fst) (V ∘ Prod.fst) =ᵐ[J]
      gaussianLikelihoodCrossCovariance μ drift N U V ∘ Prod.snd := by
  intro J H
  letI : MeasurableSpace (A × (Fin n → ℝ)) := Prod.instMeasurableSpace
  have hF : MeasurePreserving Prod.fst J μ := gaussianObservationJoint_fst_preserving μ hDrift N
  have hEntry (i : ι) (j : κ) : ∀ᵐ p ∂J,
      conditionalCrossCovariance J H (U ∘ Prod.fst) (V ∘ Prod.fst) p i j =
        gaussianLikelihoodCrossCovariance μ drift N U V p.2 i j := by
    have hu := gaussianObservation_condExp_eq_posterior μ hDrift hMoment hN (hUmeas i)
      (hF.integrable_comp_of_integrable ((hU i).integrable (by norm_num)))
    have hv := gaussianObservation_condExp_eq_posterior μ hDrift hMoment hN (hVmeas j)
      (hF.integrable_comp_of_integrable ((hV j).integrable (by norm_num)))
    have huv := gaussianObservation_condExp_eq_posterior μ hDrift hMoment hN ((hUmeas i).mul (hVmeas j))
      (hF.integrable_comp_of_integrable ((hU i).integrable_mul (hV j)))
    filter_upwards [hu, hv, huv] with p h₁ h₂ h₃
    exact congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) h₁ h₂)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with p hp
  exact Matrix.ext hp

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
