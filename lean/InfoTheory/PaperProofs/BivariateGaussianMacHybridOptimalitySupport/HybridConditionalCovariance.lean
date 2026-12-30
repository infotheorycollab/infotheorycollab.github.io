import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CitedHybridCoding
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarObservationPosterior

/-! The actual auxiliary covariance conditional on the real channel output. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters

def conditionalAuxCovariance (s : GaussianHybridParameters) (ρ : ℝ) :
    HybridSample → Matrix (Fin 2) (Fin 2) ℝ :=
  let μ := stdGaussian HybridSample
  let m := MeasurableSpace.comap (s.output ρ) inferInstance
  let residual (i : Fin 2) := s.aux ρ i - μ[s.aux ρ i | m]
  fun z i j => μ[residual i * residual j | m] z

theorem conditionalAuxCovariance_eq_schur (s : GaussianHybridParameters) (ρ : ℝ)
    (hVar :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      (O * Oᵀ) 2 2 ≠ 0) :
    let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    s.conditionalAuxCovariance ρ =ᵐ[stdGaussian HybridSample]
      fun _ => scalarObservationSchur (O * Oᵀ) := by
  intro O
  let μ := stdGaussian HybridSample
  let Y := gaussianReadouts (fun (_ : Fin 1) k => O 2 k)
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hY : e ∘ Y = s.output ρ := rfl
  have hSigma : MeasurableSpace.comap (s.output ρ) inferInstance =
      MeasurableSpace.comap Y inferInstance := by
    rw [← hY, ← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  have hEntry (i j : Fin 2) :
      (fun z => s.conditionalAuxCovariance ρ z i j) =ᵐ[μ]
          fun _ => scalarObservationSchur (O * Oᵀ) i j := by
    unfold conditionalAuxCovariance
    dsimp only
    rw [hSigma]
    exact gaussian_scalar_observation_covariance O hVar i j
  have hAll : ∀ᵐ z ∂μ, ∀ i j, s.conditionalAuxCovariance ρ z i j =
      scalarObservationSchur (O * Oᵀ) i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hEntry i j
  filter_upwards [hAll] with z hz
  ext i j
  exact hz i j

theorem conditionalAuxCovariance_det (s : GaussianHybridParameters) (ρ : ℝ)
    (hVar :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      (O * Oᵀ) 2 2 ≠ 0) :
    let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
    let G := O * Oᵀ
    (fun z => (s.conditionalAuxCovariance ρ z).det) =ᵐ[stdGaussian HybridSample]
      fun _ => G.det / G 2 2 := by
  intro O G
  have h := s.conditionalAuxCovariance_eq_schur ρ hVar
  filter_upwards [h] with z hz
  rw [hz]
  exact (eq_div_iff hVar).mpr ((mul_comm _ _).trans (scalarObservationSchur_det G hVar))

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters
