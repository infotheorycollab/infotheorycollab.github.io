import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.EntropyCalculus

/-! Entropy and energy for the Gaussian channel deficit. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (out out_dens out_sqn dens_nice gd gd_eq gd_nice noise_dens sqn pk H h0 noise_scale noise_conv
    kl_dens klDiv_prod_same)

/-- The smoothed output's relative entropy from the standard Gaussian,
with its energy deficit, equals its differential entropy deficit. -/
theorem gaussianSmoothed_kl_energy_identity {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hμ : Integrable sqn μ) {N : ℝ} (hN : 0 < N) :
    klDiv (out μ N) (awgnNoise n 1) ≠ ∞ ∧
      2 * (klDiv (out μ N) (awgnNoise n 1)).toReal +
          ((n : ℝ) - ∫ y, sqn y ∂out μ N) =
        2 * (h0 n 1 - H μ N) := by
  have hMoment := out_sqn hμ N
  have hD := kl_dens (out_dens hN hμ) (noise_dens (n := n) zero_lt_one)
    ((dens_nice hN hμ).integrable hMoment) ((gd_nice zero_lt_one).integrable hMoment)
  have hGaussian : (∫ y, log (gd 1 y) ∂out μ N) =
      pk n 1 - (∫ y, sqn y ∂out μ N) / 2 := by
    simp_rw [gd_eq zero_lt_one, log_exp, mul_one]
    rw [integral_sub (integrable_const _) (hMoment.div_const _), integral_div]
    simp
  refine ⟨hD.1, ?_⟩
  rw [hD.2, hGaussian, H, h0, pk]
  ring

/-- A channel that takes `a G + b W` with fresh standard Gaussian `W`
preserves standard Gaussian law whenever `a²+b²=1`. -/
theorem gaussianMehler_map_std {n : ℕ} (a b : ℝ) (hNorm : a ^ 2 + b ^ 2 = 1) :
    ((awgnNoise n 1).prod (awgnNoise n 1)).map
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => a • p.1 + b • p.2) = awgnNoise n 1 := by
  have hA : MeasurePreserving (fun x : Fin n → ℝ => a • x) (awgnNoise n 1)
      (awgnNoise n (a ^ 2)) := ⟨by fun_prop, by rw [noise_scale _ zero_le_one, mul_one]⟩
  have hB : MeasurePreserving (fun x : Fin n → ℝ => b • x) (awgnNoise n 1)
      (awgnNoise n (b ^ 2)) := ⟨by fun_prop, by rw [noise_scale _ zero_le_one, mul_one]⟩
  have hProd := hA.prod hB
  calc
    _ = (awgnNoise n (a ^ 2)).conv (awgnNoise n (b ^ 2)) := by
      unfold Measure.conv
      rw [← hProd.map_eq, Measure.map_map (by fun_prop) hProd.measurable]
      rfl
    _ = _ := by rw [noise_conv (sq_nonneg a) (sq_nonneg b), hNorm]

/-- Ornstein–Uhlenbeck data processing for the Gaussian entropy deficit. -/
theorem gaussianMehler_kl_le {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (a b : ℝ) (hNorm : a ^ 2 + b ^ 2 = 1) :
    klDiv ((μ.prod (awgnNoise n 1)).map
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => a • p.1 + b • p.2)) (awgnNoise n 1) ≤
      klDiv μ (awgnNoise n 1) := by
  let ν := awgnNoise n 1
  let f (p : (Fin n → ℝ) × (Fin n → ℝ)) := a • p.1 + b • p.2
  have hf : Measurable f := by unfold f; fun_prop
  have hProd : klDiv (μ.prod ν) (ν.prod ν) = klDiv μ ν := klDiv_prod_same _ _ _
  change klDiv (Measure.map f (μ.prod ν)) ν ≤ klDiv μ ν
  have hLaw : Measure.map f (ν.prod ν) = ν := gaussianMehler_map_std a b hNorm
  calc
    _ = klDiv (Measure.map f (μ.prod ν)) (Measure.map f (ν.prod ν)) := by rw [hLaw]
    _ ≤ klDiv (μ.prod ν) (ν.prod ν) := klDiv_map_le _ _ hf
    _ = _ := hProd

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
