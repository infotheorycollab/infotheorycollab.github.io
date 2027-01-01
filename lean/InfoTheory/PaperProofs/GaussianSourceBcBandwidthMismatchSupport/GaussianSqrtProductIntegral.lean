import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Cauchy--Schwarz estimate used by the closed-form Gaussian bound. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Two nonnegative integrable functions have an integrable geometric
mean. Its integral is bounded by the geometric mean of their integrals. -/
theorem integral_sqrt_product_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) :
    Integrable (fun ω => Real.sqrt (f ω * g ω)) μ ∧
      (∫ ω, Real.sqrt (f ω * g ω) ∂μ) ≤
        Real.sqrt ((∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)) := by
  have hSqrt {h : Ω → ℝ} (hInt : Integrable h μ) (h₀ : 0 ≤ᵐ[μ] h) :
      MemLp (fun ω => Real.sqrt (h ω)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hInt.aestronglyMeasurable)).mpr ?_
    refine hInt.congr ?_
    filter_upwards [h₀] with ω hω
    exact (Real.sq_sqrt hω).symm
  have hF := hSqrt hf hf₀
  have hG := hSqrt hg hg₀
  have hEq : (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) =ᵐ[μ]
      (fun ω => Real.sqrt (f ω * g ω)) := by
    filter_upwards [hf₀] with ω hω
    exact (Real.sqrt_mul hω (g ω)).symm
  refine ⟨(hF.integrable_mul hG).congr hEq, ?_⟩
  have hNN (h : Ω → ℝ) : 0 ≤ᵐ[μ] fun ω => Real.sqrt (h ω) :=
    ae_of_all _ fun _ => Real.sqrt_nonneg _
  have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hConj (hNN f) (hNN g)
    (by simpa using hF) (by simpa using hG)
  rw [integral_congr_ae hEq] at h
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hF' : (∫ ω, Real.sqrt (f ω) ^ 2 ∂μ) = ∫ ω, f ω ∂μ :=
    integral_congr_ae (hf₀.mono fun _ hω => Real.sq_sqrt hω)
  have hG' : (∫ ω, Real.sqrt (g ω) ^ 2 ∂μ) = ∫ ω, g ω ∂μ :=
    integral_congr_ae (hg₀.mono fun _ hω => Real.sq_sqrt hω)
  rw [hF', hG'] at h
  simp only [Nat.cast_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [← Real.sqrt_mul (integral_nonneg_of_ae hf₀)] at h
  exact h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
