import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionLimitCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Upper semicontinuity of a compression weight from Fatou's inequality. -/

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A pointwise lower bound on the limit inferior of nonnegative
coefficients gives the upper bound on the limiting exponential weight. -/
theorem limsup_ofReal_exp_neg_integral_le {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {q : ℕ → A → ℝ} {Q : A → ℝ}
    (hq : ∀ n, Integrable (q n) μ) (hQ : Integrable Q μ)
    (hq₀ : ∀ n, 0 ≤ᵐ[μ] q n) (hQ₀ : 0 ≤ᵐ[μ] Q)
    (hLower : ∀ᵐ a ∂μ, (Q a : EReal) ≤ liminf (fun n => (q n a : EReal)) atTop) :
    limsup (fun n => ENNReal.ofReal (exp (-(∫ a, q n a ∂μ)))) atTop ≤
      ENNReal.ofReal (exp (-(∫ a, Q a ∂μ))) := by
  refine limsup_ofReal_exp_neg_le (fun n => integral_nonneg_of_ae (hq₀ n)) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hQ hQ₀]
  have hFatou : (∫⁻ a, ENNReal.ofReal (Q a) ∂μ) ≤
      liminf (fun n => ∫⁻ a, ENNReal.ofReal (q n a) ∂μ) atTop := by
    calc
      _ ≤ ∫⁻ a, liminf (fun n => ENNReal.ofReal (q n a)) atTop ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hLower] with a ha
        have hMap := Monotone.map_liminf_of_continuousAt
          (F := atTop) (show Monotone EReal.toENNReal from fun _ _ => EReal.toENNReal_le_toENNReal)
          (fun n => (q n a : EReal)) EReal.continuous_toENNReal.continuousAt
        have h := EReal.toENNReal_le_toENNReal ha
        rw [hMap] at h
        simpa only [Function.comp_def, EReal.real_coe_toENNReal] using h
      _ ≤ _ := lintegral_liminf_le'
        (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hq n).aemeasurable)
  refine hFatou.trans_eq ?_
  congr 1
  funext n
  exact (ofReal_integral_eq_lintegral_ofReal (hq n) (hq₀ n)).symm

/-- Multiplying an upper-semicontinuous factor by a convergent
nonnegative factor preserves the limit-superior inequality. -/
theorem limsup_ofReal_mul_of_tendsto {x y : ℕ → ℝ} {X Y : ℝ}
    (hx : ∀ n, 0 ≤ x n)
    (hX : 0 ≤ X)
    (hUpper : limsup (fun n => ENNReal.ofReal (x n)) atTop ≤ ENNReal.ofReal X)
    (hY : Tendsto y atTop (𝓝 Y)) :
    limsup (fun n => ENNReal.ofReal (x n * y n)) atTop ≤ ENNReal.ofReal (X * Y) := by
  have hYlim : limsup (fun n => ENNReal.ofReal (y n)) atTop = ENNReal.ofReal Y :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hY).limsup_eq
  have hYtop : limsup (fun n => ENNReal.ofReal (y n)) atTop ≠ ∞ := by
    rw [hYlim]
    exact ENNReal.ofReal_ne_top
  have hXtop : limsup (fun n => ENNReal.ofReal (x n)) atTop ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  calc
    _ = limsup (fun n => ENNReal.ofReal (x n) * ENNReal.ofReal (y n)) atTop :=
      congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop)
        (funext fun n => ENNReal.ofReal_mul (hx n))
    _ ≤ limsup (fun n => ENNReal.ofReal (x n)) atTop *
        limsup (fun n => ENNReal.ofReal (y n)) atTop :=
      ENNReal.limsup_mul_le' (Or.inr hYtop) (Or.inl hXtop)
    _ ≤ ENNReal.ofReal X * ENNReal.ofReal Y := by
      rw [hYlim]
      gcongr
    _ = _ := (ENNReal.ofReal_mul hX).symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
