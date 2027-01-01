import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionGronwall
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The two Fatou passages needed for the operational compression bound. -/

noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Fatou on the left and reverse Fatou under a finite envelope on the
right carry an eventual integral inequality to its limiting sides. -/
theorem lintegral_le_of_pointwise_limit_and_limsup {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {f : ℕ → A → ℝ≥0∞} {g : ℕ → B → ℝ≥0∞} {F : A → ℝ≥0∞} {G H : B → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) ν)
    (hF : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (F a)))
    (hG : ∀ᵐ b ∂ν, limsup (fun n => g n b) atTop ≤ G b)
    (hH : ∀ n, g n ≤ᵐ[ν] H) (hHFin : (∫⁻ b, H b ∂ν) ≠ ∞)
    (hComparison : ∀ᶠ n in atTop, (∫⁻ a, f n a ∂μ) ≤ ∫⁻ b, g n b ∂ν) :
    (∫⁻ a, F a ∂μ) ≤ ∫⁻ b, G b ∂ν := by
  let g' (n : ℕ) := (hg n).mk (g n)
  have hEq₁ (n : ℕ) : g n =ᵐ[ν] g' n := (hg n).ae_eq_mk
  have hEq : ∀ᵐ b ∂ν, ∀ n, g n b = g' n b := ae_all_iff.mpr hEq₁
  have hSup : limsup (fun n => ∫⁻ b, g' n b ∂ν) atTop ≤ ∫⁻ b, G b ∂ν := by
    refine (limsup_lintegral_le H (fun n => (hg n).measurable_mk)
      (fun n => (hEq₁ n).symm.trans_le (hH n)) hHFin).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hG, hEq] with b hb hbe
    rwa [show (fun n => g' n b) = (fun n => g n b) from funext fun n => (hbe n).symm]
  calc
    _ = ∫⁻ a, liminf (fun n => f n a) atTop ∂μ :=
      lintegral_congr_ae (hF.mono fun _ h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, f n a ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ limsup (fun n => ∫⁻ b, g n b ∂ν) atTop :=
      liminf_le_limsup_of_frequently_le hComparison.frequently
    _ = limsup (fun n => ∫⁻ b, g' n b ∂ν) atTop :=
      congrArg (fun u => limsup u atTop) (funext fun n => lintegral_congr_ae (hEq₁ n))
    _ ≤ _ := hSup

/-- A lower bound on nonnegative coefficient integrals yields an upper
bound on the limsup of their exponential weights. -/
theorem limsup_ofReal_exp_neg_le {a : ℝ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ENNReal.ofReal a ≤ liminf (fun n => ENNReal.ofReal (f n)) atTop) :
    limsup (fun n => ENNReal.ofReal (exp (-f n))) atTop ≤ ENNReal.ofReal (exp (-a)) := by
  have hE (ε : ℝ) (hε : 0 < ε) :
      limsup (fun n => ENNReal.ofReal (exp (-f n))) atTop ≤ ENNReal.ofReal (exp (-(a - ε))) := by
    by_cases hPos : 0 < a - ε
    · have hLess : ENNReal.ofReal (a - ε) < liminf (fun n => ENNReal.ofReal (f n)) atTop :=
        (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨sub_lt_self _ hε, by linarith⟩).trans_le h
      refine limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_lt_liminf hLess).mono fun n hn => ?_)
      have hReal := (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg hReal.le))
    · refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hf n]))
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hLimit : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hTarget : Tendsto (fun n => ENNReal.ofReal (exp (-(a - ε n)))) atTop
      (𝓝 (ENNReal.ofReal (exp (-a)))) := by
    have h' : Tendsto (fun n => -(a - ε n)) atTop (𝓝 (-(a - 0))) :=
      (tendsto_const_nhds.sub hLimit).neg
    simpa only [Function.comp_def, sub_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp h')
  refine ge_of_tendsto hTarget (Eventually.of_forall fun n => hE (ε n) ?_)
  dsimp only [ε]
  positivity

/-- On the compression interval the weight ratio is the exponential of
the negative coefficient integral over the remaining interval. -/
theorem AdmissibleSubsolution.W_ratio_eq_exp_neg_integral {b c d1 D1 w : ℝ}
    (sub : AdmissibleSubsolution b c d1 D1 w) (hLam : IntegrableOn sub.lam (Ioc 0 w))
    {s : ℝ} (hs : s ∈ Icc 0 w) :
    sub.W s / sub.W w = exp (-(∫ u in Ioc s w, sub.lam u)) := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
    (hLam.mono_set (Ioc_subset_Ioc_right hs.2))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mpr
    (hLam.mono_set (Ioc_subset_Ioc_left hs.1))
  have hSplit := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.2,
    intervalIntegral.integral_of_le (hs.1.trans hs.2)] at hSplit
  unfold AdmissibleSubsolution.W
  rw [← exp_sub, ← hSplit]
  congr 1
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
