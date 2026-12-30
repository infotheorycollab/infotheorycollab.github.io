import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCm
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineAWGNTransfer
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineRootCoordinate
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Fixed-width Poisson approximation in the inward peak coordinate. -/

open scoped BigOperators BoundedContinuousFunction Classical CompactlySupported ENNReal Topology
open Filter MeasureTheory Set
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Reflect the centered Gaussian input on `[-a,a]` into `[0,2a]`. -/
noncomputable def awgnInwardPrior (a : ℝ) (P : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  P.map (fun t => a - t)

/-- Gaussian input in the inward coordinate, multiplied by the exponential of capacity. -/
noncomputable def awgnPeakMeasure (a : ℝ) (P : ProbabilityMeasure ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (awgnCap P)) • (awgnInwardPrior a P : Measure ℝ)

theorem fixedWidth_peak_sqrt {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) :
    Real.sqrt (2 * a * b + a ^ 2 + b ^ 2) = b + a := by
  rw [show 2 * a * b + a ^ 2 + b ^ 2 = (b + a) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

theorem fixedWidth_root_width {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) :
    2 * (Real.sqrt (2 * a * b + a ^ 2 + b ^ 2) - Real.sqrt (b ^ 2)) = 2 * a := by
  rw [fixedWidth_peak_sqrt hb ha, Real.sqrt_sq hb]
  ring

theorem inwardCentered_eq_root {b a x : ℝ} (hb : 0 ≤ b) (ha : 0 < a) :
    a - intensityToCentered b a x =
      2 * (Real.sqrt (2 * a * b + a ^ 2 + b ^ 2) - Real.sqrt (x + b ^ 2)) := by
  rw [fixedWidth_peak_sqrt hb ha, intensityToCentered, add_comm x (b ^ 2)]
  ring

private theorem inwardPrior_toMeasure_eq_sum {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) :
    (awgnInwardPrior a (centeredPrior opt) : Measure ℝ) =
      ∑ i : Fin opt.k, ENNReal.ofReal (opt.w.pmf i) •
        Measure.dirac (a - intensityToCentered b a (opt.pts i)) := by
  let g : ℝ → ℝ := fun t => a - t
  have hg : Measurable g := measurable_const.sub measurable_id
  change Measure.map g (∑ i : Fin opt.k, ENNReal.ofReal (opt.w.pmf i) •
    Measure.dirac (intensityToCentered b a (opt.pts i))) = _
  induction (Finset.univ : Finset (Fin opt.k)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Measure.map_add _ _ hg, ih,
      Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg]

/-- At a fixed Gaussian width, reflection of the centered Poisson prior
gives precisely the Poisson root-inward measure after capacity scaling. -/
theorem rootPeakMeasure_eq_scaled_inwardPrior {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) :
    rootPeakMeasure opt =
      ENNReal.ofReal (Real.exp (dtpcCapNats (b ^ 2) (2 * a * b + a ^ 2) (2 * a * b + a ^ 2))) •
        (awgnInwardPrior a (centeredPrior opt) : Measure ℝ) := by
  rw [rootPeakMeasure_eq_sum (sq_nonneg b) (by positivity) opt,
    inwardPrior_toMeasure_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, inwardCentered_eq_root hb ha]

/-- An open set with positive mass in a reflected finite prior contains a point
of its reflected support. -/
theorem inwardPrior_exists_atom {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) {U : Set ℝ}
    (hU : MeasurableSet U) (hpos : 0 < (awgnInwardPrior a (centeredPrior opt) : Measure ℝ) U) :
    ∃ i : Fin opt.k, a - intensityToCentered b a (opt.pts i) ∈ U := by
  by_contra! hnone
  rw [inwardPrior_toMeasure_eq_sum] at hpos
  have hzero (s : Finset (Fin opt.k)) :
      (∑ i ∈ s, ENNReal.ofReal (opt.w.pmf i) •
        Measure.dirac (a - intensityToCentered b a (opt.pts i))) U = 0 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, add_apply, ih, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hU]
      simp [hnone i]
  exact hpos.ne' (hzero Finset.univ)

theorem awgnInwardPrior_tendsto_fixed_width {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbt : Tendsto b atTop atTop)
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a * b n + a ^ 2))
    {P : ProbabilityMeasure ℝ} (hPsupp : (P : Measure ℝ) (Icc (-a) a)ᶜ = 0)
    (hPkkt : ∀ t ∈ Icc (-a) a, awgnKKTGap P t ≤ 0) :
    Tendsto (fun n => awgnInwardPrior a (centeredPrior (opt n))) atTop
      (𝓝 (awgnInwardPrior a P)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (centeredPrior_tendsto_awgn ha hb (fun _ => ha) hbt tendsto_const_nhds opt hPsupp hPkkt)
    (continuous_const.sub continuous_id)

/-- Capacity scaling preserves fixed-width convergence against compact tests. -/
theorem rootPeakMeasure_tendsto_awgn_peak_fixed_width {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hbt : Tendsto b atTop atTop)
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a * b n + a ^ 2))
    {P : ProbabilityMeasure ℝ} (hPsupp : (P : Measure ℝ) (Icc (-a) a)ᶜ = 0)
    (hPkkt : ∀ t ∈ Icc (-a) a, awgnKKTGap P t ≤ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂rootPeakMeasure (opt n)) atTop
      (𝓝 (∫ x, f x ∂awgnPeakMeasure a P)) := by
  let fBCF : ℝ →ᵇ ℝ := (⟨⟨f, hf⟩, hc⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
  have hconv := awgnInwardPrior_tendsto_fixed_width ha hb hbt opt hPsupp hPkkt
  have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) fBCF
  have hprior := centeredPrior_tendsto_awgn ha hb (fun _ => ha) hbt tendsto_const_nhds opt hPsupp hPkkt
  have hcap := dtpcCapNats_tendsto_awgnCap ha (lt_add_one a) hb (fun _ => ha) hbt
    tendsto_const_nhds opt hPsupp hprior
  have hs := Real.continuous_exp.continuousAt.tendsto.comp hcap
  have hmul := hs.mul htest
  rw [awgnPeakMeasure, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul]
  refine hmul.congr (fun n => ?_)
  rw [rootPeakMeasure_eq_scaled_inwardPrior (hb n).le ha, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rfl

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
