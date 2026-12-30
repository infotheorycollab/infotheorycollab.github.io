import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Integrals of functions bounded by convergent densities

Convergence in total mass upgrades pointwise convergence of nonnegative
densities to convergence in (L^1). A uniformly bounded ratio then passes
to the limit even when its dominating density changes.
-/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Pointwise convergence of integrable nonnegative functions, together
with convergence of their integrals, implies convergence in (L^1). -/
theorem integral_abs_sub_tendsto_zero_of_density_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (hint : ∀ n, Integrable (F n) μ) (hfi : Integrable f μ)
    (hnn : ∀ n x, 0 ≤ F n x) (hfnn : ∀ x, 0 ≤ f x)
    (hpt : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hsum : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0) := by
  let m : ℕ → X → ℝ := fun n x => min (F n x) (f x)
  have hm (n : ℕ) : Integrable (m n) μ := (hint n).inf hfi
  have hmlim := tendsto_integral_of_dominated_convergence (μ := μ) (F := m) (f := f) f
    (fun n => (hm n).aestronglyMeasurable) hfi
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn n x) (hfnn x))]
      exact min_le_right _ _)
    (Eventually.of_forall fun x => by
      simpa only [min_self] using (hpt x).min (tendsto_const_nhds (x := f x)))
  have habs (n : ℕ) : (∫ x, |F n x - f x| ∂μ) =
      (∫ x, F n x ∂μ) + (∫ x, f x ∂μ) - 2 * ∫ x, m n x ∂μ := by
    have hp (x : X) : |F n x - f x| = F n x + f x - 2 * m n x := by
      rcases le_total (F n x) (f x) with h | h
      · simp only [m, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
      · simp only [m, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
    simp_rw [hp]
    have hsub := integral_sub ((hint n).add hfi) ((hm n).const_mul 2)
    change (∫ x, F n x + f x - 2 * m n x ∂μ) =
      (∫ x, F n x + f x ∂μ) - (∫ x, 2 * m n x ∂μ) at hsub
    rw [hsub, integral_add (hint n) hfi, integral_const_mul]
  have h := (hsum.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub (hmlim.const_mul 2)
  have hzero : (∫ x, f x ∂μ) + (∫ x, f x ∂μ) - 2 * (∫ x, f x ∂μ) = 0 := by linarith
  rw [hzero] at h
  exact h.congr' (Eventually.of_forall fun n => (habs n).symm)

/-- For a product of a convergent density and a uniformly bounded ratio,
the integral converges to that of the limiting product. -/
theorem integral_density_mul_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {F H : ℕ → X → ℝ} {f h : X → ℝ}
    {C : ℝ} (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hH : ∀ n, AEStronglyMeasurable (H n) μ) (hnf : ∀ x, 0 ≤ f x)
    (hb : ∀ᶠ n in atTop, ∀ x, |H n x| ≤ C)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    (hL1 : Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * H n x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ)) := by
  let a (n : ℕ) := ∫ x, (F n x - f x) * H n x ∂μ
  let b (n : ℕ) := ∫ x, f x * H n x ∂μ
  have hm : Tendsto b atTop (𝓝 (∫ x, f x * h x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (C * f ·)
      (Eventually.of_forall fun n => hf.aestronglyMeasurable.mul (hH n)) ?_ (hf.const_mul C) ?_
    · exact hb.mono fun _ hb' => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnf x), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb' x) (hnf x)
    · exact hpt.mono fun x hx => hx.const_mul (f x)
  have hInt (n : ℕ) (hbn : ∀ x, |H n x| ≤ C) {G : X → ℝ} (hg : Integrable G μ) :
      Integrable (fun x => G x * H n x) μ :=
    (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul (hH n))
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (H n x), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbn x) (norm_nonneg _))
  have ha : Tendsto a atTop (𝓝 0) := by
    have hdom : ∀ᶠ n in atTop, ‖a n‖ ≤ C * ∫ x, |F n x - f x| ∂μ := by
      filter_upwards [hb] with n hbn
      have h := (hF n).sub hf
      calc
        _ ≤ ∫ x, ‖(F n x - f x) * H n x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, C * |F n x - f x| ∂μ :=
          integral_mono_ae (hInt n hbn h).norm (h.abs.const_mul C) (Eventually.of_forall fun x => by
            change ‖(F n x - f x) * H n x‖ ≤ C * |F n x - f x|
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
            exact mul_le_mul_of_nonneg_left (hbn x) (abs_nonneg _))
        _ = _ := integral_const_mul _ _
    have hsmall := squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (a n)) hdom (by
      simpa only [mul_zero] using hL1.const_mul C)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hsmall
  have hsum := ha.add hm
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hb] with n hbn
  dsimp only [a, b]
  have hadd := integral_add (hInt n hbn ((hF n).sub hf)) (hInt n hbn hf)
  change (∫ x, (F n x - f x) * H n x + f x * H n x ∂μ) =
    (∫ x, (F n x - f x) * H n x ∂μ) + (∫ x, f x * H n x ∂μ) at hadd
  rw [← hadd]
  simp only [sub_mul, sub_add_cancel]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.integral_abs_sub_tendsto_zero_of_density_tendsto,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.integral_density_mul_tendsto] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
