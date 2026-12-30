import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Lean.Util.CollectAxioms

/-!
# Differentiating normally convergent analytic series in several parameters

The one-complex-variable Cauchy estimate applies along every complex line.
It gives operator-norm bounds on the Fréchet derivatives of the summands,
which allow repeated differentiation of the series on smaller balls.
-/

open Filter Set Metric
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

universe u

/-- Apply Cauchy's estimate along complex lines to bound the operator norm
of the derivative throughout a smaller ball. -/
theorem norm_fderiv_analytic_le_on_half_ball
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x y : E} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (ball x r))
    (hbound : ∀ z ∈ ball x r, ‖f z‖ ≤ M) (hy : y ∈ ball x (r / 2)) :
    ‖fderiv ℂ f y‖ ≤ M / (r / 2) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM (half_pos hr).le)
  intro v hv
  let γ := fun z : ℂ => y + z • v
  let U := γ ⁻¹' ball x r
  have hU : IsOpen U := isOpen_ball.preimage (by fun_prop : Continuous γ)
  have hclosed : closedBall (0 : ℂ) (r / 2) ⊆ U := by
    intro z hz
    change γ z ∈ ball x r
    apply mem_ball.mpr
    calc
      dist (γ z) x ≤ dist (γ z) y + dist y x := dist_triangle _ _ _
      _ = ‖z‖ + dist y x := by simp [γ, dist_eq_norm, norm_smul, hv]
      _ < r := by
        have hz' : ‖z‖ ≤ r / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
        have hy' := mem_ball.mp hy
        linarith only [hz', hy']
  have hg : DifferentiableOn ℂ (f ∘ γ) U := by
    intro z hz
    have hm : γ z ∈ ball x r := hz
    exact ((hf (γ z) hm).differentiableAt.comp z
      (by fun_prop : DifferentiableAt ℂ γ z)).differentiableWithinAt
  have hline : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add y)
  have hγ0 : γ 0 = y := by simp [γ]
  have hy' : y ∈ ball x r := ball_subset_ball (by linarith) hy
  have hcomp := (hf y hy').differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hγ0.symm
  rw [← hcomp.deriv, ← Complex.cderiv_eq_deriv hU hg (half_pos hr) hclosed]
  apply Complex.norm_cderiv_le (half_pos hr)
  intro z hz
  exact hbound (γ z) (hclosed (sphere_subset_closedBall hz))

/-- Smoothness of all finite orders for a locally normally convergent
series of holomorphic maps on a complex Banach-space ball. -/
theorem contDiffAt_tsum_analytic_of_norm_bound
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : E} {r : ℝ} (hr : 0 < r) {f : ℕ → E → F} {M : ℕ → ℝ}
    (hM : Summable M) (hM₀ : ∀ i, 0 ≤ M i)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball x r))
    (hbound : ∀ i z, z ∈ ball x r → ‖f i z‖ ≤ M i) :
    ContDiffAt ℂ k (fun z => ∑' i, f i z) x := by
  induction k generalizing F r M with
  | zero =>
    have hcont : ContinuousOn (fun z => ∑' i, f i z) (ball x r) := by
      apply (tendstoUniformlyOn_tsum hM hbound).continuousOn
      exact (Eventually.of_forall (fun s : Finset ℕ =>
        continuousOn_finsetSum s (fun i _ => (hf i).continuousOn))).frequently
    exact contDiffAt_zero.mpr ⟨ball x r, ball_mem_nhds x hr, hcont⟩
  | succ k ih =>
    let s := ball x (r / 2)
    let g := fun i => fderiv ℂ (f i)
    let N := fun i => M i / (r / 2)
    have hs : s ⊆ ball x r := ball_subset_ball (by linarith)
    have hxs : x ∈ s := mem_ball_self (half_pos hr)
    have hN : Summable N := hM.div_const _
    have hN₀ (i : ℕ) : 0 ≤ N i := div_nonneg (hM₀ i) (half_pos hr).le
    have hg (i : ℕ) (z : E) (hz : z ∈ s) : ‖g i z‖ ≤ N i :=
      norm_fderiv_analytic_le_on_half_ball hr (hM₀ i) (hf i) (hbound i) hz
    have hgd (i : ℕ) : AnalyticOnNhd ℂ (g i) s := ((hf i).mono hs).fderiv
    have hdiff (z : E) (hz : z ∈ s) : HasFDerivAt (fun z => ∑' i, f i z)
        (∑' i, g i z) z :=
      hasFDerivAt_tsum_of_isPreconnected hN isOpen_ball
        (convex_ball x (r / 2)).isPreconnected
        (fun i t ht => (hf i t (hs ht)).differentiableAt.hasFDerivAt)
        hg hxs (hM.of_norm_bounded fun i => hbound i x (hs hxs)) hz
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun z => ∑' i, g i z, ⟨s, ball_mem_nhds x (half_pos hr), hdiff⟩, ?_⟩
    exact ih (half_pos hr) hN hN₀ hgd hg

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.norm_fderiv_analytic_le_on_half_ball,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.contDiffAt_tsum_analytic_of_norm_bound] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
