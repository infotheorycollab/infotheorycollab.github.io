import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open Filter Set
open scoped ContDiff Topology

/-- A continuous selection of zeros of a smooth equation inherits the
regularity of its implicit branch when the partial derivative is invertible. -/
theorem contDiffAt_critical_selection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ × E → E} {z : ℝ → E} {p : ℝ} {k : ℕ∞ω}
    (hG : ContDiffAt ℝ k G (p, z p)) (hk : k ≠ 0)
    (hPartial : (fderiv ℝ G (p, z p) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hz : ContinuousAt z p) (hEq : ∀ᶠ q in 𝓝 p, G (q, z q) = G (p, z p)) :
    ContDiffAt ℝ k z p := by
  have ht : Tendsto (fun q => (q, z q)) (𝓝 p) (𝓝 (p, z p)) :=
    continuousAt_id.tendsto.prodMk_nhds hz.tendsto
  have hlocal := ht.eventually (hG.eventually_apply_eq_iff_implicitFunction hk hPartial)
  apply (hG.contDiffAt_implicitFunction hk hPartial).congr_of_eventuallyEq
  filter_upwards [hlocal, hEq] with q hq hEqQ
  exact (hq.mp hEqQ).symm

/-- A local quadratic upper bound at a stationary point bounds the
second derivative there. -/
theorem second_deriv_le_of_local_quadratic {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hstationary : deriv f 0 = 0)
    (hquad : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 - (a / 2) * t ^ 2) :
    deriv (deriv f) 0 ≤ -a := by
  obtain ⟨s, hs, hsmooth⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let J := Ioo (-r) r
  have hJopen : IsOpen J := isOpen_Ioo
  have hJ0 : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hr, hr⟩
  have hJsub : J ⊆ s := by
    intro t ht
    apply hball
    change -r < t ∧ t < r at ht
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using ht
  have hsmoothJ : ContDiffOn ℝ 2 f J := hsmooth.mono hJsub
  have hTaylor := Real.taylor_tendsto (s := J) (convex_Ioo (-r) r) hJ0 (n := 2) hsmoothJ
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[J] (0 : ℝ) :=
    nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (hJopen.mem_nhds hJ0))
  have hpoly (t : ℝ) : taylorWithinEval f 2 J 0 t = f 0 + deriv (deriv f) 0 / 2 * t ^ 2 := by
    rw [taylorWithinEval_succ f 1 J 0 t, taylorWithinEval_succ f 0 J 0 t, taylor_within_zero_eval]
    rw [iteratedDerivWithin_of_isOpen hJopen hJ0, iteratedDerivWithin_of_isOpen hJopen hJ0]
    have hd2 : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    norm_num [iteratedDeriv_one, hd2, hstationary, smul_eq_mul]
    <;> ring
  have hlim0 : Tendsto (fun t => (f t - (f 0 + deriv (deriv f) 0 / 2 * t ^ 2)) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [hpoly, sub_zero] using hTaylor.mono_left hfilter
  have hlim : Tendsto (fun t => (f t - f 0) / t ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) 0 / 2)) := by
    have hadd := hlim0.add (tendsto_const_nhds (x := deriv (deriv f) 0 / 2))
    rw [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    field_simp [ht0]
    <;> ring
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t - f 0) / t ^ 2 ≤ -a / 2 := by
    filter_upwards [hquad.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htq ht
    rw [div_le_iff₀ (sq_pos_of_pos (show 0 < t from ht))]
    linarith only [htq]
  have h := le_of_tendsto hlim hbound
  linarith

/-- A coercive negative Hessian gives the envelope correction estimate once
the derivative of the stationary branch is known. -/
theorem envelope_correction_bound {m : ℕ} (a b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hCoercive : lam * (∑ i, (b i) ^ 2) ≤ ∑ i, a i * b i) :
    0 ≤ ∑ i, a i * b i ∧ (∑ i, a i * b i) ≤ (1 / lam) * ∑ i, (a i) ^ 2 := by
  let A := ∑ i, (a i) ^ 2
  let B := ∑ i, (b i) ^ 2
  let D := ∑ i, a i * b i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  have hD : 0 ≤ D := (mul_nonneg hlam.le hB).trans hCoercive
  refine ⟨hD, ?_⟩
  change D ≤ (1 / lam) * A
  by_cases hD0 : D = 0
  · rw [hD0]
    positivity
  · have hDpos := lt_of_le_of_ne hD (Ne.symm hD0)
    have hCS : D ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 := mul_le_mul_of_nonneg_left hCS hlam.le
    have h2 := mul_le_mul_of_nonneg_left hCoercive hA
    have h3 : (lam * D) * D ≤ A * D := by nlinarith only [h1, h2]
    have h4 := le_of_mul_le_mul_right h3 hDpos
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlam]
    simpa only [mul_comm D lam] using h4

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``contDiffAt_critical_selection, ``second_deriv_le_of_local_quadratic,
      ``envelope_correction_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless ax ∈ allowed do
        throwError "{decl} uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
