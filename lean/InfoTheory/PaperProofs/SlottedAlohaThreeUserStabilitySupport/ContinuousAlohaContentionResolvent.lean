import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Lean.Util.CollectAxioms

/-! Invariant law at contention epochs of a geometrically stopped tick chain. -/

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_epoch_bounded_integrable {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf x)

private theorem ct_epoch_integral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  calc
    _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, C ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const _) (Eventually.of_forall hf)
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

/-- If the stationary tick kernel is a mixture of an arrival step and
a contention step, the same law is invariant from the instant just
before one contention to the instant just before the next. The epoch
step first performs contention, then a geometric number of arrivals. -/
theorem aloha_ct_contention_epoch_invariant_of_ticks {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (π : ProbabilityMeasure X) (a : ℝ)
    (ha : 0 ≤ a) (ha₁ : a < 1) (A C : (X → ℝ) → X → ℝ)
    (hA : ∀ {g : X → ℝ} {B : ℝ}, (∀ x, |g x| ≤ B) → ∀ x, |A g x| ≤ B)
    (hC : ∀ {g : X → ℝ} {B : ℝ}, (∀ x, |g x| ≤ B) → ∀ x, |C g x| ≤ B)
    (hstat : ∀ (g : X → ℝ), (∃ B, ∀ x, |g x| ≤ B) →
      (∫ x, (1 - a) * C g x + a * A g x ∂(π : Measure X)) = ∫ x, g x ∂(π : Measure X))
    (f : X → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    (∫ x, ∑' n : ℕ, ((1 - a) * a ^ n) * C (A^[n] f) x ∂(π : Measure X)) = ∫ x, f x ∂(π : Measure X) := by
  let μ := (π : Measure X)
  let u := fun n : ℕ => ∫ x, A^[n] f x ∂μ
  let v := fun n : ℕ => ∫ x, C (A^[n] f) x ∂μ
  let k := fun n : ℕ => (1 - a) * a ^ n
  let F := fun (n : ℕ) (x : X) => k n * C (A^[n] f) x
  have hk (n : ℕ) : 0 ≤ k n := mul_nonneg (sub_nonneg.mpr ha₁.le) (pow_nonneg ha n)
  have hfA (n : ℕ) : ∀ x, |A^[n] f x| ≤ B := by
    induction n with
    | zero => exact hf
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hA ih
  have hfC (n : ℕ) : ∀ x, |C (A^[n] f) x| ≤ B := hC (hfA n)
  have hu (n : ℕ) : |u n| ≤ B := ct_epoch_integral_bound μ _ (hfA n)
  have hu_eq (n : ℕ) : u n = (1 - a) * v n + a * u (n + 1) := by
    have h := hstat (A^[n] f) ⟨B, hfA n⟩
    change (∫ x, (1 - a) * C (A^[n] f) x + a * A (A^[n] f) x ∂μ) = u n at h
    rw [integral_add ((ct_epoch_bounded_integrable μ (hfC n)).const_mul _)
      ((ct_epoch_bounded_integrable μ (hA (hfA n))).const_mul _), integral_const_mul,
      integral_const_mul] at h
    simpa only [u, v, Function.iterate_succ_apply'] using h.symm
  have hF_bnd (n : ℕ) (x : X) : |F n x| ≤ k n * B := by
    unfold F
    rw [abs_mul, abs_of_nonneg (hk n)]
    exact mul_le_mul_of_nonneg_left (hfC n x) (hk n)
  have hF_i (n : ℕ) : Integrable (F n) μ := ct_epoch_bounded_integrable μ (hF_bnd n)
  have hF_s : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    refine (((summable_geometric_of_lt_one ha ha₁).mul_left (1 - a)).mul_right B).of_norm_bounded fun n => ?_
    change ‖∫ x, ‖F n x‖ ∂μ‖ ≤ k n * B
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ _x, k n * B ∂μ := integral_mono (hF_i n).norm (integrable_const _)
        fun x => by simpa only [Real.norm_eq_abs] using hF_bnd n x
      _ = _ := by simp only [integral_const, probReal_univ, one_smul]
  have hs : Summable (fun n => a ^ n * u n) := by
    refine ((summable_geometric_of_lt_one ha ha₁).mul_right B).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha n)]
    exact mul_le_mul_of_nonneg_left (hu n) (pow_nonneg ha n)
  have hs' : Summable (fun n => a ^ (n + 1) * u (n + 1)) := (summable_nat_add_iff 1).mpr hs
  have hF_id (n : ℕ) : (∫ x, F n x ∂μ) = a ^ n * u n - a ^ (n + 1) * u (n + 1) := by
    unfold F
    rw [integral_const_mul]
    change k n * v n = _
    rw [hu_eq n, pow_succ]
    unfold k
    ring
  change (∫ x, ∑' n, F n x ∂μ) = u 0
  rw [← integral_tsum_of_summable_integral_norm hF_i hF_s]
  simp_rw [hF_id]
  rw [Summable.tsum_sub hs hs', hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, add_sub_cancel_right]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_ct_contention_epoch_invariant_of_ticks
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
