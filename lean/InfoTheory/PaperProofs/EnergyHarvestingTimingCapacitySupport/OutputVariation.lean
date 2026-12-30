import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import Mathlib.Analysis.Real.Sqrt

/-! A square-root bound on the output perturbation from the Bregman budget. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem bregman_ge_sqrt_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ bregman u v := by
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [bregman, ↓reduceIte, sub_zero, zero_add, Real.sqrt_zero, zero_sub, neg_sq,
      Real.sq_sqrt hv.le, le_refl]
  let x := Real.sqrt u
  let y := Real.sqrt v
  have hx : 0 < x := Real.sqrt_pos.2 hpos
  have hy : 0 < y := Real.sqrt_pos.2 hv
  have hx2 : x ^ 2 = u := Real.sq_sqrt hu
  have hy2 : y ^ 2 = v := Real.sq_sqrt hv.le
  have hLog : Real.log (u / v) = 2 * Real.log (x / y) := by
    rw [← hx2, ← hy2, ← div_pow, Real.log_pow]
    norm_num
  have hL := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx hy))
    (show 0 ≤ 2 * u by positivity)
  have hScale : (2 * u) * (1 - (x / y)⁻¹) = 2 * u - 2 * x * y := by
    rw [inv_div, ← hx2]
    field_simp [hx.ne']
  rw [hScale] at hL
  change (x - y) ^ 2 ≤ bregman u v
  rw [bregman, ite_eq_right hpos.ne', hLog]
  nlinarith only [hL, hx2, hy2]

/-- For two positive-slot output distributions, a uniform bound on the
finite Bregman sums gives an `ℓ¹` deviation at most twice its square root. -/
theorem DistN.output_variation_le_of_bregman_budget (P Q : DistN)
    (hQ : ∀ t, 1 ≤ t → 0 < Q.p t) {B : ℝ}
    (hB : ∀ n : ℕ, ∑ t ∈ Finset.range n, bregman (P.p t) (Q.p t) ≤ B) :
    Summable (fun t => |P.p t - Q.p t|) ∧ (∑' t, |P.p t - Q.p t|) ≤ 2 * Real.sqrt B := by
  have hB0 : 0 ≤ B := by simpa using hB 0
  let f (t : ℕ) := |Real.sqrt (P.p t) - Real.sqrt (Q.p t)|
  let g (t : ℕ) := Real.sqrt (P.p t) + Real.sqrt (Q.p t)
  have hTerm (t : ℕ) : |P.p t - Q.p t| = f t * g t := by
    have h := calc
      P.p t - Q.p t = (Real.sqrt (P.p t)) ^ 2 - (Real.sqrt (Q.p t)) ^ 2 := by
        rw [Real.sq_sqrt (P.nonneg t), Real.sq_sqrt (Q.nonneg t)]
      _ = (Real.sqrt (P.p t) - Real.sqrt (Q.p t)) * g t := by unfold g; ring
    have hG : 0 ≤ g t := by unfold g; positivity
    rw [h, abs_mul, abs_of_nonneg hG]
  have hf (t : ℕ) : f t ^ 2 ≤ bregman (P.p t) (Q.p t) := by
    change |Real.sqrt (P.p t) - Real.sqrt (Q.p t)| ^ 2 ≤ _
    rw [sq_abs]
    cases t with
    | zero => simp [P.zero_eq, Q.zero_eq, bregman]
    | succ t => exact bregman_ge_sqrt_gap (P.nonneg _) (hQ _ (by omega))
  have hg (t : ℕ) : g t ^ 2 ≤ 2 * (P.p t + Q.p t) := by
    unfold g
    nlinarith only [sq_nonneg (Real.sqrt (P.p t) - Real.sqrt (Q.p t)),
      Real.sq_sqrt (P.nonneg t), Real.sq_sqrt (Q.nonneg t)]
  have hPair := P.hasSum_one.add Q.hasSum_one
  have hAbs : Summable (fun t => |P.p t - Q.p t|) :=
    hPair.summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t =>
      abs_le.mpr ⟨by linarith only [P.nonneg t], by linarith only [Q.nonneg t]⟩)
  refine ⟨hAbs, le_of_tendsto hAbs.hasSum.tendsto_sum_nat (Eventually.of_forall (fun n => ?_))⟩
  have hF : (∑ t ∈ Finset.range n, f t ^ 2) ≤ B :=
    (Finset.sum_le_sum (fun t _ => hf t)).trans (hB n)
  have hG : (∑ t ∈ Finset.range n, g t ^ 2) ≤ 4 := by
    have hS := hPair.summable.sum_le_tsum (Finset.range n)
      (fun t _ => add_nonneg (P.nonneg t) (Q.nonneg t))
    rw [hPair.tsum_eq] at hS
    have hBound := Finset.sum_le_sum (s := Finset.range n) (fun t _ => hg t)
    rw [← Finset.mul_sum] at hBound
    linarith only [hS, hBound]
  apply le_of_sq_le_sq _ (by positivity)
  simp_rw [hTerm]
  rw [mul_pow, Real.sq_sqrt hB0]
  have hCauchy := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g).trans
    (mul_le_mul hF hG (Finset.sum_nonneg (fun t _ => sq_nonneg (g t))) hB0)
  simpa only [mul_comm B, show (2 : ℝ) ^ 2 = 4 by norm_num] using hCauchy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DistN.output_variation_le_of_bregman_budget
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DistN.output_variation_le_of_bregman_budget depends on disallowed axioms: {extra}"
