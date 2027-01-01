import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs

/-!
# Lemmas 6 & 7: High-SNR Localized Fair-Reference Cost & Quantizer-Inversion Components

Self-contained Mathlib proofs (zero paper-own `*Input` structures) for the elementary log,
geometry, transfer-matrix, and quantizer-norm inequalities in Lemma 6 (`lem:high-snr-local`)
and Lemma 7 (`lem:high-snr-tv`) of `paper/binary-isi-capacity-bounds/main.tex`:
- Log-Lipschitz bound `|log(1 + u) - log(1 + v)| ≤ log(1 + |u - v|)`;
- Square-root log bound `log(1 + w) ≤ 2 √w`;
- Distance-8 competitor inner-product bound `zᵀ z' ≤ 4` and exponent `-8t/3 + (t/18)‖z+z'‖² ≤ -4t/3`;
- Good-window transfer-matrix product `4 exp(-6t + 5t/8) ≤ 4 exp(-5t)`;
- Exact `3 × 3` quantizer row-sum norm `‖Q - I‖_∞ = 4 q ≤ 2 exp(-t/2)`.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Elementary High-SNR Log & Geometry Inequalities (Lemma 6) -/

/-- Log-Lipschitz bound `|log(1 + u) - log(1 + v)| ≤ log(1 + |u - v|)` for `u, v ≥ 0` (Lemma 6(3)). -/
theorem abs_log_one_add_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.log (1 + u) - Real.log (1 + v)| ≤ Real.log (1 + |u - v|) := by
  wlog huv : v ≤ u generalizing u v
  · have h := this hv hu (le_of_not_ge huv)
    rwa [abs_sub_comm (Real.log (1 + v)), abs_sub_comm v u] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr huv), ← Real.log_div (by linarith) (by linarith)]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Square-root log bound `log(1 + w) ≤ 2 √w` for all `w ≥ 0` (Lemma 6(2)). -/
theorem log_one_add_le_two_sqrt {w : ℝ} (hw : 0 ≤ w) :
    Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 1 + w ≤ (1 + Real.sqrt w) ^ 2 := by
    have hsq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw
    have hnn : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
    nlinarith
  have h2 : Real.log (1 + w) ≤ Real.log ((1 + Real.sqrt w) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (1 + Real.sqrt w) ≤ Real.sqrt w := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt w by positivity)
    linarith
  push_cast at h2
  linarith

/-- Distance-8 competitor inner-product & exponent bound (Lemma 6(2)):
if `‖z‖² = 8`, `‖z'‖² = 8`, and `‖z - z'‖² ≥ 8`, then `zᵀ z' ≤ 4`, `‖z + z'‖² ≤ 24`,
and `-8t/3 + (t/18) ‖z + z'‖² ≤ -4t/3` for all `t ≥ 0`. -/
theorem dist8_pair_exponent_le {m : ℕ} (z z' : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∑ j : Fin m, (z j) ^ 2 = 8)
    (hz' : ∑ j : Fin m, (z' j) ^ 2 = 8)
    (hdiff : 8 ≤ ∑ j : Fin m, (z j - z' j) ^ 2) :
    (∑ j : Fin m, z j * z' j) ≤ 4 ∧
    (∑ j : Fin m, (z j + z' j) ^ 2) ≤ 24 ∧
    -(8 / 3 : ℝ) * t + (t / 18) * (∑ j : Fin m, (z j + z' j) ^ 2) ≤ -(4 / 3 : ℝ) * t := by
  have hdiff_exp : ∑ j : Fin m, (z j - z' j) ^ 2 =
      (∑ j : Fin m, (z j) ^ 2) + (∑ j : Fin m, (z' j) ^ 2) - 2 * ∑ j : Fin m, z j * z' j := by
    have hpt : ∀ j : Fin m, (z j - z' j) ^ 2 = (z j) ^ 2 + (z' j) ^ 2 - 2 * (z j * z' j) :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  have hadd_exp : ∑ j : Fin m, (z j + z' j) ^ 2 =
      (∑ j : Fin m, (z j) ^ 2) + (∑ j : Fin m, (z' j) ^ 2) + 2 * ∑ j : Fin m, z j * z' j := by
    have hpt : ∀ j : Fin m, (z j + z' j) ^ 2 = (z j) ^ 2 + (z' j) ^ 2 + 2 * (z j * z' j) :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  have hinner : ∑ j : Fin m, z j * z' j ≤ 4 := by linarith
  have hsum_le : ∑ j : Fin m, (z j + z' j) ^ 2 ≤ 24 := by linarith
  refine ⟨hinner, hsum_le, ?_⟩
  nlinarith

/-- Good-window transfer-matrix product bound (Lemma 6(3)):
with `≥ 12` changed interior edges, `4 exp(-6 t + 5 t / 8) ≤ 4 exp(-5 t)` for `t ≥ 0`. -/
theorem good_window_transfer_exp_le {t : ℝ} (ht : 0 ≤ t) :
    4 * Real.exp (-6 * t + 5 * t / 8) ≤ 4 * Real.exp (-5 * t) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith)

/-! ### 2. Exact `3 × 3` Quantizer Transition Matrix Norm (Lemma 7(2)) -/

/-- The `3 × 3` quantizer error matrix `Q - I` for thresholds `±1` on `{-2, 0, 2}`
has maximum absolute row sum `4 q` (attained at row `0`, where `q = Φ(-√t) ≤ (1/2) exp(-t/2)`). -/
theorem quantizer_row_norm_eq {q t : ℝ} (hq0 : 0 ≤ q) (hq_ub : q ≤ (1 / 2 : ℝ) * Real.exp (-t / 2)) :
    max (|q| + |-q|) (max (|q| + |-2 * q| + |q|) (|-q| + |q|)) = 4 * q ∧
    4 * q ≤ 2 * Real.exp (-t / 2) := by
  have h2q : |-2 * q| = 2 * q := by rw [abs_of_nonpos (by linarith)]; ring
  rw [abs_of_nonneg hq0, abs_neg, abs_of_nonneg hq0, h2q]
  have h1 : q + q = 2 * q := by ring
  have h2 : q + 2 * q + q = 4 * q := by ring
  rw [h1, h2]
  have hinner : max (4 * q) (2 * q) = 4 * q := max_eq_left (by linarith)
  rw [hinner, max_eq_right (by linarith)]
  exact ⟨rfl, by linarith⟩

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
