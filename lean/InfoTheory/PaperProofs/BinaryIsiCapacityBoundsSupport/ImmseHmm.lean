import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzTools
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzLimit

/-!
# Lemma 5: Unblocked I-MMSE Low-SNR Achievability Components for Finite-State HMMs

Self-contained Mathlib proofs (using ONLY `GallagerBlockInput`, zero paper-own `*Input` structures)
for the algebraic and Toeplitz Padé upper-bound components of Lemma 5 (`lem:immse-hmm`) in
`paper/binary-isi-capacity-bounds/main.tex`:
- Exact nonzero-mean norm identity `‖D + D' - μ‖² - ‖D‖² - ‖D'‖² = 2 ⟨D - μ, D' - μ⟩ - ‖μ‖²`;
- Scalar exponential Taylor remainder `|exp w - 1 - w| ≤ 2 w²` on `|w| ≤ 1`;
- Finite-truncation Toeplitz Padé–Cauchy–Schwarz upper bound `dicode_hmm_pade_upper_step`
  for any stationary process `P` on the dicode channel.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Exact Nonzero-Mean Norm Identity & Exponential Taylor Bound -/

/-- Exact vector norm identity in Lemma 5 (eq. (19)):
`‖D + D' - μ‖² - ‖D‖² - ‖D'‖² = 2 ⟨D - μ, D' - μ⟩ - ‖μ‖²`. -/
theorem nonzero_mean_norm_identity {d : ℕ} (D D' μ : Fin d → ℝ) :
    (∑ j : Fin d, (D j + D' j - μ j) ^ 2) - (∑ j : Fin d, (D j) ^ 2) - (∑ j : Fin d, (D' j) ^ 2) =
      2 * (∑ j : Fin d, (D j - μ j) * (D' j - μ j)) - (∑ j : Fin d, (μ j) ^ 2) := by
  have hpt : ∀ j : Fin d,
      (D j + D' j - μ j) ^ 2 - (D j) ^ 2 - (D' j) ^ 2 =
        2 * ((D j - μ j) * (D' j - μ j)) - (μ j) ^ 2 := fun j => by ring
  calc (∑ j : Fin d, (D j + D' j - μ j) ^ 2) - (∑ j : Fin d, (D j) ^ 2) - (∑ j : Fin d, (D' j) ^ 2)
      = ∑ j : Fin d, ((D j + D' j - μ j) ^ 2 - (D j) ^ 2 - (D' j) ^ 2) := by
          simp only [Finset.sum_sub_distrib]
    _ = ∑ j : Fin d, (2 * ((D j - μ j) * (D' j - μ j)) - (μ j) ^ 2) :=
          Finset.sum_congr rfl fun j _ => hpt j
    _ = 2 * (∑ j : Fin d, (D j - μ j) * (D' j - μ j)) - (∑ j : Fin d, (μ j) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Exponential Taylor remainder `|exp w - 1 - w| ≤ 2 w²` for all `|w| ≤ 1` (Lemma 5). -/
theorem exp_sub_one_sub_abs_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.exp w - 1 - w| ≤ 2 * w ^ 2 := by
  have hlb : 0 ≤ Real.exp w - 1 - w := by
    have := Real.add_one_le_exp w
    linarith
  rw [abs_of_nonneg hlb]
  have h2 : Real.exp w - (1 + w) ≤ 2 * w ^ 2 := by
    have hbd := Real.exp_bound hw (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      zero_add, Nat.cast_ofNat] at hbd
    norm_num at hbd
    have hle : |Real.exp w - (1 + w)| ≤ 2 * w ^ 2 := by nlinarith [sq_nonneg w]
    linarith [(abs_le.mp hle).2]
  linarith

/-! ### 2. Banded-Toeplitz Padé Upper Bound for Dicode Processes (Lemma 5 Upper Side) -/

/-- Banded-Toeplitz Padé–Cauchy–Schwarz upper bound (Lemma 5 upper side on the dicode channel):
for any stationary process `P` with `defectProb P < 1` and any lag truncation `L : ℕ`,
setting `w_k = b_k` for `k ≤ L` and `0` for `k > L`, with
`S_L = (1 - p)² + 2 ∑_{k=1}^L b_k² > 0` and `R_L = |1 - p| + 2 ∑_{k=1}^L |b_k|`,
`J(P) ≤ 2 s² (1 - p) - 4 s⁴ S_L² / (S_L + (8/3) s² (1 - p) R_L²)`. -/
theorem dicode_hmm_pade_upper_step (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) (hp1 : defectProb P < 1) (L : ℕ) :
    let s := snrS σsq
    let p := defectProb P
    let S_L := (1 - p) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (modOutCorr P k) ^ 2
    let R_L := |1 - p| + 2 * ∑ k ∈ Finset.Icc 1 L, |modOutCorr P k|
    dicodeInfoRate σsq P ≤
      2 * s ^ 2 * (1 - p) - 4 * s ^ 4 * S_L ^ 2 / (S_L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R_L ^ 2) := by
  intro s p S_L R_L
  let w : ℕ → ℝ := fun k => if k ≤ L then modOutCorr P k else 0
  have hsupp : ∀ k > L, w k = 0 := fun k hk => by simp [w, Nat.not_le.mpr hk]
  have hw0 : w 0 = 1 - p := by simp [w, modOutCorr, p]
  have hS_pos : 0 < S_L := by
    have h1 : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 ≤ 2 * ∑ k ∈ Finset.Icc 1 L, (modOutCorr P k) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hB_eq : (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (w k) ^ 2 = S_L := by
    rw [hw0]
    simp only [S_L]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => by simp [w, (Finset.mem_Icc.mp hk).2]
  have hA_eq : w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k = S_L := by
    rw [hw0, ← sq]
    simp only [S_L]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => by simp [w, (Finset.mem_Icc.mp hk).2, sq]
  have hR_eq : |w 0| + 2 * ∑ k ∈ Finset.Icc 1 L, |w k| = R_L := by
    rw [hw0]
    simp only [R_L]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => by simp [w, (Finset.mem_Icc.mp hk).2]
  have hlim := toeplitz_pade_limit G hσ P L w hsupp (by rw [hB_eq]; exact hS_pos)
  dsimp only at hlim
  rw [hA_eq, hB_eq, hR_eq] at hlim
  linarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
