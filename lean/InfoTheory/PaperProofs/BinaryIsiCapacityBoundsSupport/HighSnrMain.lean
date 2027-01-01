import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.HighSnrLocal

/-!
# Lemma 8 & Theorem 6: High-SNR Run-Length Projection Algebra & Linear-Term Cancellation

Self-contained Mathlib proofs (zero paper-own `*Input` structures) for the algebraic and
combinatorial core of Lemma 8 (`lem:high-snr-dv`) and Theorem 6 (`thm:high-snr`) in
`paper/binary-isi-capacity-bounds/main.tex`:
- Exact run-length step identity `2 (A_j - 1) = A_{j-1} + S_{L,j}` when `A_{j-1} < L`;
- Exact geometric projection variance `E_U[B_{k,j}²] = ∑_{a=1}^{k-1} 2^{-a} a² + 2^{1-k} (k+1)² = 6 - 2^{2-k}`;
- Exact half-variance identity `(1/2) V_k = 3 - 2^{1-k}`;
- Exact linear-term cancellation & `2^{1-L}` tail bound at `L = ⌈32 t⌉`;
- Outward-rounded Markov-order threshold `0.4808 < 1 / (3 log 2)` (`inv_three_log_two_gt`).
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Exact Run-Length Projection Algebra (Lemma 8) -/

/-- Exact pointwise run-length step identity (Lemma 8(1)):
when `A_{j-1} < L`, setting `A_j = A_{j-1} + 1` if `M_j = +1` (`true`) and `A_j = 1` if
`M_j = -1` (`false`), we have `2 (A_j - 1) = A_{j-1} + A_{j-1} · signVal M_j`. -/
theorem run_length_step_identity (A_prev : ℕ) (M_same : Bool) :
    let A_next : ℕ := if M_same then A_prev + 1 else 1
    2 * ((A_next : ℝ) - 1) = (A_prev : ℝ) + (A_prev : ℝ) * signVal M_same := by
  cases M_same <;> simp [signVal] <;> ring

/-- Exact second moment of the order-`k` projected run length `B_{k,j}` under `U` (Lemma 8):
for every `k ≥ 1`, `∑_{a=1}^{k-1} (1/2)^a a² + (1/2)^{k-1} (k + 1)² = 6 - 2^{2 - k} = V_k`. -/
theorem V_run_exact_sum {k : ℕ} (hk : 1 ≤ k) :
    (∑ a ∈ Finset.Icc 1 (k - 1), (1 / 2 : ℝ) ^ a * (a : ℝ) ^ 2) +
      (1 / 2 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) ^ 2 = V_run k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp [V_run]
      norm_num
    · have hm1 : 1 ≤ m + 1 := by omega
      have hprev := ih hm1
      have hIcc : Finset.Icc 1 (m + 2 - 1) = insert (m + 1) (Finset.Icc 1 (m + 1 - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (m + 1) ∉ Finset.Icc 1 (m + 1 - 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1]
      have hsum_prev : ∑ a ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ a * (a : ℝ) ^ 2 =
          V_run (m + 1) - (1 / 2 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        rw [hsub2] at hprev; linarith
      rw [hsub2, hsum_prev]
      unfold V_run
      have hpow_z : (2 : ℝ) ^ (2 - ((m + 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (2 - ((m + 1 : ℕ) : ℤ)) / 2 := by
        have hz : (2 - ((m + 2 : ℕ) : ℤ)) = (2 - ((m + 1 : ℕ) : ℤ)) - 1 := by omega
        rw [hz, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have hpow_m : (2 : ℝ) ^ (2 - ((m + 1 : ℕ) : ℤ)) = 2 * (1 / 2 : ℝ) ^ m := by
        have hz : (2 - ((m + 1 : ℕ) : ℤ)) = 1 - (m : ℤ) := by omega
        rw [hz, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, one_div, inv_pow,
            div_eq_mul_inv]
      rw [hpow_z, hpow_m, pow_succ]
      push_cast
      ring

/-- Half-variance identity `(1 / 2) V_k = 3 - 2^{1 - k}` (Theorem 6). -/
theorem half_V_run_eq (k : ℕ) :
    (1 / 2 : ℝ) * V_run k = 3 - (2 : ℝ) ^ (1 - (k : ℤ)) := by
  unfold V_run
  have hz : (2 - (k : ℤ)) = (1 - (k : ℤ)) + 1 := by omega
  rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

/-- Exact linear-term cancellation in Theorem 6:
combining the linearized rate bound `J - I_iud ≤ -h S - d + ε_1` with the Donsker–Varadhan
output KL lower bound `d ≥ -h S - (1/2) h² V_k - ε_2` cancels `-h S` identically and leaves
`J - I_iud ≤ (3 - 2^{1-k}) h² + ε_1 + ε_2`. -/
theorem high_snr_linear_cancellation {J_diff h S d ε1 ε2 : ℝ} (k : ℕ)
    (hlin : J_diff ≤ -h * S - d + ε1)
    (hdv : -h * S - (1 / 2 : ℝ) * h ^ 2 * V_run k - ε2 ≤ d) :
    J_diff ≤ (3 - (2 : ℝ) ^ (1 - (k : ℤ))) * h ^ 2 + ε1 + ε2 := by
  have hhv := half_V_run_eq k
  have hVeq : (1 / 2 : ℝ) * h ^ 2 * V_run k = (3 - (2 : ℝ) ^ (1 - (k : ℤ))) * h ^ 2 := by
    calc (1 / 2 : ℝ) * h ^ 2 * V_run k = ((1 / 2 : ℝ) * V_run k) * h ^ 2 := by ring
      _ = (3 - (2 : ℝ) ^ (1 - (k : ℤ))) * h ^ 2 := by rw [hhv]
  linarith

/-- Tail bound `2^{1 - L} ≤ 2 exp(-t / 3)` at `L = ⌈32 t⌉` for `t ≥ 0` (Theorem 6). -/
theorem high_snr_truncation_tail {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) ^ (1 - ((Nat.ceil (32 * t) : ℕ) : ℤ)) ≤ 2 * Real.exp (-(1 / 3 : ℝ) * t) := by
  set L := Nat.ceil (32 * t)
  have hL_ge : 32 * t ≤ (L : ℝ) := Nat.le_ceil (32 * t)
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  have h1 : Real.exp ((1 / 3 : ℝ) * t) ≤ (2 : ℝ) ^ L := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp_eq : (2 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  have hprod : 1 ≤ Real.exp (-(1 / 3 : ℝ) * t) * (2 : ℝ) ^ L := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(1 / 3 : ℝ) * t)))
    rw [← Real.exp_add] at hmul
    have hzero : -(1 / 3 : ℝ) * t + (1 / 3 : ℝ) * t = 0 := by ring
    rwa [hzero, Real.exp_zero] at hmul
  nlinarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
