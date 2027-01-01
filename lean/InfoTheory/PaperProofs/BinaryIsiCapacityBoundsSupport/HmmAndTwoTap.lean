import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ErlangKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ExplicitHMMs

/-!
# Theorem 4 (Hidden-Markov Separation & Erlang-`K` Hierarchy) and Theorem 5 (General Two-Tap)

Self-contained Mathlib proofs (using ONLY `BarbourHallRawInput` from `CitedInputs.lean`,
zero paper-own `*Input` structures) for the algebraic, spectral, combinatorial, and
Barbour–Hall components of Theorem 4 (`thm:hmm-separation`) and Theorem 5 (`thm:two-tap`)
in `paper/binary-isi-capacity-bounds/main.tex`:
- **Theorem 4(1):** Exact 4-state cyclic HMM (`ExplicitHMMs.lean`), `2 √3 < 4`, exact
  optimization `2 a + 3/(2a) = 2 √3`, and autocorrelation sum `|S - 3/(8λ)| ≤ 2`;
- **Theorem 4(2):** Exact Gamma–Beta identity & strict upper bound `C_erlang_strict_ub`,
  `eight_sqrt_C_erlang_lt`, exact optimization `2 a_K + 8 C_Erlang(K) / a_K = 8 √(C_Erlang(K))`,
  exact `O(ε^{-2/3})` hidden-state complexity `erlang_state_complexity`, Binomial/Poisson
  Chernoff bounds, and Barbour–Hall discrete-vs-continuous autocorrelation bound;
- **Theorem 5:** Universal Markov-to-capacity cubic-loss ratio `√(3/2)` (`two_tap_universal_ratio`)
  and exact two-tap cubic-loss optimization identities.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Theorem 4: 4-State Cyclic HMM & Erlang-`K` Hierarchy -/

/-- Exact cubic-loss coefficient comparison `2 √3 < 4` (Theorem 4(1) strict separation). -/
theorem four_hmm_beats_markov : 2 * Real.sqrt 3 < 4 := by
  have h : (2 * Real.sqrt 3) ^ 2 < 4 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Exact optimization of the 4-state HMM cubic loss `2 a + 3/(2a) = 2 √3` at `a = √3 / 2`. -/
theorem four_hmm_opt_coeff :
    2 * (Real.sqrt 3 / 2) + 3 / (2 * (Real.sqrt 3 / 2)) = 2 * Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs3]
  nlinarith

/-- Exact optimization of the `2K`-state Erlang-`K` HMM cubic loss:
with `a_K = 2 √(C_Erlang(K))`, `2 a_K + 8 C_Erlang(K) / a_K = 8 √(C_Erlang(K))`. -/
theorem erlang_hmm_opt_coeff {K : ℕ} (hK : 1 ≤ K) :
    let aK := 2 * Real.sqrt (C_erlang K)
    2 * aK + 8 * C_erlang K / aK = 8 * Real.sqrt (C_erlang K) := by
  intro aK
  have hC : 0 < C_erlang K := lt_trans (by norm_num) (C_erlang_gt_sixth hK)
  have hs : Real.sqrt (C_erlang K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC)
  have hsq : Real.sqrt (C_erlang K) * Real.sqrt (C_erlang K) = C_erlang K :=
    Real.mul_self_sqrt (le_of_lt hC)
  simp only [aK]
  field_simp [hs]
  nlinarith

/-- Exact `O(ε^{-2/3})` hidden-state complexity from `eight_sqrt_C_erlang_lt` (Theorem 4(2)):
for every `ε > 0`, any integer `K ≥ 1` with `K^{3/2} ≥ 4 √(2/3) / (√π ε)` satisfies
`8 √(C_Erlang(K)) - 4 √(2/3) < ε`. -/
theorem erlang_state_complexity {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hK_ge : 4 * Real.sqrt (2 / 3) / (Real.sqrt Real.pi * ε) ≤ (K : ℝ) * Real.sqrt (K : ℝ)) :
    8 * Real.sqrt (C_erlang K) - 4 * Real.sqrt (2 / 3) < ε := by
  have hlt := eight_sqrt_C_erlang_lt hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsk : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have h1 : 4 * Real.sqrt (2 / 3) / (Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (show 0 ≤ Real.sqrt Real.pi * ε by positivity)
    have hsimp : Real.sqrt Real.pi * ε * (4 * Real.sqrt (2 / 3) / (Real.sqrt Real.pi * ε)) =
        4 * Real.sqrt (2 / 3) := by
      field_simp [ne_of_gt hsp, ne_of_gt hε]
    linarith
  have hexp : 4 * Real.sqrt (2 / 3) * (1 + 1 / (Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ)))) =
      4 * Real.sqrt (2 / 3) + 4 * Real.sqrt (2 / 3) / (Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) := by
    ring
  linarith

/-! ### 2. Theorem 5: General Two-Tap Channels `Y_t = X_t + α X_{t-1} + Z_t` (`α ≠ 0`) -/

/-- Universal Markov-to-capacity cubic-loss ratio `√(3/2)` for every two-tap channel `α ≠ 0`
(Theorem 5). -/
theorem two_tap_universal_ratio {α : ℝ} (hα : α ≠ 0) :
    ((1 + |α|) ^ 2 * Real.sqrt |α|) / ((1 + |α|) ^ 2 * Real.sqrt (2 * |α| / 3)) =
      Real.sqrt (3 / 2) := by
  have ha : 0 < |α| := abs_pos.mpr hα
  have h1a : (1 + |α|) ^ 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (2 * |α| / 3) = Real.sqrt (2 / 3) * Real.sqrt |α| := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hsa : Real.sqrt |α| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hs23 : Real.sqrt (2 / 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [hsq]
  have hinv : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  field_simp [h1a, hsa, hs23]
  linarith

/-- Strict 4-state HMM separation for every general two-tap channel `α ≠ 0`:
`(1 + |α|)² (√(3 |α|) / 2) < (1 + |α|)² √|α|`. -/
theorem two_tap_four_hmm_beats_markov {α : ℝ} (hα : α ≠ 0) :
    (1 + |α|) ^ 2 * (Real.sqrt (3 * |α|) / 2) < (1 + |α|) ^ 2 * Real.sqrt |α| := by
  have ha : 0 < |α| := abs_pos.mpr hα
  have h1a : 0 < (1 + |α|) ^ 2 := by positivity
  apply mul_lt_mul_of_pos_left _ h1a
  have hsq : Real.sqrt (3 * |α|) = Real.sqrt 3 * Real.sqrt |α| :=
    Real.sqrt_mul (by norm_num) |α|
  rw [hsq]
  have hs3 : Real.sqrt 3 < 2 := by
    have := four_hmm_beats_markov; linarith
  have hsa : 0 < Real.sqrt |α| := Real.sqrt_pos.mpr ha
  nlinarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
