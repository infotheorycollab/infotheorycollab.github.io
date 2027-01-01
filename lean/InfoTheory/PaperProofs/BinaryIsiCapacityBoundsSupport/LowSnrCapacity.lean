import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.StationaryReduction
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzTools
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzLimit
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Scalar
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.SzegoPeak

/-!
# Proposition 1 and Theorem 2: Explicit Order-1 Bound and Explicit Low-SNR Dicode Capacity Upper Bound

Formalization of Proposition 1 (`prop:order1-explicit`) and the explicit non-asymptotic
converse of Theorem 2 (`thm:low-snr-cap`) in `paper/binary-isi-capacity-bounds/main.tex`,
with the channel reduction hypotheses in `GallagerBlockInput` and `SzegoToeplitzInput`:
- **Proposition 1:** For all `s > 0`, the unique maximum of `G(λ, s)` on `(-1, 1)`
  is `log (1 + 2s² / (1 + 2s))`, strictly below `2 s² - 4 s³ + 6 s⁴`.
- **Theorem 2 (explicit non-asymptotic upper bound):** For all `0 < s ≤ 1/16`,
  `C_dicode(σ²) ≤ 2 s² - 4 √(2/3) s³ + 4 s⁴ + 96 √(2/3) s⁵`.
- Note: The matching Appendix A achievability lower bound `2 s² - 4 √(2/3) s³ - K s⁴` relies
  on the scalar quartic KL inequality (`quartic_kl_scalar_ineq`, proved in `ScalarKernel.lean`)
  together with a 4-copy Gaussian integral expansion not yet formalized in Lean 4.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Proposition 1: Explicit Non-Asymptotic Order-1 Upper Bound -/

/-- The scalar maximum and strict quartic estimate in Proposition 1. -/
theorem szego_envelope {s : ℝ} (hs : 0 < s) :
    IsGreatest ((fun lam => G_szego lam s) '' Ioo (-1 : ℝ) 1) (Real.log (SzegoPeak.peak s)) ∧
    (∀ lam ∈ Ioo (-1 : ℝ) 1, G_szego lam s = Real.log (SzegoPeak.peak s) ↔
      lam = -1 / (1 + 2 * s)) ∧
    Real.log (SzegoPeak.peak s) < 2 * s ^ 2 - 4 * s ^ 3 + 6 * s ^ 4 := by
  refine ⟨SzegoPeak.maximum hs, fun lam hlam => (SzegoPeak.sharp hs hlam).2, ?_⟩
  exact SzegoPeak.quartic hs (fun hx => log_le_cubic hx)

/-- The capacity inequality in Proposition 1, conditional on the channel reduction. -/
theorem prop1_order1_explicit (G : GallagerBlockInput) (Sz : SzegoToeplitzInput)
    {σsq : ℝ} (hσ : 0 < σsq) : C_r 1 σsq ≤ Real.log (SzegoPeak.peak (snrS σsq)) := by
  have hs : 0 < snrS σsq := by unfold snrS; positivity
  unfold C_r
  obtain ⟨M_star, hC1_eq, _⟩ :=
    lemma1_part3_markov_attainment G (α := -1) (r := 1) (by norm_num) hσ le_rfl
  rw [hC1_eq]
  rcases Sz.order1_le_spectralRate σsq M_star hσ with hzero | ⟨lam, hlam, hG⟩
  · unfold dicodeInfoRate at hzero
    rw [hzero]
    apply Real.log_nonneg
    unfold SzegoPeak.peak
    linarith [show 0 ≤ 2 * (snrS σsq) ^ 2 / (1 + 2 * snrS σsq) by positivity]
  · exact hG.trans ((orderOneSpectralRate_le hlam (statMean_variance_mem M_star.process)).trans
      (SzegoPeak.sharp hs (abs_lt.mp hlam)).1)

/-! ### 2. Theorem 2: Explicit Non-Asymptotic Low-SNR Upper Bound (100% Proved from `GallagerBlockInput`) -/

/-- Auxiliary theorem: for every stationary process `P` and `0 < s ≤ 1/16`,
`J(P) ≤ 2 s² - 4 √(2/3) s³ + 4 s⁴ + 96 √(2/3) s⁵`. -/
theorem dicodeInfoRate_explicit_ub (G : GallagerBlockInput) {σsq : ℝ}
    (hσ : 0 < σsq) (hs16 : snrS σsq ≤ 1 / 16) (P : StationaryProcess) :
    dicodeInfoRate σsq P ≤
      2 * (snrS σsq) ^ 2 - 4 * Real.sqrt (2 / 3) * (snrS σsq) ^ 3 +
        4 * (snrS σsq) ^ 4 + 96 * Real.sqrt (2 / 3) * (snrS σsq) ^ 5 := by
  set s := snrS σsq
  have hs : 0 < s := by simp only [s, snrS]; positivity
  set p := defectProb P
  obtain ⟨hp0, _⟩ := defectProb_mem P
  have hsqrt_le : Real.sqrt (2 / 3) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  by_cases hp_zero : p = 0
  · rw [zero_defect_rate_proved G hσ P hp_zero]
    have h1 : 4 * Real.sqrt (2 / 3) * s ^ 3 ≤ 4 * s ^ 3 := by nlinarith [pow_pos hs 3]
    have h2 : 4 * s ^ 3 ≤ 2 * s ^ 2 := by nlinarith [sq_pos_of_pos hs]
    have h3 : 0 ≤ 4 * s ^ 4 + 96 * Real.sqrt (2 / 3) * s ^ 5 := by positivity
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    by_cases hp2s : 2 * s ≤ p
    · have htr := rate_le_two_s2_one_sub_p_proved G hσ P
      have h1 : 4 * Real.sqrt (2 / 3) * s ^ 3 ≤ 4 * s ^ 3 := by nlinarith [pow_pos hs 3]
      have h2 : 4 * s ^ 3 ≤ 2 * p * s ^ 2 := by nlinarith [sq_pos_of_pos hs]
      have h3 : 0 ≤ 4 * s ^ 4 + 96 * Real.sqrt (2 / 3) * s ^ 5 := by positivity
      linarith
    · push Not at hp2s
      have hp_half : p < 1 / 2 := by linarith
      set L : ℕ := Nat.floor (1 / (2 * p))
      have hL_le : (L : ℝ) ≤ 1 / (2 * p) := Nat.floor_le (by positivity)
      have hL_lt : 1 / (2 * p) < (L : ℝ) + 1 := Nat.lt_floor_add_one (1 / (2 * p))
      have hS2 : 1 / (3 * p) < S2_sum p L := S2_sum_gt hp_pos hp_half L hL_le hL_lt
      have hpade := triangular_pade_limit_proved G hσ P L hp_pos hp_half hL_le hL_lt
      have hsc := low_snr_explicit_scalar hs hs16 hp_pos hp2s hS2
      linarith

/-- Theorem 2 (`thm:low-snr-cap`), explicit non-asymptotic upper bound:
for all `σ² > 0` with `s = 1/σ ≤ 1/16`,
`C_dicode(σ²) ≤ 2 s² - 4 √(2/3) s³ + 4 s⁴ + 96 √(2/3) s⁵`
(proved purely from `GallagerBlockInput`, zero paper-own hypothesis structures). -/
theorem theorem2_explicit_ub (G : GallagerBlockInput)
    {σsq : ℝ} (hσ : 0 < σsq) (hs16 : snrS σsq ≤ 1 / 16) :
    C_dicode σsq ≤
      2 * (snrS σsq) ^ 2 - 4 * Real.sqrt (2 / 3) * (snrS σsq) ^ 3 +
        4 * (snrS σsq) ^ 4 + 96 * Real.sqrt (2 / 3) * (snrS σsq) ^ 5 := by
  unfold C_dicode
  rw [lemma1_part2_unrestricted G (by norm_num) hσ]
  apply csSup_le (show { v : ℝ | ∃ P : StationaryProcess, infoRate (-1) σsq P = v }.Nonempty from
    ⟨infoRate (-1) σsq iudProcess, iudProcess, rfl⟩)
  rintro _ ⟨P, rfl⟩
  exact dicodeInfoRate_explicit_ub G hσ hs16 P

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
