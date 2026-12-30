import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthLower
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthUpper

/-! The sharp treewidth moment-separation threshold, in the regime `k = ⌊n^{1/2-ε}⌋`,
`b = log₂(n/k²)`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset Filter Real
open scoped Topology

variable {ε : ℝ}

/-- **Theorem (treewidth threshold), part 1.** Given the cited labelled-treewidth count bound,
if `W ≤ b - log₂ b - ω` eventually with `ω → ∞`, then `R(T_W) ≤ S(T_W) → 0`. -/
theorem tw_lower (hB : BasteNoySauBound) (hε : 0 < ε) (hε' : ε < 1/2) (W : ℕ → ℕ)
    (ω : ℕ → ℝ) (hω : Tendsto ω atTop atTop)
    (hW : ∀ᶠ n in atTop, (W n : ℝ) ≤ bSeq ε n - logb 2 (bSeq ε n) - ω n) :
    (∀ n, subspaceRatio (plantedGraphLaw n (kSeq ε n) (kSeq_le hε hε' n)) (nullGraphLaw n)
        (twSpan n (W n)) ≤
      chiSubspace (plantedGraphLaw n (kSeq ε n) (kSeq_le hε hε' n)) (nullGraphLaw n)
        (twSpan n (W n))) ∧
    Tendsto (fun n => chiSubspace (plantedGraphLaw n (kSeq ε n) (kSeq_le hε hε' n))
      (nullGraphLaw n) (twSpan n (W n))) atTop (𝓝 0) := by
  refine ⟨fun n => subspaceRatio_le_chiSubspace _ _, ?_⟩
  apply tw_lower_tendsto hB (kSeq ε) W (kSeq_le hε hε')
  have hb := bSeq_tendsto hε hε'
  have h2ω : Tendsto (fun n => 8 * (2:ℝ) ^ (-ω n)) atTop (𝓝 0) := by
    have : (fun n => (2:ℝ) ^ (-ω n)) = fun n => exp (-(log 2 * ω n)) := by
      funext n; rw [rpow_def_of_pos two_pos]; ring_nf
    have h := tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hω.const_mul_atTop (log_pos one_lt_two)))
    have h' : Tendsto (fun n => (2:ℝ) ^ (-ω n)) atTop (𝓝 0) := by
      rw [this]; exact h
    simpa using h'.const_mul 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2ω
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hW, tendsto_atTop.1 hb 1, tendsto_atTop.1 hω 0, eventually_ge_atTop 1]
      with n hWn hb1 hω0 hn
    set b := bSeq ε n
    set L := logb 2 b
    have hL0 : 0 ≤ L := logb_nonneg one_lt_two hb1
    have hbpos : 0 < b := by linarith
    have hk1 := kSeq_pos hε' hn
    have hk0 : (0:ℝ) < kSeq ε n := by exact_mod_cast hk1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2b := two_rpow_bSeq hε' hn
    have hr : 4 * ((W n : ℝ) + 1) * 2 ^ (W n) * (kSeq ε n : ℝ) ^ 2 / n =
        4 * ((W n : ℝ) + 1) * 2 ^ ((W n : ℝ) - b) := by
      rw [rpow_sub two_pos, h2b, rpow_natCast]; field_simp
    have hexp : (2:ℝ) ^ ((W n : ℝ) - b) ≤ 2 ^ (-L - ω n) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsplit : (2:ℝ) ^ (-L - ω n) = b⁻¹ * 2 ^ (-ω n) := by
      rw [sub_eq_add_neg, rpow_add two_pos, rpow_neg (by norm_num) L,
        rpow_logb (by norm_num) (by norm_num) hbpos]
    have hW1 : (W n : ℝ) + 1 ≤ 2 * b := by linarith
    rw [hr]
    calc 4 * ((W n : ℝ) + 1) * 2 ^ ((W n : ℝ) - b)
        ≤ 4 * (2 * b) * (b⁻¹ * 2 ^ (-ω n)) := by
          rw [← hsplit]; gcongr
      _ = 8 * 2 ^ (-ω n) := by field_simp; ring

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
