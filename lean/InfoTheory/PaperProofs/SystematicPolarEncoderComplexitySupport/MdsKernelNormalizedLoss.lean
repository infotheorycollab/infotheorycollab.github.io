import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelWordAverages
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelLogGrowth

/-! A uniform bound on the rescaled path losses for MDS kernels. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem mdsNormalizedLoss_nonneg {l : ℕ} (v : List (Fin l)) :
    0 ≤ normalizedPathLoss mdsBranchWeight v := by
  induction v with
  | nil => simp [normalizedPathLoss]
  | cons i v ih =>
    have ha := zero_le_one.trans (mdsBranchWeight_ge_one i)
    simp only [normalizedPathLoss]
    positivity

/-- Across uniform suffixes, the rescaled cumulative loss exceeds
    $2\ell/\eta$ with probability at most η at every tested length. -/
theorem mdsNormalizedLoss_small_fraction {l n : ℕ} (hl : 2 ≤ l) {η : ℝ} (hη : 0 < η) :
    kernelWordFraction (fun w : Fin n → Fin l =>
      (2 * (l : ℝ)) / η ≤ normalizedPathLoss mdsBranchWeight (List.ofFn w)) ≤ η := by
  classical
  let L : ℝ := l
  let c := ∑ i : Fin l, (mdsBranchWeight i)⁻¹
  let q := c / L
  let i₁ : Fin l := ⟨1, hl⟩
  have hl₀ : 0 < l := by omega
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast hl₀
  letI : Nonempty (Fin l) := ⟨i₁⟩
  have hc : c ≤ L - 1 / 2 := by
    have hPoint (i : Fin l) : (mdsBranchWeight i)⁻¹ ≤ (1 : ℝ) - if i = i₁ then 1 / 2 else 0 := by
      by_cases hi : i = i₁
      · subst i
        norm_num [i₁, mdsBranchWeight]
      · rw [ite_eq_right hi, sub_zero, ← one_div]
        exact (div_le_iff₀ (zero_lt_one.trans_le (mdsBranchWeight_ge_one i))).mpr
          (by simpa using mdsBranchWeight_ge_one i)
    calc
      _ ≤ ∑ i : Fin l, ((1 : ℝ) - if i = i₁ then 1 / 2 else 0) := Finset.sum_le_sum fun i _ => hPoint i
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq', L]
  have hq : q < 1 := (div_lt_iff₀ hL).mpr (by linarith only [hc])
  have hDen : 0 < 1 - q := sub_pos.mpr hq
  have hRecip : 1 / (1 - q) ≤ 2 * L := by
    apply (div_le_iff₀ hDen).mpr
    have h : q * L = c := div_mul_cancel₀ _ hL.ne'
    nlinarith only [h, hc]
  have hMean := normalizedPath_expected_loss_le mdsBranchWeight mdsBranchWeight_ge_one n
    (by simpa only [Fintype.card_fin] using hq)
  simp only [Fintype.card_fin] at hMean
  let g (w : Fin n → Fin l) := normalizedPathLoss mdsBranchWeight (List.ofFn w)
  have hSum : (∑ w, g w) / L ^ n ≤ 2 * L := by
    apply (div_le_iff₀ (pow_pos hL _)).mpr
    have h : (∑ w, g w) ≤ L ^ n / (1 - q) := hMean
    rw [div_eq_mul_one_div] at h
    exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hRecip (pow_nonneg hL.le n))
  have hMarkov := kernelWordFraction_markov hl₀ (fun w => (2 * L) / η ≤ g w) g
    (show 0 < (2 * L) / η by positivity) (fun w => mdsNormalizedLoss_nonneg (List.ofFn w)) (fun _ hw => hw)
  refine hMarkov.trans ((div_le_div_of_nonneg_right hSum (by positivity)).trans_eq ?_)
  field_simp [hη.ne', hL.ne']

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
