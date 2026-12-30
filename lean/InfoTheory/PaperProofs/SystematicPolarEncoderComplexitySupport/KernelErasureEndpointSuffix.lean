import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelWordAverages
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The second stage of erasure polarization on a finite kernel word. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem kernelScalarPath_join {l s t : ℕ} (T : Fin l → ℝ → ℝ) (z : ℝ)
    (u : Fin s → Fin l) (v : Fin t → Fin l) :
    kernelScalarPath T z (kernelJoinWords l s t (u, v)) =
      kernelScalarPath T (kernelScalarPath T z u) v := by
  unfold kernelScalarPath
  change (List.ofFn (Fin.append u v)).foldl (fun x i => T i x) z = _
  rw [List.ofFn_fin_append, List.foldl_append]

theorem kernelScalarPath_complement {l n : ℕ} (T : Fin l → ℝ → ℝ) (z : ℝ) (w : Fin n → Fin l) :
    kernelScalarPath (fun i x => 1 - T i (1 - x)) (1 - z) w = 1 - kernelScalarPath T z w := by
  unfold kernelScalarPath
  generalize List.ofFn w = v
  induction v generalizing z with
  | nil => rfl
  | cons i v ih =>
    simp only [List.foldl_cons, sub_sub_cancel]
    exact ih (T i z)

/-- Failure to cross the target threshold requires too few of the designated
    quadratic steps on the suffix. -/
theorem kernelScalarPath_endpoint_suffix {l n : ℕ} (T : Fin l → ℝ → ℝ)
    (b : Fin l) {A z M : ℝ} (hA : 1 ≤ A) (hM : 0 < M)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hStart : (l : ℝ) ^ n * (A * z) ≤ 1 / 2)
    (hT : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, A * T b x ≤ (A * x) ^ 2)
    (hLoss : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ≤ (l : ℝ) * x)
    (hCount : Real.logb 2 M ≤ (n : ℝ) / (2 * l)) (w : Fin n → Fin l)
    (hw : Real.exp (-M * Real.log 2) ≤ kernelScalarPath T z w) : 2 * l * kernelBranchCount b w ≤ n := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from (Nat.zero_le _).trans_lt b.isLt)
  have hGrow := kernelScalarPath_scaled_growth T b (zero_le_one.trans hA) hL hz hT hB hLoss w
  have hB₀ : 0 ≤ (l : ℝ) ^ n * (A * z) := mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hA) hz.1)
  have hSmall := hGrow.trans (pow_le_pow_left₀ hB₀ hStart _)
  have hFinal₀ : 0 ≤ kernelScalarPath T z w := (kernelScalarPath_list_unit T hT hz (List.ofFn w)).1
  have hFinal := hw.trans ((le_mul_of_one_le_left hFinal₀ hA).trans hSmall)
  have hHalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hHalf, ← Real.exp_nat_mul] at hFinal
  have hE := Real.exp_le_exp.mp hFinal
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPow : ((2 ^ kernelBranchCount b w : ℕ) : ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ h₂
    linarith only [hE]
  have hLog := Real.logb_le_logb_of_le (b := 2) (by norm_num : 1 < (2 : ℝ)) (by positivity) hPow
  push_cast at hLog
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hLog
  have hL₀ : (0 : ℝ) < l := zero_lt_one.trans_le hL
  have hR := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * l)).mp (hLog.trans hCount)
  exact_mod_cast (by simpa only [mul_comm] using hR : 2 * (l : ℝ) * (kernelBranchCount b w : ℝ) ≤ n)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
