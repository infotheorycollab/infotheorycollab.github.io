import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelLogGrowth
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePotential

/-! Exact mean and uniform Lyapunov contraction for MDS erasure steps. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem mdsErasureStep_sum (l : ℕ) (x : ℝ) : (∑ i : Fin l, mdsErasureStep x i) = (l : ℝ) * x := by
  simp only [mdsErasureStep]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => kernelErasureTail x l (i + 1)) l]
  exact kernelErasureTail_sum x l

private theorem mdsErasureStep_zero {l : ℕ} (i : Fin l) : mdsErasureStep 0 i = 0 := by
  have h := kernelErasureTail_le_choose_pow 0 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) l (i.val + 1)
  have hs : mdsErasureStep 0 i ≤ 0 := by simpa [mdsErasureStep] using h
  exact le_antisymm hs (mdsErasureStep_unit 0 (by norm_num) i).1

private theorem mdsErasureStep_one {l : ℕ} (i : Fin l) : mdsErasureStep 1 i = 1 := by
  have h := mdsErasureStep_reflect_digit (1 : ℝ) i
  rw [sub_self, mdsErasureStep_zero] at h
  linarith only [h]

/-- The scalar MDS recursion has the same size-dependent strict drift,
    supplied by the all-erased final branch. -/
theorem mdsKernelPotential_mean_bound {l : ℕ} (hl : 2 ≤ l) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin l, sqrtEntropyPotential (mdsErasureStep x i)) ≤
      (l : ℝ) * kernelContractionFactor l * sqrtEntropyPotential x := by
  by_cases h₀ : x = 0
  · subst x
    simp [mdsErasureStep_zero, sqrtEntropyPotential]
  · by_cases h₁ : x = 1
    · subst x
      simp [mdsErasureStep_one, sqrtEntropyPotential]
    · have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h₀), lt_of_le_of_ne hx.2 h₁⟩
      have hl₀ : 0 < l := by omega
      have hL : (0 : ℝ) < l := by exact_mod_cast hl₀
      let i₀ : Fin l := ⟨l - 1, by omega⟩
      have hLast : mdsErasureStep x i₀ = x ^ l := by
        rw [mdsErasureStep, show i₀.val + 1 = l by dsimp [i₀]; omega, kernelErasureTail_all x hx]
      have hRatio := kernelErasure_uniform_contraction_from_power hl hl le_rfl hx' (mdsErasureStep x)
        (mdsErasureStep_unit x hx) (mdsErasureStep_sum l x) i₀ hLast
      have hTerm (i : Fin l) :
          Real.sqrt (mdsErasureStep x i * (1 - mdsErasureStep x i) / (x * (1 - x))) =
            sqrtEntropyPotential (mdsErasureStep x i) / sqrtEntropyPotential x := by
        have hTi := mdsErasureStep_unit x hx i
        unfold sqrtEntropyPotential
        rw [Real.sqrt_div (mul_nonneg hTi.1 (sub_nonneg.mpr hTi.2))]
      have hSqrt : 0 < sqrtEntropyPotential x := Real.sqrt_pos.mpr (mul_pos hx'.1 (sub_pos.mpr hx'.2))
      simp_rw [hTerm] at hRatio
      rw [← Finset.sum_div, div_div] at hRatio
      have h := (div_le_iff₀ (mul_pos hSqrt hL)).mp hRatio
      dsimp [kernelContractionFactor]
      convert h using 1 <;> ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
