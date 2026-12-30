import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePolarizingBranch
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.EntropyContraction

/-! The scalar Lyapunov drift over the entire closed erasure interval. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def kernelContractionFactor (l : ℕ) : ℝ := 1 - 1 / (128 * (l : ℝ) ^ 3)

theorem kernelContractionFactor_unit {l : ℕ} (hl : 2 ≤ l) : kernelContractionFactor l ∈ Set.Ioo (0 : ℝ) 1 := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 1 < 128 * (l : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
    linarith only [h]
  have hd : 0 < 128 * (l : ℝ) ^ 3 := zero_lt_one.trans hp
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hd).mpr (by simpa using hp)), sub_lt_self _ (one_div_pos.mpr hd)⟩

/-- The conserved mean handles the two absorbing endpoints. At interior
    rates the uniform Lyapunov ratio gives the same contraction factor. -/
theorem kernelErasurePotential_mean_bound {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i, sqrtEntropyPotential (kernelSyntheticErasure G x i)) ≤
      (l : ℝ) * kernelContractionFactor l * sqrtEntropyPotential x := by
  by_cases h₀ : x = 0
  · subst x
    have hSum : (∑ i, kernelSyntheticErasure G 0 i) = 0 := by
      simpa using kernelSyntheticErasure_sum G hG 0
    have hZero (i : Fin l) : kernelSyntheticErasure G 0 i = 0 := by
      have h := Finset.single_le_sum (fun j _ => (kernelSyntheticErasure_unit G hx j).1)
        (Finset.mem_univ i)
      rw [hSum] at h
      exact le_antisymm h (kernelSyntheticErasure_unit G hx i).1
    simp [hZero, sqrtEntropyPotential]
  · by_cases h₁ : x = 1
    · subst x
      have hSum : (∑ i : Fin l, (1 - kernelSyntheticErasure G 1 i)) = 0 := by
        rw [Finset.sum_sub_distrib, kernelSyntheticErasure_sum G hG 1]
        simp
      have hOne (i : Fin l) : kernelSyntheticErasure G 1 i = 1 := by
        have h := Finset.single_le_sum (fun j _ => sub_nonneg.mpr (kernelSyntheticErasure_unit G hx j).2)
          (Finset.mem_univ i)
        rw [hSum] at h
        exact le_antisymm (kernelSyntheticErasure_unit G hx i).2 (by linarith only [h])
      simp [hOne, sqrtEntropyPotential]
    · have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h₀), lt_of_le_of_ne hx.2 h₁⟩
      have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have hu : 0 < x * (1 - x) := mul_pos hx'.1 (sub_pos.mpr hx'.2)
      obtain ⟨i, d, hd, hdl, hPow⟩ := kernelErasurePolarizing_has_power_branch G hG hNo
      have hRatio := kernelErasure_uniform_contraction_from_power hl hd hdl hx' (kernelSyntheticErasure G x)
        (kernelSyntheticErasure_unit G hx) (kernelSyntheticErasure_sum G hG x) i (hPow x)
      have hTerm (i : Fin l) :
          Real.sqrt (kernelSyntheticErasure G x i * (1 - kernelSyntheticErasure G x i) / (x * (1 - x))) =
            sqrtEntropyPotential (kernelSyntheticErasure G x i) / sqrtEntropyPotential x := by
        have hTi := kernelSyntheticErasure_unit G hx i
        unfold sqrtEntropyPotential
        rw [Real.sqrt_div (mul_nonneg hTi.1 (sub_nonneg.mpr hTi.2))]
      have hSqrt : 0 < sqrtEntropyPotential x := Real.sqrt_pos.mpr hu
      simp_rw [hTerm] at hRatio
      rw [← Finset.sum_div, div_div] at hRatio
      have h := (div_le_iff₀ (mul_pos hSqrt hL)).mp hRatio
      dsimp [kernelContractionFactor]
      convert h using 1 <;> ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
