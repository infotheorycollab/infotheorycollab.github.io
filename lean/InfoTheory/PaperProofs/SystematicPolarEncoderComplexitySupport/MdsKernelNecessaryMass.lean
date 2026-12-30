import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPrefixMass
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelNecessaryDepth

/-! Necessary growth limits the fraction of pure MDS prefixes. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem mds_kernel_log_product_upper_tail {l s : ℕ} {d : ℝ} {a : ℝ}
    (hl : 2 ≤ l)
    (h : (l : ℝ) ^ (s * mdsKernelExponent l + d) ≤ a) :
    d ≤ |Real.logb (l : ℝ) a - s * mdsKernelExponent l| := by
  have hL : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hLog := Real.logb_le_logb_of_le hL (Real.rpow_pos_of_pos (zero_lt_one.trans hL) _) h
  rw [Real.logb_rpow (zero_lt_one.trans hL) (ne_of_gt hL)] at hLog
  exact (show d ≤ Real.logb (l : ℝ) a - s * mdsKernelExponent l by linarith only [hLog]).trans (le_abs_self _)

/-- At any depth whose necessary good product is beyond the mean by `d`,
    the actual pure Rate-1 prefix fraction is no larger than the variance tail. -/
theorem mdsKernel_pureGood_mass_le {l s t : ℕ} (hl : 2 ≤ l) {z f d : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hf : 1 ≤ f) (hd : 0 < d)
    (hDepth : (l : ℝ) ^ (s * mdsKernelExponent l + d) * (-Real.log z) ≤
      (t : ℝ) * Real.log (l : ℝ) + f * Real.log 2 - Real.log 2) :
    kernelPureFraction (mdsThresholdSet (l := l) (m := s + t) z f) (Nat.le_add_right s t) ≤
      (s : ℝ) * mdsDigitVariance l / d ^ 2 := by
  refine (kernelWordFraction_mono ?_).trans (mdsGoodProduct_log_deviation (n := s) hl hd)
  intro w hw
  let i : Fin l := ⟨0, by omega⟩
  have h := (kernelPurePrefix_iff_suffix (mdsThresholdSet z f) w).mp hw (fun _ : Fin t => i)
  rw [mdsThresholdSet, mdsErasurePath_join] at h
  have hProduct := mdsRateOne_necessary_log_product hz hf w i rfl h
  have hPow := le_of_lt ((mul_lt_mul_iff_left₀ (neg_pos.mpr (Real.log_neg hz.1 hz.2))).mp (hDepth.trans_lt hProduct))
  exact mds_kernel_log_product_upper_tail hl hPow

/-- The same argument for the all-last completion bounds the actual pure
    Rate-0 prefix fraction without assumptions on the decoder. -/
theorem mdsKernel_pureBad_mass_le {l s t : ℕ} (hl : 2 ≤ l) {z f d : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hf : 0 < f) (hd : 0 < d)
    (hDepth : (l : ℝ) ^ (s * mdsKernelExponent l + d) * (-Real.log (1 - z)) ≤
      (t : ℝ) * Real.log (l : ℝ) - Real.log f - Real.log (Real.log 2)) :
    kernelPureFraction (fun w : KernelWord l (s + t) => ¬mdsThresholdSet z f w) (Nat.le_add_right s t) ≤
      (s : ℝ) * mdsReflectedDigitVariance l / d ^ 2 := by
  refine (kernelWordFraction_mono ?_).trans (mdsBadProduct_log_deviation (n := s) hl hd)
  intro w hw
  let i : Fin l := ⟨l - 1, by omega⟩
  have hi : i.val + 1 = l := by dsimp [i]; omega
  have h := (kernelPurePrefix_iff_suffix (fun w => ¬mdsThresholdSet z f w) w).mp hw (fun _ : Fin t => i)
  rw [mdsThresholdSet, not_lt, mdsErasurePath_join] at h
  have hProduct := mdsRateZero_necessary_log_product hz hf w i hi h
  have hlog : 0 < -Real.log (1 - z) := neg_pos.mpr (Real.log_neg (sub_pos.mpr hz.2) (sub_lt_self _ hz.1))
  have hPow := (mul_le_mul_iff_left₀ hlog).mp (hDepth.trans hProduct)
  exact mds_kernel_log_product_upper_tail hl hPow

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
