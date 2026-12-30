import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPathPowers

/-! The necessary MDS path growth from the two extremal descendants. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem exp_neg_log_two_le_half {f : ℝ} (hf : 1 ≤ f) : Real.exp (-f * Real.log 2) ≤ 1 / 2 := by
  calc
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hf (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))])
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private theorem neg_log_one_sub_le_twice {x : ℝ} (hx : 0 ≤ x) (hHalf : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h₀ : 0 < 1 - x := by linarith only [hHalf]
  have h := Real.one_sub_inv_le_log_of_pos h₀
  have hInv : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h₀.ne']; ring
  have hDiv : x / (1 - x) ≤ 2 * x := by
    apply (div_le_iff₀ h₀).mpr
    nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith only [hHalf])]
  rw [hInv] at h
  linarith only [h, hDiv]

/-- The pure Rate-1 case forces the product of partial distances to pay
    for the length of the all-first-branch suffix and the target threshold. -/
theorem mdsRateOne_necessary_log_product {l s t : ℕ} {z f : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hf : 1 ≤ f) (w : Fin s → Fin l) (i : Fin l) (hi : i.val = 0)
    (hGood : mdsErasurePath (mdsErasurePath z w) (fun _ : Fin t => i) < Real.exp (-f * Real.log 2)) :
    (t : ℝ) * Real.log (l : ℝ) + f * Real.log 2 - Real.log 2 <
      (mdsGoodProduct w : ℝ) * (-Real.log z) := by
  let x := mdsErasurePath z w
  let q := l ^ t
  let τ := Real.exp (-f * Real.log 2)
  have hx := mdsErasurePath_interior z hz w
  have hl : 0 < l := (Nat.zero_le _).trans_lt i.isLt
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (pow_pos hl t)
  have hτ : 0 < τ := Real.exp_pos _
  have hτHalf : τ ≤ 1 / 2 := exp_neg_log_two_le_half hf
  have hFirst := mdsErasurePath_first_suffix i hi x ⟨hx.1.le, hx.2.le⟩ (n := t)
  change mdsErasurePath x (fun _ : Fin t => i) < τ at hGood
  change 1 - mdsErasurePath x (fun _ : Fin t => i) = (1 - x) ^ q at hFirst
  have hAlmost : 1 - τ < (1 - x) ^ q := by
    linarith only [hGood, hFirst]
  have hLog := Real.log_lt_log (by linarith only [hτHalf] : 0 < 1 - τ) hAlmost
  rw [Real.log_pow] at hLog
  have hLinx := Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2)
  have hScaled := mul_le_mul_of_nonneg_left hLinx (Nat.cast_nonneg (α := ℝ) q)
  have hUpper : (q : ℝ) * x < 2 * τ := by
    linarith only [hLog, hScaled, neg_log_one_sub_le_twice hτ.le hτHalf]
  have hRoot := (mdsErasurePath_endpoint_lower z ⟨hz.1.le, hz.2.le⟩ w).1
  have h := (mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg (α := ℝ) q)).trans_lt hUpper
  have hLog' := Real.log_lt_log (mul_pos hq₀ (pow_pos hz.1 _)) h
  rw [Real.log_mul hq₀.ne' (pow_ne_zero _ hz.1.ne'), Real.log_pow,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hτ.ne'] at hLog'
  dsimp only [q, τ] at hLog'
  rw [Nat.cast_pow, Real.log_pow, Real.log_exp] at hLog'
  linarith only [hLog']

/-- The pure Rate-0 case imposes the reflected necessary growth, derived
    from its all-last-branch suffix. -/
theorem mdsRateZero_necessary_log_product {l s t : ℕ} {z f : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hf : 0 < f) (w : Fin s → Fin l) (i : Fin l) (hi : i.val + 1 = l)
    (hBad : Real.exp (-f * Real.log 2) ≤ mdsErasurePath (mdsErasurePath z w) (fun _ : Fin t => i)) :
    (t : ℝ) * Real.log (l : ℝ) - Real.log f - Real.log (Real.log 2) ≤
      (mdsBadProduct w : ℝ) * (-Real.log (1 - z)) := by
  let x := mdsErasurePath z w
  let q := l ^ t
  have hx := mdsErasurePath_interior z hz w
  have hl : 0 < l := (Nat.zero_le _).trans_lt i.isLt
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (pow_pos hl t)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLast := mdsErasurePath_last_suffix i hi x ⟨hx.1.le, hx.2.le⟩ (n := t)
  change Real.exp (-f * Real.log 2) ≤ mdsErasurePath x (fun _ : Fin t => i) at hBad
  rw [hLast] at hBad
  have h := Real.log_le_log (Real.exp_pos _) hBad
  rw [Real.log_exp, Real.log_pow] at h
  have hX := Real.log_le_sub_one_of_pos hx.1
  have hLin := mul_le_mul_of_nonneg_left hX hq.le
  have hDef : 1 - x ≤ (f * Real.log 2) / (q : ℝ) := by
    apply (le_div_iff₀ hq).mpr
    linarith only [h, hLin, mul_comm (1 - x) (q : ℝ)]
  have hRoot := (mdsErasurePath_endpoint_lower z ⟨hz.1.le, hz.2.le⟩ w).2
  have hLog := Real.log_le_log (pow_pos (sub_pos.mpr hz.2) _) (hRoot.trans hDef)
  rw [Real.log_pow, Real.log_div (mul_ne_zero hf.ne' h₂.ne') hq.ne', Real.log_mul hf.ne' h₂.ne'] at hLog
  dsimp only [q] at hLog
  rw [Nat.cast_pow, Real.log_pow] at hLog
  linarith only [hLog]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
