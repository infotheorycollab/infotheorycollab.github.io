import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelNormalizedLoss
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPathPowers

/-! From sufficient MDS log growth to actual pure threshold subtrees. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Reflecting an erasure probability exchanges the two partial-distance laws. -/
def mdsInteriorReflect (z : MdsInterior) : MdsInterior :=
  ⟨1 - z.val, sub_pos.mpr z.property.2, sub_lt_self _ z.property.1⟩

noncomputable def mdsInteriorPath {l n : ℕ} (z : MdsInterior) (w : Fin n → Fin l) : MdsInterior :=
  (List.ofFn w).foldl mdsInteriorStep z

theorem mdsInteriorPath_val {l n : ℕ} (z : MdsInterior) (w : Fin n → Fin l) :
    (mdsInteriorPath z w).val = mdsErasurePath z.val w := by
  unfold mdsInteriorPath mdsErasurePath
  generalize List.ofFn w = v
  induction v generalizing z with
  | nil => rfl
  | cons i v ih => exact ih (mdsInteriorStep z i)

theorem mdsErasurePath_reflect_digits {l n : ℕ} (z : ℝ) (w : Fin n → Fin l) :
    mdsErasurePath (1 - z) (fun j => (w j).rev) = 1 - mdsErasurePath z w := by
  unfold mdsErasurePath
  have hMap : List.ofFn (fun j => (w j).rev) = (List.ofFn w).map (fun i => i.rev) := by
    simpa only [Function.comp_def] using (List.map_ofFn (f := w) (g := fun i : Fin l => i.rev)).symm
  rw [hMap]
  generalize List.ofFn w = v
  induction v generalizing z with
  | nil => rfl
  | cons i v ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← mdsErasureStep_reflect_digit]
    exact ih (mdsErasureStep z i)

private theorem mdsErasureStep_le_linear {l : ℕ} (i : Fin l) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    mdsErasureStep z i ≤ (l : ℝ) * z := by
  have h : kernelErasureTail z l (i.val + 1) ≤ kernelErasureTail z l 1 := by
    apply antitone_nat_of_succ_le (kernelErasureTail_succIndex_le z hz l)
    omega
  exact h.trans (by simpa using kernelErasureTail_le_choose_pow z hz l 1)

/-- Once the log depth exceeds the remaining length plus the requested
    exponent, even the largest possible descendant is below threshold. -/
theorem mdsEndpointLogDepth_all_good {l t : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {f : ℝ}
    (hf : 0 ≤ f) (hStart : (t : ℝ) + f < mdsEndpointLogDepth l z) (v : Fin t → Fin l) :
    mdsErasurePath z.val v < Real.exp (-f * Real.log 2) := by
  let L : ℝ := l
  let C : ℝ := 2 ^ l
  have hl₂ : (2 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hl
  have hL : 0 < L := by linarith only [hl₂]
  have hLog : 0 < Real.log L := Real.log_pos (by linarith only [hl₂])
  have hLog₂ : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hl₂
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hz : z.val ∈ Set.Icc (0 : ℝ) 1 := ⟨z.property.1.le, z.property.2.le⟩
  have hZ : C * z.val < Real.exp (-((t : ℝ) + f) * Real.log L) := by
    change (t : ℝ) + f < -(Real.log (C * z.val) / Real.log L) at hStart
    have h := (lt_div_iff₀ hLog).mp (show (t : ℝ) + f < -Real.log (C * z.val) / Real.log L by
      rwa [neg_div])
    apply (Real.log_lt_log_iff (mul_pos (zero_lt_one.trans_le hC) z.property.1) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    linarith only [h]
  have hScalar := kernelScalarPath_linear_growth (fun i x => mdsErasureStep x i) hL.le hz
    (fun i x hx => mdsErasureStep_unit x hx i) (fun i x hx => mdsErasureStep_le_linear i hx) v
  calc
    _ ≤ L ^ t * z.val := hScalar
    _ ≤ L ^ t * (C * z.val) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz.1 hC) (pow_nonneg hL.le _)
    _ < L ^ t * Real.exp (-((t : ℝ) + f) * Real.log L) := mul_lt_mul_of_pos_left hZ (pow_pos hL _)
    _ = Real.exp (-f * Real.log L) := by
      have hPow : L ^ t = Real.exp ((t : ℝ) * Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log hL]
      rw [hPow, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-f * Real.log 2) := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hLog₂ hf])

/-- A prefix with controlled normalized loss and sufficiently large
    partial-distance product makes its entire suffix subtree Rate-1. -/
theorem mdsInteriorPath_all_good_of_growth {l s t : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {D f : ℝ}
    (hf : 0 ≤ f) (hWarm : D + 2 ≤ mdsEndpointLogDepth l z)
    (w : Fin s → Fin l) (hLoss : normalizedPathLoss mdsBranchWeight (List.ofFn w) ≤ D)
    (hProduct : (t : ℝ) + f < 2 * (mdsGoodProduct w : ℝ)) (v : Fin t → Fin l) :
    mdsErasurePath z.val (kernelJoinWords l s t (w, v)) < Real.exp (-f * Real.log 2) := by
  let y := mdsInteriorPath z w
  have hProd : ((List.ofFn w).map mdsBranchWeight).prod = (mdsGoodProduct w : ℝ) := by
    simp [mdsGoodProduct, mdsBranchWeight, List.map_ofFn, List.prod_ofFn]
  have h := mdsEndpoint_normalizedGrowth hl z w
  dsimp only at h
  rw [hProd] at h
  have h₂ : 2 ≤ mdsEndpointLogDepth l z - normalizedPathLoss mdsBranchWeight (List.ofFn w) := by
    linarith only [hWarm, hLoss]
  have hWeighted : 2 * (mdsGoodProduct w : ℝ) ≤ (mdsGoodProduct w : ℝ) *
      (mdsEndpointLogDepth l z - normalizedPathLoss mdsBranchWeight (List.ofFn w)) := by
    simpa only [mul_comm (2 : ℝ)] using
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (mdsGoodProduct w))
  have hDeep : (t : ℝ) + f < mdsEndpointLogDepth l y := hProduct.trans_le (hWeighted.trans h)
  rw [mdsErasurePath_join, ← mdsInteriorPath_val z w]
  exact mdsEndpointLogDepth_all_good hl y hf hDeep v

/-- The reflected partial-distance product yields the pure Rate-0 case. -/
theorem mdsInteriorPath_all_bad_of_growth {l s t : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {D f : ℝ}
    (hf : 1 ≤ f) (hWarm : D + 2 ≤ mdsEndpointLogDepth l (mdsInteriorReflect z))
    (w : Fin s → Fin l) (hLoss : normalizedPathLoss mdsBranchWeight (List.ofFn (fun j => (w j).rev)) ≤ D)
    (hProduct : (t : ℝ) + 1 < 2 * (mdsBadProduct w : ℝ)) (v : Fin t → Fin l) :
    Real.exp (-f * Real.log 2) ≤ mdsErasurePath z.val (kernelJoinWords l s t (w, v)) := by
  let w' (j : Fin s) := (w j).rev
  let v' (j : Fin t) := (v j).rev
  have hProd : mdsGoodProduct w' = mdsBadProduct w := by
    simp only [mdsGoodProduct, mdsBadProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply, w']
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.val_rev]
    have := (w j).isLt
    omega
  have h := mdsInteriorPath_all_good_of_growth hl (mdsInteriorReflect z) (by norm_num : (0 : ℝ) ≤ 1)
    hWarm w' hLoss (by rwa [hProd]) v'
  rw [mdsErasurePath_join] at h ⊢
  have hw : mdsErasurePath (mdsInteriorReflect z).val w' = 1 - mdsErasurePath z.val w :=
    mdsErasurePath_reflect_digits z.val w
  rw [hw, show mdsErasurePath (1 - mdsErasurePath z.val w) v' = _ from mdsErasurePath_reflect_digits _ v] at h
  have hτ : Real.exp (-f * Real.log 2) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hf (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [neg_mul, one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h, hτ]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
