import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePath
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.NormalizedPolarGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds

/-! The normalized path occupation estimate for an MDS kernel. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev MdsInterior := {z : ℝ // z ∈ Set.Ioo (0 : ℝ) 1}

noncomputable def mdsInteriorStep {l : ℕ} (z : MdsInterior) (i : Fin l) : MdsInterior :=
  ⟨mdsErasureStep z.val i, mdsErasureStep_interior z.val z.property i⟩

noncomputable def mdsEndpointLogDepth (l : ℕ) (z : MdsInterior) : ℝ :=
  -Real.logb (l : ℝ) (2 ^ l * z.val)

def mdsBranchWeight {l : ℕ} (i : Fin l) : ℝ := (i.val : ℝ) + 1

theorem mdsBranchWeight_ge_one {l : ℕ} (i : Fin l) : 1 ≤ mdsBranchWeight i := by
  unfold mdsBranchWeight
  linarith only [Nat.cast_nonneg (α := ℝ) i.val]

private theorem mdsErasureStep_first_le_linear {l : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin l) (hi : i.val = 0) : mdsErasureStep z i ≤ (l : ℝ) * z := by
  rw [mdsErasureStep, hi, zero_add]
  simpa using kernelErasureTail_le_choose_pow z hz l 1

/-- On the first branch the log depth can lose at most one unit. On every
    later branch its multiplier is the exact MDS partial distance. -/
theorem mdsEndpointLogDepth_step {l : ℕ} (hl : 2 ≤ l) (z : MdsInterior) (i : Fin l) :
    mdsBranchWeight i * mdsEndpointLogDepth l z - 1 ≤ mdsEndpointLogDepth l (mdsInteriorStep z i) := by
  let C : ℝ := 2 ^ l
  have hC : 0 < C := by positivity
  have hC₁ : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hlR : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hz : z.val ∈ Set.Icc (0 : ℝ) 1 := ⟨z.property.1.le, z.property.2.le⟩
  have hAfter : 0 < C * mdsErasureStep z.val i := mul_pos hC (mdsInteriorStep z i).property.1
  change mdsBranchWeight i * -Real.logb (l : ℝ) (C * z.val) - 1 ≤
    -Real.logb (l : ℝ) (C * mdsErasureStep z.val i)
  by_cases hi : i.val = 0
  · have he : C * mdsErasureStep z.val i ≤ (l : ℝ) * (C * z.val) := by
      have h := mul_le_mul_of_nonneg_left (mdsErasureStep_first_le_linear z.val hz i hi) hC.le
      convert h using 1 <;> ring
    have h := Real.logb_le_logb_of_le hlR hAfter he
    rw [Real.logb_mul (zero_lt_one.trans hlR).ne' (mul_pos hC z.property.1).ne', Real.logb_self_eq_one hlR] at h
    simp only [mdsBranchWeight, hi, Nat.cast_zero, zero_add, one_mul]
    linarith only [h]
  · let a := i.val + 1
    have hd : 2 ≤ a := by dsimp [a]; omega
    have hT : mdsErasureStep z.val i ≤ C * z.val ^ a := by
      have hChoose : (l.choose a : ℝ) ≤ C := by
        dsimp only [C]
        exact_mod_cast (Nat.choose_le_two_pow l a)
      exact (kernelErasureTail_le_choose_pow z.val hz l a).trans
        (mul_le_mul_of_nonneg_right hChoose (pow_nonneg hz.1 _))
    have hScale : C * mdsErasureStep z.val i ≤ (C * z.val) ^ a := by
      rw [mul_pow]
      have hCSquared : C * C ≤ C ^ a := by
        rw [← pow_two]
        exact pow_le_pow_right₀ hC₁ hd
      have h := mul_le_mul_of_nonneg_right hCSquared (pow_nonneg hz.1 a)
      exact (mul_le_mul_of_nonneg_left hT hC.le).trans (by simpa only [mul_assoc] using h)
    have h := Real.logb_le_logb_of_le hlR hAfter hScale
    rw [Real.logb_pow] at h
    have hWeight : mdsBranchWeight i = (a : ℝ) := by simp [mdsBranchWeight, a]
    rw [hWeight]
    linarith only [h]

/-- The exact product of partial distances controls log growth after
    subtracting the finite normalized cost of unfavorable steps. -/
theorem mdsEndpoint_normalizedGrowth {l n : ℕ} (hl : 2 ≤ l) (z : MdsInterior) (w : Fin n → Fin l) :
    let v := List.ofFn w
    let y := v.foldl mdsInteriorStep z
    (v.map mdsBranchWeight).prod * (mdsEndpointLogDepth l z - normalizedPathLoss mdsBranchWeight v) ≤
      mdsEndpointLogDepth l y := by
  simpa only [one_mul] using normalizedPath_amplification mdsBranchWeight mdsBranchWeight_ge_one
    mdsInteriorStep (mdsEndpointLogDepth l) 1 zero_le_one (mdsEndpointLogDepth_step hl) z (List.ofFn w)

/-- The reflected channel uses the same order of partial distances on the
    reversed kernel digits. -/
theorem mdsErasureStep_reflect_digit {l : ℕ} (z : ℝ) (i : Fin l) :
    1 - mdsErasureStep z i = mdsErasureStep (1 - z) i.rev := by
  rw [mdsErasureStep_complement, mdsErasureStep]
  congr 1
  simp only [Fin.val_rev]
  have := i.isLt
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
