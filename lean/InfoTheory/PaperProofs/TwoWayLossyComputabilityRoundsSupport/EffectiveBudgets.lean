import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateRelaxation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveAffineInput

/-! # Effective distortion budgets and their repair error -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

namespace RationalTwoWayInput

/-- The calculated relaxation is unused when both original targets are positive. -/
def relaxationStep (I : RationalTwoWayInput) : ℚ :=
  if rationalHardZeroCount I.D = 0 then 1 else
    zeroFaceRelaxation (I.k * I.l : ℕ) I.pmin I.dmin I.relaxationCap I.tolerance
      (rationalHardZeroCount I.D)

/-- The positive distortion budgets submitted to the dual algorithm. -/
def interiorBudget (I : RationalTwoWayInput) : ℚ × ℚ :=
  rationalRelaxDistortion I.D I.relaxationStep

theorem relaxationStep_pos (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) : 0 < I.relaxationStep := by
  unfold relaxationStep
  split_ifs with h
  · norm_num
  · have hK : (1 : ℚ) ≤ ((I.k * I.l : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hk hl
    exact zeroFaceRelaxation_pos hK I.pmin_pos I.dmin_pos (I.relaxationCap_pos hD) hγ
      (Nat.pos_of_ne_zero h)

theorem interiorBudget_pos (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) :
    0 < I.interiorBudget.1 ∧ 0 < I.interiorBudget.2 :=
  rationalRelaxDistortion_pos hD (I.relaxationStep_pos hk hl hD hγ)

theorem interiorBudget_eq (I : RationalTwoWayInput) (h1 : 0 < I.D.1) (h2 : 0 < I.D.2) :
    I.interiorBudget = I.D := by
  simp [interiorBudget, rationalRelaxDistortion, h1.ne', h2.ne']

theorem interiorBudget_min_eq_step (I : RationalTwoWayInput) (hJ : 0 < rationalHardZeroCount I.D) :
    min I.interiorBudget.1 I.interiorBudget.2 = I.relaxationStep := by
  have ht : I.relaxationStep ≤ I.relaxationCap := by
    rw [relaxationStep, if_neg hJ.ne']
    exact zeroFaceRelaxation_le
  by_cases h1 : I.D.1 = 0 <;> by_cases h2 : I.D.2 = 0
  · simp [interiorBudget, rationalRelaxDistortion, h1, h2]
  · have h := (by simpa [relaxationCap, h1, h2] using ht : I.relaxationStep ≤ I.D.2)
    simp [interiorBudget, rationalRelaxDistortion, h1, h2, min_eq_left h]
  · have h := (by simpa [relaxationCap, h1] using ht : I.relaxationStep ≤ I.D.1)
    simp [interiorBudget, rationalRelaxDistortion, h1, h2, min_eq_right h]
  · have : rationalHardZeroCount I.D = 0 := by simp [rationalHardZeroCount, h1, h2]
    omega

theorem interiorBudget_ratio (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hJ : 0 < rationalHardZeroCount I.D) :
    let K : ℚ := (I.k * I.l : ℕ)
    I.Dmax / min I.interiorBudget.1 I.interiorBudget.2 ≤
      I.Dmax / I.relaxationCap + (I.Dmax / I.dmin) *
        ((rationalHardZeroCount I.D : ℚ) * K ^ 2 / I.pmin) *
        (4 * zeroFaceRepairFactor K / I.tolerance) ^ 4 := by
  dsimp only
  rw [I.interiorBudget_min_eq_step hJ, relaxationStep, if_neg hJ.ne']
  have hK : (1 : ℚ) ≤ ((I.k * I.l : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hk hl
  exact zeroFaceRelaxation_ratio hK I.pmin_pos I.dmin_pos (I.relaxationCap_pos hD) hγ hJ I.Dmax_nonneg

theorem interiorBudget_value_error (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hdiag₁ : ∀ x, I.d₁ x x = 0) (hdiag₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    |rSumStar P d₁ d₂ ((I.interiorBudget.1 : ℝ), (I.interiorBudget.2 : ℝ)) -
      rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) / 4 := by
  dsimp only
  let P := probDistOfRationals I.p hP0 hP1
  let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
  let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
  have hk : 0 < I.k := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin I.k))
  have hl : 0 < I.l := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin I.l))
  have hK : (1 : ℚ) ≤ ((I.k * I.l : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hk hl
  by_cases hJ : rationalHardZeroCount I.D = 0
  · have h1 : 0 < I.D.1 := by
      refine lt_of_le_of_ne hD.1 ?_
      intro h
      simp [rationalHardZeroCount, ← h] at hJ
    have h2 : 0 < I.D.2 := by
      refine lt_of_le_of_ne hD.2 ?_
      intro h
      simp [rationalHardZeroCount, ← h] at hJ
    rw [I.interiorBudget_eq h1 h2, sub_self, abs_zero]
    exact div_nonneg (Rat.cast_nonneg.mpr hγ.le) (by norm_num)
  · have hJpos : 0 < rationalHardZeroCount I.D := Nat.pos_of_ne_zero hJ
    obtain ⟨hlo, hhi⟩ := unrestrictedRate_zeroFace_relaxation P d₁ d₂
      (fun x x' => Rat.cast_nonneg.mpr (hd₁ x x')) (fun y y' => Rat.cast_nonneg.mpr (hd₂ y y'))
      (fun x => by simp [d₁, hdiag₁ x]) (fun y => by simp [d₂, hdiag₂ y])
      hD (I.relaxationStep_pos hk hl hD hγ)
      (Rat.cast_pos.mpr I.pmin_pos) (Rat.cast_pos.mpr I.dmin_pos)
      (fun x y h => Rat.cast_le.mpr (I.pmin_le x y (Rat.cast_pos.mp h)))
      (fun x x' h hpos => Rat.cast_le.mpr (I.dmin_le₁ x x' h (Rat.cast_pos.mp hpos)))
      (fun y y' h hpos => Rat.cast_le.mpr (I.dmin_le₂ y y' h (Rat.cast_pos.mp hpos)))
    have hψ := zeroFaceRelaxation_repair hK I.pmin_pos I.dmin_pos (I.relaxationCap_pos hD) hγ hγ1 hJpos
    have hψ' : psiRepair ((Fintype.card (Fin I.k) : ℝ) * (Fintype.card (Fin I.l) : ℝ))
        (I.pmin : ℝ) (I.dmin : ℝ) ((rationalHardZeroCount I.D : ℝ) * (I.relaxationStep : ℝ)) ≤
        (I.tolerance : ℝ) / 4 := by
      simpa only [relaxationStep, if_neg hJ, Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Fintype.card_fin] using hψ
    unfold interiorBudget
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.trans hψ'

end RationalTwoWayInput

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
