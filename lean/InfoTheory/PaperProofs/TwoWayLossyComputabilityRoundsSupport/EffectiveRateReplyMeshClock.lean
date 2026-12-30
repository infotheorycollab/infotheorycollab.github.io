import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateScale
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The printed positive-target and zero-face parameters bound the integer mesh scale -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyMeshClock

open RationalTwoWayInput

private noncomputable def scaleValue (C M : ℝ) (K : ℕ) (G R : ℝ) : ℝ :=
  2 + 16 * M * (1 + R) * G + C * ((8 * K) * G * (M * (1 + 2 * R) + 8)) ^ 43 + 1

private noncomputable def scalePolynomial {σ : Type} (C M : ℝ) (K : ℕ)
    (G R : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  2 + 16 * MvPolynomial.C M * (1 + R) * G +
    MvPolynomial.C C * (MvPolynomial.C ((8 * K : ℕ) : ℝ) * G *
      (MvPolynomial.C M * (1 + 2 * R) + 8)) ^ 43 + 1

private theorem scalePolynomial_eval {σ : Type} (C M : ℝ) (K : ℕ)
    (x : σ → ℝ) (G R : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (scalePolynomial C M K G R) =
      scaleValue C M K (MvPolynomial.eval x G) (MvPolynomial.eval x R) := by
  simp [scalePolynomial, scaleValue]

private theorem scale_majorant {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : RationalTwoWayInput), I.k = k → I.l = l →
      0 ≤ I.D → 0 < I.tolerance → I.tolerance ≤ 1 → ∀ R : ℝ,
      (I.Dmax : ℝ) / min (I.interiorBudget.1 : ℝ) (I.interiorBudget.2 : ℝ) ≤ R →
      ∃ S : ℕ, I.GridMeshBound S ∧ (S : ℝ) ≤
        scaleValue C (rationalDualCutoff k l : ℝ) (k * l) (I.tolerance : ℝ)⁻¹ R := by
  obtain ⟨C, hC, supplied⟩ := fixedAlphabet_gridMeshBound hk hl hd
  refine ⟨C, hC, ?_⟩
  intro I hkI hlI hD hγ hγ1 R hR
  let r := (I.Dmax : ℝ) / min (I.interiorBudget.1 : ℝ) (I.interiorBudget.2 : ℝ)
  let M := (I.penaltyCutoff : ℝ)
  let G := (I.tolerance : ℝ)⁻¹
  let K := k * l
  let Q := 2 + 16 * M * (1 + r) / (I.tolerance : ℝ)
  let P := C * ((M * (1 + 2 * r) + 8) / (I.envelopeTolerance : ℝ)) ^ 43
  have hm : M = (rationalDualCutoff k l : ℝ) := by simp [M, penaltyCutoff, hkI, hlI]
  have hm0 : 0 ≤ M := by
    rw [hm]
    exact Rat.cast_nonneg.mpr (zero_le_one.trans (le_max_left _ _))
  have hγR : (0 : ℝ) < I.tolerance := Rat.cast_pos.mpr hγ
  have hG : 0 ≤ G := inv_nonneg.mpr hγR.le
  have h₁ : 0 < I.k := hkI.symm ▸ hk
  have h₂ : 0 < I.l := hlI.symm ▸ hl
  obtain ⟨hi₁, hi₂⟩ := I.interiorBudget_pos h₁ h₂ hD hγ
  have hr0 : 0 ≤ r := div_nonneg (Rat.cast_nonneg.mpr I.Dmax_nonneg)
    (le_of_lt (lt_min (Rat.cast_pos.mpr hi₁) (Rat.cast_pos.mpr hi₂)))
  have hR0 : 0 ≤ R := hr0.trans hR
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.mul_pos hk hl
  have hE : (I.envelopeTolerance : ℝ) = (I.tolerance : ℝ) / (8 * K) := by
    simp [envelopeTolerance, hkI, hlI, K]
  have hQ : Q ≤ 2 + 16 * M * (1 + R) * G := by
    change 2 + 16 * M * (1 + r) / (I.tolerance : ℝ) ≤ _
    rw [div_eq_mul_inv]
    gcongr
  have base : (M * (1 + 2 * r) + 8) / (I.envelopeTolerance : ℝ) =
      (8 * K) * G * (M * (1 + 2 * r) + 8) := by
    rw [hE]
    dsimp only [G]
    field_simp [hγR.ne', hK.ne'] <;> ring
  have hP : P ≤ C * ((8 * K) * G * (M * (1 + 2 * R) + 8)) ^ 43 := by
    unfold P
    rw [base]
    gcongr
  have hQP : 0 ≤ Q + P := by
    unfold Q P
    rw [base, div_eq_mul_inv]
    positivity
  refine ⟨Nat.ceil (Q + P), supplied I hkI hlI hD hγ hγ1, ?_⟩
  have hCeil := (Nat.ceil_lt_add_one hQP).le
  unfold scaleValue
  rw [← hm]
  exact hCeil.trans (add_le_add (add_le_add hQ hP) le_rfl)

/-- In the positive-target case the scale depends only on inverse tolerance
and maximum distortion divided by the smaller original target. -/
theorem positiveScale {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ p : MvPolynomial (Fin 2) ℝ, ∀ (I : RationalTwoWayInput), I.k = k → I.l = l →
      0 < I.D.1 → 0 < I.D.2 → 0 < I.tolerance → I.tolerance ≤ 1 →
      ∃ S : ℕ, I.GridMeshBound S ∧ (S : ℝ) ≤
        MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹, (I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ)] p := by
  obtain ⟨C, _, bound⟩ := scale_majorant hk hl hd
  refine ⟨scalePolynomial C (rationalDualCutoff k l : ℝ) (k * l)
    (MvPolynomial.X 0) (MvPolynomial.X 1), ?_⟩
  intro I hkI hlI hD₁ hD₂ hγ hγ1
  obtain ⟨s, hs, ht⟩ := bound I hkI hlI ⟨hD₁.le, hD₂.le⟩ hγ hγ1
    ((I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ)) (by rw [I.interiorBudget_eq hD₁ hD₂])
  exact ⟨s, hs, by simpa [scalePolynomial_eval] using ht⟩

/-- The ratio to the other, positive original target when exactly one target
vanishes. With two zero targets this additional parameter is zero. -/
noncomputable def remainingTargetRatio (I : RationalTwoWayInput) : ℝ :=
  if I.D.1 = 0 then
    if I.D.2 = 0 then 0 else (I.Dmax : ℝ) / (I.D.2 : ℝ)
  else if I.D.2 = 0 then (I.Dmax : ℝ) / (I.D.1 : ℝ) else 0

theorem remainingTargetRatio_nonneg (I : RationalTwoWayInput) (hD : 0 ≤ I.D) :
    0 ≤ remainingTargetRatio I := by
  unfold remainingTargetRatio
  have hm : 0 ≤ (I.Dmax : ℝ) := Rat.cast_nonneg.mpr I.Dmax_nonneg
  split_ifs
  all_goals first
    | exact le_rfl
    | exact div_nonneg hm (Rat.cast_nonneg.mpr hD.1)
    | exact div_nonneg hm (Rat.cast_nonneg.mpr hD.2)

private theorem cap_ratio (I : RationalTwoWayInput)
    (hJ : 0 < rationalHardZeroCount I.D) :
    (I.Dmax : ℝ) / (I.relaxationCap : ℝ) ≤
      (I.Dmax : ℝ) / (I.dmin : ℝ) + remainingTargetRatio I := by
  have hi : 0 ≤ (I.Dmax : ℝ) / (I.dmin : ℝ) :=
    div_nonneg (Rat.cast_nonneg.mpr I.Dmax_nonneg) (Rat.cast_nonneg.mpr I.dmin_pos.le)
  by_cases h₁ : I.D.1 = 0 <;> by_cases h₂ : I.D.2 = 0
  · simp [relaxationCap, remainingTargetRatio, h₁, h₂]
  · simpa [relaxationCap, remainingTargetRatio, h₁, h₂] using
      le_add_of_nonneg_left (a := (I.Dmax : ℝ) / (I.D.2 : ℝ)) hi
  · simpa [relaxationCap, remainingTargetRatio, h₁, h₂] using
      le_add_of_nonneg_left (a := (I.Dmax : ℝ) / (I.D.1 : ℝ)) hi
  · simp [rationalHardZeroCount, h₁, h₂] at hJ

private noncomputable def faceRatio (K : ℕ) (G P X Z : ℝ) : ℝ :=
  X + Z + X * (2 * (K : ℝ) ^ 2 * P) * (4 * (zeroFaceRepairFactor (K : ℚ) : ℝ) * G) ^ 4

private theorem face_ratio_bound (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hJ : 0 < rationalHardZeroCount I.D) :
    (I.Dmax : ℝ) / min (I.interiorBudget.1 : ℝ) (I.interiorBudget.2 : ℝ) ≤
      faceRatio (I.k * I.l) (I.tolerance : ℝ)⁻¹ (I.pmin : ℝ)⁻¹
        ((I.Dmax : ℝ) / (I.dmin : ℝ)) (remainingTargetRatio I) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (I.interiorBudget_ratio hk hl hD hγ hJ)
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_min, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat] at h
  apply h.trans
  have hj : rationalHardZeroCount I.D ≤ 2 := by
    unfold rationalHardZeroCount
    split_ifs <;> omega
  have hjR : (rationalHardZeroCount I.D : ℝ) ≤ 2 := by exact_mod_cast hj
  have hcap := cap_ratio I hJ
  have hp : 0 ≤ (I.pmin : ℝ) := Rat.cast_nonneg.mpr I.pmin_pos.le
  have hd : 0 ≤ (I.dmin : ℝ) := Rat.cast_nonneg.mpr I.dmin_pos.le
  have hγR : 0 ≤ (I.tolerance : ℝ) := Rat.cast_nonneg.mpr hγ.le
  have hm : 0 ≤ (I.Dmax : ℝ) := Rat.cast_nonneg.mpr I.Dmax_nonneg
  have hrepair : (0 : ℝ) ≤ (zeroFaceRepairFactor ((I.k * I.l : ℕ) : ℚ) : ℝ) := by
    unfold zeroFaceRepairFactor
    positivity
  unfold faceRatio
  simp only [div_eq_mul_inv] at hcap ⊢
  gcongr

/-- The zero-face mesh scale is polynomial in inverse tolerance, inverse
positive source mass, and the two printed distortion ratios. -/
theorem zeroFaceScale {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ p : MvPolynomial (Fin 4) ℝ, ∀ (I : RationalTwoWayInput), I.k = k → I.l = l →
      0 ≤ I.D → 0 < I.tolerance → I.tolerance ≤ 1 → 0 < rationalHardZeroCount I.D →
      ∃ S : ℕ, I.GridMeshBound S ∧ (S : ℝ) ≤
        MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹, (I.pmin : ℝ)⁻¹, (I.Dmax : ℝ) / (I.dmin : ℝ),
          remainingTargetRatio I] p := by
  obtain ⟨C, _, bound⟩ := scale_majorant hk hl hd
  let X : Fin 4 → MvPolynomial (Fin 4) ℝ := MvPolynomial.X
  let r := X 2 + X 3 + X 2 * (MvPolynomial.C (2 * ((k * l : ℕ) : ℝ) ^ 2) * X 1) *
    (MvPolynomial.C (4 * (zeroFaceRepairFactor ((k * l : ℕ) : ℚ) : ℝ)) * X 0) ^ 4
  refine ⟨scalePolynomial C (rationalDualCutoff k l : ℝ) (k * l) (X 0) r, ?_⟩
  intro I hkI hlI hD hγ hγ1 hJ
  have hr := face_ratio_bound I (hkI.symm ▸ hk) (hlI.symm ▸ hl) hD hγ hJ
  obtain ⟨s, hs, ht⟩ := bound I hkI hlI hD hγ hγ1 _ hr
  exact ⟨s, hs, by simpa [scalePolynomial_eval, r, X, faceRatio, hkI, hlI] using ht⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyMeshClock
