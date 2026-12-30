import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCyclicNorms
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyCircleSeparation

/-! The odd and even Fourier grids and the containing circular box. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The primitive root used by the complex systematic Reed–Solomon encoder. -/
noncomputable def reedSolomonCircleRoot (k : ℕ) : ℂ := circlePoint (Real.pi / k)

theorem reedSolomonCircleRoot_primitive {k : ℕ} (hk : 0 < k) :
    IsPrimitiveRoot (reedSolomonCircleRoot k) (2 * k) := by
  have h := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
  convert h using 1
  unfold reedSolomonCircleRoot circlePoint
  push_cast
  field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']

theorem reedSolomonCircleRoot_even_point {k : ℕ} (b : Fin k) :
    (reedSolomonCircleRoot k ^ 2) ^ b.val = circlePoint (2 * Real.pi * b.val / k) := by
  rw [← pow_mul]
  unfold reedSolomonCircleRoot circlePoint
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem reedSolomonCircleRoot_odd_point {k : ℕ} (a : Fin k) :
    reedSolomonCircleRoot k * (reedSolomonCircleRoot k ^ 2) ^ a.val =
      circlePoint (2 * Real.pi * ((a.val : ℝ) + 1 / 2) / k) := by
  rw [← pow_mul, ← pow_succ']
  unfold reedSolomonCircleRoot circlePoint
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Both grids lie within one half-box angle from the midpoint of the
    containing contiguous box, including the extreme shifted sample. -/
theorem reedSolomon_box_midpoint_angle {k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (a : Fin k) (shift : ℝ) (hshift₀ : 0 ≤ shift) (hshift₁ : shift ≤ 1 / 2) :
    |2 * Real.pi * ((a.val : ℝ) + shift) / k -
      2 * Real.pi * (((a.val / B : ℕ) : ℝ) * B + (B : ℝ) / 2) / k| ≤ Real.pi * B / k := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hRem : ((a.val % B : ℕ) : ℝ) ≤ (B : ℝ) - 1 := by
    have h := Nat.mod_lt a.val hB
    have hh : ((a.val % B : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by
      exact_mod_cast (by omega : a.val % B + 1 ≤ B)
    linarith only [hh]
  have hFloor : (a.val : ℝ) = ((a.val / B : ℕ) : ℝ) * B + ((a.val % B : ℕ) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.div_add_mod a.val B).symm
  have hOffset : |((a.val % B : ℕ) : ℝ) + shift - (B : ℝ) / 2| ≤ (B : ℝ) / 2 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hshift₀, Nat.cast_nonneg (α := ℝ) (a.val % B)]
    · linarith only [hshift₁,hRem]
  have hFactor : 2 * Real.pi * ((a.val : ℝ) + shift) / k -
      2 * Real.pi * (((a.val / B : ℕ) : ℝ) * B + (B : ℝ) / 2) / k =
        (2 * Real.pi / k) * (((a.val % B : ℕ) : ℝ) + shift - (B : ℝ) / 2) := by
    rw [hFloor]
    ring
  rw [hFactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / (k : ℝ))]
  calc
    _ ≤ (2 * Real.pi / k) * ((B : ℝ) / 2) := mul_le_mul_of_nonneg_left hOffset (by positivity)
    _ = _ := by ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
