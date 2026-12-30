import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaScalar

/-! Propagation of the overlap inequalities along a polar prefix. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Read a list of choices in prefix order: false is minus and true is plus. -/
def syntheticPrefix {Channel : Type*} (minus plus : Channel → Channel) (U : Channel) :
    List Bool → Channel
  | [] => U
  | false :: w => syntheticPrefix minus plus (minus U) w
  | true :: w => syntheticPrefix minus plus (plus U) w

theorem bhattacharyya_path_bounds {Channel : Type*} (minus plus : Channel → Channel)
    (Z : Channel → ℝ) (rangeZ : ∀ U, Z U ∈ Set.Icc (0 : ℝ) 1)
    (plus_sq : ∀ U, Z (plus U) = Z U ^ 2)
    (minus_lower : ∀ U, Z U ≤ Z (minus U))
    (minus_upper : ∀ U, Z (minus U) ≤ 2 * Z U - Z U ^ 2) (W : Channel) (w : List Bool) :
    Z W ^ (2 ^ (w.count true)) ≤ Z (syntheticPrefix minus plus W w) ∧
      (1 - Z W) ^ (2 ^ (w.count false)) ≤ 1 - Z (syntheticPrefix minus plus W w) := by
  induction w generalizing W with
  | nil => simp [syntheticPrefix]
  | cons b w ih =>
    have hW := rangeZ W
    have hsquare (a : ℝ) (n : ℕ) : a ^ (2 ^ (n + 1)) = (a ^ 2) ^ (2 ^ n) := by
      rw [← pow_mul, pow_succ']
    cases b
    · have hdeficit : (1 - Z W) ^ 2 ≤ 1 - Z (minus W) := by
        nlinarith [minus_upper W]
      have hz := (pow_le_pow_left₀ hW.1 (minus_lower W) (2 ^ w.count true)).trans
        (ih (minus W)).1
      have hd := (pow_le_pow_left₀ (sq_nonneg _) hdeficit (2 ^ w.count false)).trans
        (ih (minus W)).2
      exact ⟨by simpa [syntheticPrefix] using hz, by simpa [syntheticPrefix, hsquare] using hd⟩
    · have hdeficit : 1 - Z W ≤ 1 - Z (plus W) := by
        rw [plus_sq]
        nlinarith [mul_nonneg hW.1 (sub_nonneg.mpr hW.2)]
      have hz := (ih (plus W)).1
      rw [plus_sq] at hz
      have hd := (pow_le_pow_left₀ (sub_nonneg.mpr hW.2) hdeficit (2 ^ w.count false)).trans
        (ih (plus W)).2
      exact ⟨by simpa [syntheticPrefix, hsquare] using hz, by simpa [syntheticPrefix] using hd⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
