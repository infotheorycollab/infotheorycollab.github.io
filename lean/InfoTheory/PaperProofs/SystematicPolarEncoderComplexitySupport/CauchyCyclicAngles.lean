import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicNeighbors
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyCircleSeparation

/-! Lift cyclic box distances to angles in the separation estimate. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The midpoint angle when the circle has n equal contiguous boxes. -/
noncomputable def cyclicBoxAngle {n : ℕ} (i : Fin n) : ℝ :=
  2 * Real.pi / n * ((i.val : ℝ) + 1 / 2)

private theorem circlePoint_add_turn (θ : ℝ) :
    circlePoint (θ + 2 * Real.pi) = circlePoint θ := by
  unfold circlePoint
  rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
    Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem circlePoint_sub_turn (θ : ℝ) :
    circlePoint (θ - 2 * Real.pi) = circlePoint θ := by
  have h := circlePoint_add_turn (θ - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

/-- A separated partner can be represented at angular distance between
    three box widths and a half turn without changing any point in that box. -/
theorem cyclicBox_separated_angle {n : ℕ} (i j : Fin n) (hFar : ¬cyclicBoxesNear i j) :
    ∃ φ : ℝ,
      (∀ δ, circlePoint (φ + δ) = circlePoint (cyclicBoxAngle j + δ)) ∧
      6 * (Real.pi / n) ≤ |cyclicBoxAngle i - φ| ∧ |cyclicBoxAngle i - φ| ≤ Real.pi := by
  let θ := cyclicBoxAngle i
  let ψ := cyclicBoxAngle j
  let α := Real.pi / (n : ℝ)
  let d := (i.val - j.val) + (j.val - i.val)
  have hi := i.isLt
  have hj := j.isLt
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hα : 0 < α := by dsimp [α]; positivity
  have hFar' : ¬(d ≤ 2 ∨ n - d ≤ 2) := by simpa only [cyclicBoxesNear_iff, d] using hFar
  have hdLo : 3 ≤ d := by omega
  have hdHi : d + 3 ≤ n := by omega
  have hd : (d : ℝ) = |(i.val : ℝ) - j.val| := by
    by_cases hij : i.val ≤ j.val
    · have hij' : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      simp [d, Nat.sub_eq_zero_of_le hij, Nat.cast_sub hij, abs_of_nonpos (sub_nonpos.mpr hij')]
    · have hji : j.val ≤ i.val := by omega
      have hji' : (j.val : ℝ) ≤ i.val := by exact_mod_cast hji
      simp [d, Nat.sub_eq_zero_of_le hji, Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr hji')]
  have hScale : 2 * α * n = 2 * Real.pi := by dsimp [α]; field_simp [hn.ne']
  have hDist : |θ - ψ| = 2 * α * d := by
    rw [show θ - ψ = 2 * α * ((i.val : ℝ) - j.val) by dsimp [θ, ψ, cyclicBoxAngle, α]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α), ← hd]
  have hLo : 6 * α ≤ |θ - ψ| := by
    have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hdLo : (3 : ℝ) ≤ d)
      (by positivity : 0 ≤ 2 * α)
    linarith only [h,hDist]
  have hHi : |θ - ψ| ≤ 2 * Real.pi - 6 * α := by
    have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hdHi : (d : ℝ) + 3 ≤ n)
      (by positivity : 0 ≤ 2 * α)
    linarith only [h,hDist,hScale]
  by_cases hHalf : |θ - ψ| ≤ Real.pi
  · exact ⟨ψ,fun _ => rfl,hLo,hHalf⟩
  · by_cases hSign : 0 ≤ θ - ψ
    · refine ⟨ψ + 2 * Real.pi, ?_, ?_, ?_⟩
      · intro δ
        rw [add_right_comm, circlePoint_add_turn]
      · rw [abs_of_nonneg hSign] at hHi
        change 6 * α ≤ |θ - (ψ + 2 * Real.pi)|
        rw [abs_of_nonpos (by linarith only [hHi,hα])]
        linarith only [hHi]
      · rw [abs_of_nonneg hSign] at hHalf hHi
        change |θ - (ψ + 2 * Real.pi)| ≤ Real.pi
        rw [abs_of_nonpos (by linarith only [hHi,hα])]
        linarith only [hHalf]
    · have hNeg := le_of_not_ge hSign
      refine ⟨ψ - 2 * Real.pi, ?_, ?_, ?_⟩
      · intro δ
        rw [sub_add_eq_add_sub, circlePoint_sub_turn]
      · rw [abs_of_nonpos hNeg] at hHi
        change 6 * α ≤ |θ - (ψ - 2 * Real.pi)|
        rw [abs_of_nonneg (by linarith only [hHi,hα])]
        linarith only [hHi]
      · rw [abs_of_nonpos hNeg] at hHalf hHi
        change |θ - (ψ - 2 * Real.pi)| ≤ Real.pi
        rw [abs_of_nonneg (by linarith only [hHi,hα])]
        linarith only [hHalf]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
