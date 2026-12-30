import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceLog
import Mathlib.Analysis.Normed.Group.Constructions

/-! Displacement and contraction bounds for the complex balance map in
the sup norm on the vector of starting-letter proportions. -/

noncomputable section

open Complex

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- One complex balance iteration for centered mark profiles `R`. -/
def complexBalanceStep {s : ℕ} (t : Fin s → ℂ) (R : Fin s → ℂ → Fin s → ℂ)
    (z : ℂ) (q : Fin s → ℂ) : Fin s → ℂ :=
  t + ∑ i, q i • R i (z + Complex.log (q i))

/-- A common profile bound controls how far an iterate is from the mean
proportion vector. -/
theorem complexBalanceStep_displacement {s : ℕ} (t : Fin s → ℂ)
    (R : Fin s → ℂ → Fin s → ℂ) (z : ℂ) (q : Fin s → ℂ)
    {Q B : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ i, ‖q i‖ ≤ Q) (hR : ∀ i, ‖R i (z + Complex.log (q i))‖ ≤ B) :
    ‖complexBalanceStep t R z q - t‖ ≤ (s : ℝ) * Q * B := by
  rw [complexBalanceStep, add_sub_cancel_left]
  calc
    _ ≤ ∑ i, ‖q i • R i (z + Complex.log (q i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin s, Q * B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (hq i) (hR i) (norm_nonneg _) hQ
    _ = _ := by simp [mul_assoc]

/-- Uniform bounds on the mark profiles and their changes give the
contraction constant for complex proportions in the positive half-plane. -/
theorem complexBalanceStep_lipschitz_bound {s : ℕ} (t : Fin s → ℂ)
    (R : Fin s → ℂ → Fin s → ℂ) (z : ℂ) (q q' : Fin s → ℂ)
    {ε Q B L : ℝ} (hε : 0 < ε) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hqPos : ∀ i, ε ≤ (q i).re) (hq'Pos : ∀ i, ε ≤ (q' i).re)
    (hq' : ∀ i, ‖q' i‖ ≤ Q) (hR : ∀ i, ‖R i (z + Complex.log (q i))‖ ≤ B)
    (hRdiff : ∀ i, ‖R i (z + Complex.log (q i)) - R i (z + Complex.log (q' i))‖ ≤
      L * ‖Complex.log (q i) - Complex.log (q' i)‖) :
    ‖complexBalanceStep t R z q - complexBalanceStep t R z q'‖ ≤
      ((s : ℝ) * (B + Q * L * ε⁻¹)) * ‖q - q'‖ := by
  let R₀ (i : Fin s) := R i (z + Complex.log (q i))
  let R₁ (i : Fin s) := R i (z + Complex.log (q' i))
  have hNorm (i : Fin s) : ‖q i - q' i‖ ≤ ‖q - q'‖ := norm_le_pi_norm (q - q') i
  have hP (i : Fin s) : ‖R₀ i - R₁ i‖ ≤ (L * ε⁻¹) * ‖q - q'‖ := calc
    _ ≤ L * ‖Complex.log (q i) - Complex.log (q' i)‖ := hRdiff i
    _ ≤ L * (ε⁻¹ * ‖q i - q' i‖) :=
      mul_le_mul_of_nonneg_left (norm_complexLog_sub_le hε (hqPos i) (hq'Pos i)) hL
    _ = (L * ε⁻¹) * ‖q i - q' i‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hNorm i) (mul_nonneg hL (inv_nonneg.mpr hε.le))
  have hTerm (i : Fin s) : ‖q i • R₀ i - q' i • R₁ i‖ ≤ (B + Q * L * ε⁻¹) * ‖q - q'‖ := by
    rw [show q i • R₀ i - q' i • R₁ i = (q i - q' i) • R₀ i + q' i • (R₀ i - R₁ i) by
      simp only [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ ≤ ‖q - q'‖ * B + Q * ((L * ε⁻¹) * ‖q - q'‖) := add_le_add
        (mul_le_mul (hNorm i) (hR i) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (hq' i) (hP i) (norm_nonneg _) hQ)
      _ = _ := by ring
  rw [complexBalanceStep, complexBalanceStep, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖q i • R₀ i - q' i • R₁ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin s, (B + Q * L * ε⁻¹) * ‖q - q'‖ := Finset.sum_le_sum fun i _ => hTerm i
    _ = _ := by simp [mul_assoc]

/-- Each complex balance step has the same total mass as its center when
the centered mark rows have zero total. -/
theorem complexBalanceStep_sum {s : ℕ} (t : Fin s → ℂ) (R : Fin s → ℂ → Fin s → ℂ)
    (z : ℂ) (q : Fin s → ℂ) (h : ∀ i, ∑ j, R i (z + Complex.log (q i)) j = 0) :
    (∑ j, complexBalanceStep t R z q j) = ∑ j, t j := by
  simp only [complexBalanceStep, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun j i => q i * R i (z + Complex.log (q i)) j)]
  simp only [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero, add_zero]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
