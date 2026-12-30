import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainder

/-!
# Restoring the omitted reference tails in the final count bound
-/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Exponentially small omitted reference mass preserves the count flatness
exponent and polynomial prefactor on the fractional window. -/
theorem fractional_flatness_restore_reference (hρ : DigammaInfDivInput)
    {lam₀ A C D d c : ℝ} (opt : ShamaiOptimizer lam₀ A)
    (hB : 1 ≤ A + lam₀) {S : Finset ℕ} (hS : ∀ y ∈ S, (y : ℝ) ≤ A + lam₀) :
    let B := A + lam₀
    let qB := fun y => ∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B
    let rate := Real.exp (-(c * B ^ (1 / 3 : ℝ)))
    c * B ^ (1 / 3 : ℝ) ≤ 2 * d * B →
    (∀ y ∈ S, qOut hρ lam₀ B y ≤ D * Real.exp (-d * B)) →
    (∑ y ∈ S, (opt.rescaledQ y - qB y) ^ 2) ≤ C * B ^ (9 / 2 : ℝ) * rate →
    (∑ y ∈ S, (opt.rescaledQ y - digammaWeight y) ^ 2) ≤
      (2 * C + 4 * D ^ 2) * B ^ (9 / 2 : ℝ) * rate := by
  intro B qB rate hdecay href hbulk
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hcard : (S.card : ℝ) ≤ 2 * B := by
    have hsub : S ⊆ Finset.range (Nat.floor B + 1) := by
      intro y hy
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hS y hy)))
    have hc : S.card ≤ Nat.floor B + 1 := by simpa only [Finset.card_range] using Finset.card_le_card hsub
    have hc' : (S.card : ℝ) ≤ ((Nat.floor B + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc
    push_cast at hc'
    linarith only [hc', Nat.floor_le hB₀, hB]
  have htail_sq (y : ℕ) (hy : y ∈ S) : qOut hρ lam₀ B y ^ 2 ≤ D ^ 2 * rate := by
    calc
      _ ≤ (D * Real.exp (-d * B)) ^ 2 := pow_le_pow_left₀ (qOut_nonneg hρ y) (href y hy) 2
      _ = D ^ 2 * Real.exp (-(2 * d * B)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdecay)) (sq_nonneg _)
  have hBpow : B ≤ B ^ (9 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hB (show (1 : ℝ) ≤ 9 / 2 by norm_num))
  have htail :
      (∑ y ∈ S, qOut hρ lam₀ B y ^ 2) ≤ 2 * D ^ 2 * B ^ (9 / 2 : ℝ) * rate := by
    calc
      _ ≤ ∑ _ ∈ S, D ^ 2 * rate := Finset.sum_le_sum htail_sq
      _ = (S.card : ℝ) * (D ^ 2 * rate) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * B ^ (9 / 2 : ℝ)) * (D ^ 2 * rate) :=
        mul_le_mul_of_nonneg_right
          (hcard.trans (mul_le_mul_of_nonneg_left hBpow (by norm_num)))
          (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ y ∈ S, (2 * (opt.rescaledQ y - qB y) ^ 2 + 2 * qOut hρ lam₀ B y ^ 2) :=
      Finset.sum_le_sum fun y _ => by
        have hsplit : opt.rescaledQ y - digammaWeight y =
            (opt.rescaledQ y - qB y) - qOut hρ lam₀ B y := by dsimp [qB, qOut]; ring
        rw [hsplit]
        nlinarith only [sq_nonneg (opt.rescaledQ y - qB y + qOut hρ lam₀ B y)]
    _ = 2 * (∑ y ∈ S, (opt.rescaledQ y - qB y) ^ 2) +
        2 * (∑ y ∈ S, qOut hρ lam₀ B y ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hbulk (by norm_num : (0 : ℝ) ≤ 2)
      have h₂ := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h₁, h₂, show (2 * C + 4 * D ^ 2) * B ^ (9 / 2 : ℝ) * rate =
        2 * (C * B ^ (9 / 2 : ℝ) * rate) + 2 * (2 * D ^ 2 * B ^ (9 / 2 : ℝ) * rate) by ring]

run_cmd do
  let result := ``fractional_flatness_restore_reference
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
