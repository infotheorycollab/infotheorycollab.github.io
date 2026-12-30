import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessAndLowerBound

/-! Squared norms from the Poisson KKT energy and its Gaussian lower bound. -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The dissipative KKT upper bound and Gaussian lower bound control both
count norms and the Gaussian norm. The additive errors can vary with the peak. -/
theorem fractional_kkt_energy_closing {Wm Wp R F0 inner M C₀ C₁ C₂ : ℝ}
    (hWm : 0 ≤ Wm) (hWp : 0 ≤ Wp)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hupper : inner ≤ (1 / 10 : ℝ) * Wm ^ 2 + c₀ * R * (Wm + Wp) + C₀)
    (hrem : R ≤ (1 / (20 * c₀)) * Wm + M)
    (hnorm_m : Wm ^ 2 ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 + C₂)
    (hnorm_p : Wp ^ 2 ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 + C₂)
    (hlower : (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 - C₁ ≤ inner) :
    let C := C₀ + C₁ + C₂ + 10 * (c₀ * M) ^ 2
    Wm ^ 2 ≤ 4 * C ∧ Wp ^ 2 ≤ 4 * C ∧ F0 ^ 2 ≤ 2 * C := by
  intro C
  have hc : 0 < c₀ := by unfold c₀; positivity
  let S := Real.sqrt (4 * Real.pi) * F0 ^ 2
  let X := c₀ * M
  have hcR : c₀ * R ≤ (1 / 20 : ℝ) * Wm + X := by
    have h := mul_le_mul_of_nonneg_left hrem hc.le
    have hx : c₀ * (1 / (20 * c₀) * Wm + M) = (1 / 20 : ℝ) * Wm + X := by
      dsimp only [X]
      field_simp [hc.ne']
    linarith only [h, hx]
  have hmul := mul_le_mul_of_nonneg_right hcR (add_nonneg hWm hWp)
  have hYoung (w : ℝ) : X * w ≤ (1 / 20 : ℝ) * w ^ 2 + 5 * X ^ 2 := by
    nlinarith only [sq_nonneg (w - 10 * X)]
  have hcross : Wm * Wp ≤ (Wm ^ 2 + Wp ^ 2) / 2 := by
    nlinarith only [sq_nonneg (Wm - Wp)]
  have hbound : inner ≤ (9 / 40 : ℝ) * Wm ^ 2 + (3 / 40 : ℝ) * Wp ^ 2 + 10 * X ^ 2 + C₀ := by
    nlinarith only [hupper, hmul, hYoung Wm, hYoung Wp, hcross]
  rw [mul_assoc] at hnorm_m hnorm_p hlower
  change Wm ^ 2 ≤ (5 / 4 : ℝ) * S + C₂ at hnorm_m
  change Wp ^ 2 ≤ (5 / 4 : ℝ) * S + C₂ at hnorm_p
  change (89 / 100 : ℝ) * S - C₁ ≤ inner at hlower
  have hS₀ : 0 ≤ S := by dsimp only [S]; positivity
  have hS : S ≤ 2 * C := by
    change S ≤ 2 * (C₀ + C₁ + C₂ + 10 * X ^ 2)
    linarith only [hlower, hbound, hnorm_m, hnorm_p, hS₀, hC₂]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₂C : C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₀, hC₁, sq_nonneg X]
  have hπ : 1 ≤ Real.sqrt (4 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith only [Real.pi_gt_three])
  have hF : F0 ^ 2 ≤ S := by
    change F0 ^ 2 ≤ Real.sqrt (4 * Real.pi) * F0 ^ 2
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  exact ⟨by linarith only [hS, hnorm_m, hC, hC₂C],
    by linarith only [hS, hnorm_p, hC, hC₂C], hF.trans hS⟩

run_cmd do
  let result := ``fractional_kkt_energy_closing
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
