import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentReduction
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentConcentration

/-! The tangent Gaussian reduction at the scale used in the partial-covering theorem. -/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-- The slab bound after the normalized tangent perturbation, with the finite-dimensional
Chebyshev error used in the partial covering argument. -/
theorem tangent_perturbation_reduction_proved (sph : SphericalDisintegrationInput) {n m : ℕ}
    (hn : 4 ≤ n) (x : Fin m → Fin n → ℝ) (cn a : ℝ)
    (hx : ∀ i, OnUnitSphere (x i)) (hcn : 0 < cn) (ha : 0 < a) :
    let bn := cn * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
    let τ : (Fin n → ℝ) → Fin m → ℝ := fun u i => (n : ℝ) * (bn - innerProd (x i) u) / a
    ∀ (E : Set (Fin n → ℝ)), MeasurableSet E →
      (∫ u in E, (stdGaussN n).real {g | ∀ i : Fin m, |innerProd (projPerp u (x i)) g| ≤ τ u i}
        ∂(unifSphere n)) -
        2 * ((n : ℝ) - 1) / ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2 ≤ uncoveredFrac x cn := by
  intro bn τ E hE
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  let t := (n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)
  have ht : 0 ≤ t := by
    have h := Real.rpow_le_rpow_of_exponent_le hnR.le (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact sub_nonneg.mpr h
  have ht' : t < (n : ℝ) - 1 := by
    have h := Real.one_lt_rpow hnR (by norm_num : 0 < (3 / 4 : ℝ))
    dsimp [t]
    linarith
  have hscale : 0 < a / (n : ℝ) := div_pos ha (by linarith)
  have hbad (u : Fin n → ℝ) (hu : OnUnitSphere u) :
      (stdGaussN n).real {g | sqNorm (projPerp u g) < t} ≤
        2 * ((n : ℝ) - 1) / ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2 := by
    have h := tangent_lower_tail n (by omega) hu t ht'
    rw [show (n : ℝ) - 1 - t = (n : ℝ) ^ (3 / 4 : ℝ) - 1 by unfold t; ring] at h
    exact h
  have h := tangent_event_lower_bound sph hn x hx hscale hcn.le ht hbad hE
  have hBn : cn * Real.sqrt (1 + (a / (n : ℝ)) ^ 2 * t) = bn := by
    dsimp [bn, t]
    congr 2
    field_simp [ne_of_gt (show 0 < (n : ℝ) by linarith)] <;> ring
  have hDiv (y : ℝ) : y / (a / (n : ℝ)) = (n : ℝ) * y / a := by
    rw [div_div_eq_mul_div, mul_comm]
  dsimp only at h
  simpa only [hBn, hDiv, τ] using h

run_cmd do
  let result := ``tangent_perturbation_reduction_proved
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
