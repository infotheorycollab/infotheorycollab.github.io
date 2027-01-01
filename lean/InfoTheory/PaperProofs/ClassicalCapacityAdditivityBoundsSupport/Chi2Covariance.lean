import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PinchingAndChi2
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SupportAndSteering

/-! # The covariance polytope in the marginal eigenbases -/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open scoped BigOperators Matrix

noncomputable section

private theorem normSq3_single (j : Fin 3) : normSq3 (Pi.single j (1 : ℝ)) = 1 := by
  unfold normSq3 dot3
  simp [Pi.single_apply]

private theorem matVec3_single (C : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    matVec3 C (Pi.single j 1) = fun i => C i j := by
  ext i
  unfold matVec3
  simp [Pi.single_apply]

private theorem matTVec3_single (C : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    matTVec3 C (Pi.single i 1) = C i := by
  ext j
  unfold matTVec3
  simp [Pi.single_apply]

private theorem dot3_single (v : Fin 3 → ℝ) (i : Fin 3) :
    dot3 v (Pi.single i 1) = v i := by
  unfold dot3
  simp [Pi.single_apply]

set_option maxHeartbeats 800000 in
/-- Each facet of the covariance polytope follows from the steering estimates on coordinate axes. -/
theorem covariance_polytope_of_rescaled_blockPositive {R S x y : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (T : Fin 3 → Fin 3 → ℝ)
    (hBP : IsBlockPositive (rescaledTwoQubit R S ![0, 0, Real.sqrt x]
      ![0, 0, Real.sqrt y] T)) :
    let a : Fin 3 → ℝ := ![0, 0, Real.sqrt x]
    let b : Fin 3 → ℝ := ![0, 0, Real.sqrt y]
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - a i * b j
    let p := C 0 0 ^ 2 + C 0 1 ^ 2 + C 1 0 ^ 2 + C 1 1 ^ 2
    let q₁ := C 2 0 ^ 2 + C 2 1 ^ 2
    let q₂ := C 0 2 ^ 2 + C 1 2 ^ 2
    let q₃ := C 2 2 ^ 2
    p + q₁ ≤ 2 * S ^ 2 * (R ^ 2 - x) ∧ p + q₂ ≤ 2 * R ^ 2 * (S ^ 2 - y) ∧
      q₂ + q₃ ≤ (R ^ 2 - x) * (S ^ 2 - y) ∧ q₁ + q₃ ≤ (R ^ 2 - x) * (S ^ 2 - y) := by
  intro a b C p q₁ q₂ q₃
  obtain ⟨ha, hb⟩ := (lem_steering_blockPositive_iff_ellipsoid hR hS a b T).mp hBP
  obtain ⟨hcolumn, hrow⟩ := lem_steering_directional_covariance hR hS a b T ha hb
  change (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
    normSq3 (matVec3 C n) ≤ (R ^ 2 - normSq3 a) * (S ^ 2 - (dot3 b n) ^ 2)) at hcolumn
  change (∀ m : Fin 3 → ℝ, normSq3 m = 1 →
    normSq3 (matTVec3 C m) ≤ (S ^ 2 - normSq3 b) * (R ^ 2 - (dot3 a m) ^ 2)) at hrow
  have haSq : normSq3 a = x := by
    simpa [a, normSq3, dot3, Fin.sum_univ_three, pow_two] using Real.sq_sqrt hx
  have hbSq : normSq3 b = y := by
    simpa [b, normSq3, dot3, Fin.sum_univ_three, pow_two] using Real.sq_sqrt hy
  have hcol (j : Fin 3) := hcolumn (Pi.single j 1) (normSq3_single j)
  have hrow' (i : Fin 3) := hrow (Pi.single i 1) (normSq3_single i)
  simp only [matVec3_single, matTVec3_single, dot3_single, haSq, hbSq] at hcol hrow'
  have hc0 := hcol 0
  have hc1 := hcol 1
  have hc2 := hcol 2
  have hr0 := hrow' 0
  have hr1 := hrow' 1
  have hr2 := hrow' 2
  simp [normSq3, dot3, Fin.sum_univ_three, a, b, Real.sq_sqrt hx, Real.sq_sqrt hy]
    at hc0 hc1 hc2 hr0 hr1 hr2
  dsimp only [p, q₁, q₂, q₃]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hc0 + hc1
  · linear_combination hr0 + hr1
  · linear_combination hc2
  · linear_combination hr2

/-- Sandwiched chi-squared ceiling in the marginal coordinates, using the actual Pauli covariance. -/
theorem lem_sandwiched_chi2_ceiling_blockPositive {R S x y : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (T : Fin 3 → Fin 3 → ℝ)
    (hBP : IsBlockPositive (rescaledTwoQubit R S ![0, 0, Real.sqrt x]
      ![0, 0, Real.sqrt y] T)) :
    let a : Fin 3 → ℝ := ![0, 0, Real.sqrt x]
    let b : Fin 3 → ℝ := ![0, 0, Real.sqrt y]
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - a i * b j
    chi2SandVal x y C ≤ min (2 * S ^ 2 * (R ^ 2 - x)) (2 * R ^ 2 * (S ^ 2 - y)) /
        Real.sqrt ((1 - x) * (1 - y)) + (R ^ 2 - x) * (S ^ 2 - y) / ((1 - x) * (1 - y)) := by
  intro a b C
  obtain ⟨h1, h2, h3, h4⟩ := covariance_polytope_of_rescaled_blockPositive hR hS hx0 hy0 T hBP
  exact lem_sandwiched_chi2_ceiling hx0 hx1 hy0 hy1 (by positivity) (by positivity)
    (by positivity) (by positivity) h1 h2 h3 h4

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
