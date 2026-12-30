import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LatticeStripShift
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelBounds

/-! The contour bound at height `π/2 - 3/ω`, combined with the lower
gamma-kernel estimate, gives a relative error on each finite harmonic range. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- An `O(ω⁻²)` strip remainder yields an explicit `O_K(ω⁻¹/²)` relative
error for each positive harmonic at most `K`. -/
theorem norm_div_fourierKernel_le_of_strip_error {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hω : 2 ≤ 2 * Real.pi / d) (K : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K)
    {E : ℂ → ℂ}
    (hHol : DifferentiableOn ℂ E (Icc 0 d ×ℂ Icc (-(Real.pi / 2 - 3 / (2 * Real.pi / d))) 0))
    (hPer : ∀ y ∈ Icc (-(Real.pi / 2 - 3 / (2 * Real.pi / d))) 0,
      E ((d : ℂ) + (y : ℂ) * I) = E ((y : ℂ) * I))
    (hBound : ∀ x ∈ Icc 0 d, ‖E ((x : ℂ) + ((-(Real.pi / 2 - 3 / (2 * Real.pi / d)) : ℝ) : ℂ) * I)‖ ≤
      C / (2 * Real.pi / d) ^ 2) :
    let ω : ℝ := 2 * Real.pi / d
    ‖fourierCoeffOn hd (fun x : ℝ => E (x : ℂ)) k / PosMarkov.fourierKernel ((k : ℝ) * ω)‖ ≤
      (C * ((K : ℝ) * Real.sqrt K) * Real.exp (3 * K) / Real.sqrt Real.pi) / Real.sqrt ω := by
  intro ω
  let η : ℝ := Real.pi / 2 - 3 / ω
  let u : ℝ := (k : ℝ) * ω
  let F := fourierCoeffOn hd (fun x : ℝ => E (x : ℂ)) (k : ℤ)
  have hω' : 0 < ω := (by norm_num : (0 : ℝ) < 2).trans_le hω
  have hη : 0 ≤ η := by
    have h : 3 / ω ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hω
    dsimp only [η]
    linarith [Real.pi_gt_three]
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk' : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
  have hu : 1 ≤ u := ((by norm_num : (1 : ℝ) ≤ 2).trans hω).trans
    (by simpa only [u, one_mul] using mul_le_mul_of_nonneg_right hk₁ hω'.le)
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hLower := (norm_fourierKernel_sandwich hu).1
  have hLowerPos : 0 < Real.sqrt Real.pi * fourierKernelEnvelope u := by
    unfold fourierKernelEnvelope
    positivity
  have hE : ‖F‖ ≤ C / ω ^ 2 * Real.exp (-(u * η)) := by
    have h := norm_fourierCoeffOn_le_of_strip_shift hd hη hHol hPer hBound (k : ℤ)
    have he : 2 * Real.pi * (k : ℝ) / d = u := by dsimp only [u, ω]; ring
    simpa only [Int.cast_natCast, he, F] using h
  have hExp : Real.exp (-(u * η)) = Real.exp (-(Real.pi * u) / 2) * Real.exp (3 * k) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [u, η]
    field_simp [hω'.ne']
    ring
  have hSqrtω := Real.sqrt_pos.mpr hω'
  have hSqrtk := Real.sqrt_pos.mpr hk'
  have hFreq : u * Real.sqrt u / ω ^ 2 = ((k : ℝ) * Real.sqrt k) / Real.sqrt ω := by
    dsimp only [u]
    rw [Real.sqrt_mul hk'.le]
    field_simp [hω'.ne', hSqrtω.ne']
    exact Real.sq_sqrt hω'.le
  have hK : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hMul : (k : ℝ) * Real.sqrt k * Real.exp (3 * k) ≤ (K : ℝ) * Real.sqrt K * Real.exp (3 * K) :=
    mul_le_mul (mul_le_mul hK (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
  change ‖F / PosMarkov.fourierKernel u‖ ≤ _
  rw [norm_div]
  calc
    _ ≤ (C / ω ^ 2 * Real.exp (-(u * η))) / (Real.sqrt Real.pi * fourierKernelEnvelope u) :=
      (div_le_div_of_nonneg_right hE (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hLowerPos hLower)
    _ = (C * ((k : ℝ) * Real.sqrt k) * Real.exp (3 * k) / Real.sqrt Real.pi) / Real.sqrt ω := by
      rw [hExp, fourierKernelEnvelope]
      calc
        _ = C * Real.exp (3 * k) / Real.sqrt Real.pi * (u * Real.sqrt u / ω ^ 2) := by
          field_simp [hω'.ne', hu'.ne', (Real.sqrt_pos.mpr hu').ne',
            (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (-(Real.pi * u) / 2)).ne']
        _ = _ := by rw [hFreq]; ring
    _ ≤ _ := by
      rw [show C * ((k : ℝ) * Real.sqrt k) * Real.exp (3 * k) =
          C * ((k : ℝ) * Real.sqrt k * Real.exp (3 * k)) by ring,
        show C * ((K : ℝ) * Real.sqrt K) * Real.exp (3 * K) =
          C * ((K : ℝ) * Real.sqrt K * Real.exp (3 * K)) by ring]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMul hC) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
