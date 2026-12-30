import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# Selecting a frequency cutoff for fractional-interior gamma weights
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The squared cutoff depends on the mass envelope and the order of the
gamma weight. -/
noncomputable def gammaFrequencyCutoffSq (D K B : ℝ) (k : ℕ) : ℝ :=
  400 + 8 * Real.log D + 8 * K * (k : ℝ) + 80 * Real.log B

/-- The cutoff absorbs the full mass envelope in the Fourier tail. -/
theorem gammaFrequencyCutoff_tail {D K B M s : ℝ} {k : ℕ}
    (hD : 1 ≤ D) (hK : 0 ≤ K) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hs : 0 < s) (hs₂ : s ≤ 2)
    (hbound : M ≤ D * B * Real.exp (K * (k : ℝ))) :
    400 ≤ gammaFrequencyCutoffSq D K B k ∧
      M ^ 2 * Real.exp (-gammaFrequencyCutoffSq D K B k / (2 * s)) ≤ 1 := by
  let Ωsq := gammaFrequencyCutoffSq D K B k
  have hD₀ : 0 < D := by linarith
  have hB₀ : 0 < B := by linarith
  have hΩ : 400 ≤ Ωsq := by
    dsimp [Ωsq, gammaFrequencyCutoffSq]
    linarith only [Real.log_nonneg hD, Real.log_nonneg hB,
      mul_nonneg hK (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨hΩ, ?_⟩
  have hexp : D * B * Real.exp (K * (k : ℝ)) =
      Real.exp (Real.log D + Real.log B + K * (k : ℝ)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hD₀, Real.exp_log hB₀]
  have hΩ₀ : 0 ≤ Ωsq := by linarith
  have hscale : -Ωsq / (2 * s) ≤ -Ωsq / 4 := by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hΩ₀ (by positivity) (by linarith))
  change M ^ 2 * Real.exp (-Ωsq / (2 * s)) ≤ 1
  calc
    _ ≤ (D * B * Real.exp (K * (k : ℝ))) ^ 2 * Real.exp (-Ωsq / 4) :=
      mul_le_mul (pow_le_pow_left₀ hM hbound 2) (Real.exp_le_exp.mpr hscale)
        (Real.exp_nonneg _) (sq_nonneg _)
    _ ≤ 1 := by
      rw [hexp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      dsimp [Ωsq, gammaFrequencyCutoffSq]
      norm_num
      linarith only [Real.log_nonneg hB]

/-- For order at most `βt` at peak size `t³`, the squared cutoff grows at
most linearly in `t`. -/
theorem gammaFrequencyCutoff_le_scale {D K β t : ℝ} {k : ℕ}
    (hD : 1 ≤ D) (hK : 0 ≤ K) (ht : 1 ≤ t) (hk : (k : ℝ) ≤ β * t) :
    gammaFrequencyCutoffSq D K (t ^ 3) k ≤ (640 + 8 * Real.log D + 8 * K * β) * t := by
  have ht₀ : 0 < t := by linarith
  have hlog : Real.log (t ^ 3) ≤ 3 * t := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos ht₀]
  have hconst : 400 + 8 * Real.log D ≤ (400 + 8 * Real.log D) * t := by
    have hcoef : 0 ≤ 400 + 8 * Real.log D := by linarith [Real.log_nonneg hD]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hcoef
  unfold gammaFrequencyCutoffSq
  nlinarith only [hconst, hlog, mul_le_mul_of_nonneg_left hk hK]

/-- On a band whose squared cutoff is linear in the scale, a relative
perturbation of order `t⁻²` changes the Fourier exponent by order `t⁻¹`. -/
theorem scaled_poisson_frequency_exponent_le {s t Ωsq L δ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hΩ : 0 ≤ Ωsq) (hΩle : Ωsq ≤ L * t)
    (hδ : |s - 1| ≤ δ / t ^ 2) :
    max 0 (1 - s⁻¹) * Ωsq ≤ L * δ / t := by
  have hratio : 1 - s⁻¹ = (s - 1) / s := by field_simp
  have hnear : max 0 (1 - s⁻¹) ≤ |s - 1| := by
    refine max_le (abs_nonneg _) ?_
    rw [hratio]
    by_cases h1 : 1 ≤ s
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact div_le_self (sub_nonneg.mpr h1) h1
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans (abs_nonneg _)
  have hδ₀ : 0 ≤ δ / t ^ 2 := (abs_nonneg _).trans hδ
  calc
    _ ≤ (δ / t ^ 2) * (L * t) := mul_le_mul (hnear.trans hδ) hΩle hΩ hδ₀
    _ = _ := by field_simp [ht.ne']

run_cmd do
  for result in #[``gammaFrequencyCutoff_tail, ``gammaFrequencyCutoff_le_scale,
      ``scaled_poisson_frequency_exponent_le] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
