import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Endpoint

/-! Explicit numerical error budgets for the time and lag grids.
Use inverse natural powers to represent the mesh sizes. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Real

noncomputable def lag (T : ℝ) := (T^24)⁻¹
noncomputable def cell (T : ℝ) := (T^56)⁻¹
noncomputable def roundMesh (T : ℝ) := lag T / T

theorem sqrt_cell {T : ℝ} (ht : 0 < T) : √(cell T) = (T^28)⁻¹ := by
  unfold cell
  rw [Real.sqrt_inv, show T^56 = (T^28)^2 by ring, Real.sqrt_sq (by positivity)]

theorem lower_grid {T : ℝ} (ht : 2 ≤ T) :
    2*√(cell T)/lag T + 2000*T^2*(lag T)^(1/5:ℝ) ≤ 10^6/T^2 := by
  have hp : 0 < T := by linarith
  have hu : 1 ≤ T := by linarith
  have hpow : (lag T)^(1/5:ℝ) ≤ (T^4)⁻¹ := by
    unfold lag
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hp.le]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    conv_lhs => rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  rw [sqrt_cell hp]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 2000*T^2)) _)
  unfold lag
  field_simp
  nlinarith

theorem rounding_charge {T : ℝ} (ht : 2 ≤ T) :
    log (2 * exp 1 * (4 + 2*√T / roundMesh T)) ≤ 12 + 26 * log T := by
  have hp : 0 < T := by linarith
  have hu : 1 ≤ T := by linarith
  have hs : √T ≤ T := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le, by nlinarith⟩
  have he : 4 + 2*√T / roundMesh T ≤ 6*T^26 := by
    unfold roundMesh lag
    rw [show 2*√T / ((T^24)⁻¹/T) = 2*√T*T^25 by field_simp]
    have h26 : 1 ≤ T^26 := one_le_pow₀ hu
    linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 25)]
  apply le_trans (Real.log_le_log (by unfold roundMesh lag; positivity)
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*exp 1)))
  rw [show 2*exp 1*(6*T^26) = 12*exp 1*T^26 by ring,
    log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_exp, log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

theorem upper_grid {T : ℝ} (ht : 2 ≤ T) :
    log (2 * exp 1 * (4 + 2*√T / roundMesh T)) / T +
      (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*T^2)) + √T/T^2 ≤
      (40+30*log T)/T := by
  have hp : 0 < T := by linarith
  have hu : 1 ≤ T := by linarith
  have hs : √T ≤ T := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le, by nlinarith⟩
  have hterm : (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*T^2)) ≤ 6/T := by
    rw [sqrt_cell hp]
    unfold roundMesh lag
    have h1 : (T^24)⁻¹/T + 2*(T^28)⁻¹ ≤ 3/T^25 := by
      field_simp
      nlinarith [one_le_pow₀ (n := 3) hu]
    have h2 : 1/(T^24)⁻¹ + 1/(2*T^2) ≤ 2*T^24 := by
      field_simp
      linarith [one_le_pow₀ (n := 26) hu]
    apply le_trans (mul_le_mul h1 h2 (by positivity) (by positivity))
    field_simp
    norm_num
  have hlast : √T/T^2 ≤ 1/T := by field_simp; exact hs
  have hlog := div_le_div_of_nonneg_right (rounding_charge ht) hp.le
  apply le_trans (add_le_add (add_le_add hlog hterm) hlast)
  field_simp
  linarith [log_nonneg hu]

run_cmd do
  for result in #[``sqrt_cell, ``lower_grid, ``rounding_charge, ``upper_grid] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
