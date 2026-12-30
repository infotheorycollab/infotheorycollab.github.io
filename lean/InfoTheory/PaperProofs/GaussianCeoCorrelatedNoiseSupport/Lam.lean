import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Face

/-!
# The genie shift constant `Λ = √((1 + r)/(1 - r))`

`½ log₂ Λ = g₀(r) = ¼ log₂ ((1 + r)/(1 - r))`.  We record the identities `Λ² (1 - r) = 1 + r`,
`((1 - r) Λ)² = 1 - r²` and the bounds `Λ ≥ 1`, `Λ ≥ 2` for `r ≥ 3/5`, `Λ (1 - r²) ≥ 1` for
`r ≤ 3/5`.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `Λ(r) = √((1 + r)/(1 - r))`. -/
def Lam (r : ℝ) : ℝ := Real.sqrt ((1 + r) / (1 - r))

variable {r : ℝ}

lemma Lam_pos (hr0 : 0 < r) (hr1 : r < 1) : 0 < Lam r :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

lemma Lam_sq (hr1 : r < 1) (hr0 : 0 < r) : Lam r ^ 2 = (1 + r) / (1 - r) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

lemma Lam_sq_mul (hr0 : 0 < r) (hr1 : r < 1) : Lam r ^ 2 * (1 - r) = 1 + r := by
  rw [Lam_sq hr1 hr0]; field_simp

lemma one_le_Lam (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ Lam r := by
  have h := Lam_sq_mul hr0 hr1
  have hp := Lam_pos hr0 hr1
  nlinarith

lemma one_lt_Lam (hr0 : 0 < r) (hr1 : r < 1) : 1 < Lam r := by
  have h := Lam_sq_mul hr0 hr1
  have hp := Lam_pos hr0 hr1
  nlinarith

/-- `((1 - r) Λ)² = 1 - r²`. -/
lemma sigma_sq (hr0 : 0 < r) (hr1 : r < 1) : ((1 - r) * Lam r) ^ 2 = 1 - r ^ 2 := by
  have h := Lam_sq_mul hr0 hr1
  nlinarith

lemma two_le_Lam (hr0 : 0 < r) (hr1 : r < 1) (h35 : 3 / 5 ≤ r) : 2 ≤ Lam r := by
  have h := Lam_sq_mul hr0 hr1
  have hp := Lam_pos hr0 hr1
  nlinarith

/-- For `r ≤ 3/5`, `Λ (1 - r²) ≥ 1` since `Λ² (1 - r²)² = (1 + r)³ (1 - r) ≥ 1`. -/
lemma one_le_Lam_alpha (hr0 : 0 < r) (hr1 : r < 1) (h35 : r ≤ 3 / 5) :
    1 ≤ Lam r * (1 - r ^ 2) := by
  have h := Lam_sq_mul hr0 hr1
  have hp := Lam_pos hr0 hr1
  have hsq : (Lam r * (1 - r ^ 2)) ^ 2 = (1 + r) ^ 3 * (1 - r) := by
    have : (Lam r * (1 - r ^ 2)) ^ 2 = Lam r ^ 2 * (1 - r) * ((1 + r) ^ 2 * (1 - r)) := by ring
    rw [this, h]; ring
  have hge : 1 ≤ (1 + r) ^ 3 * (1 - r) := by
    nlinarith [mul_pos hr0 hr0, mul_pos (mul_pos hr0 hr0) hr0]
  have hpos : 0 ≤ Lam r * (1 - r ^ 2) := mul_nonneg hp.le (by nlinarith)
  nlinarith

/-- `-½ log₂ (x / Λ) = -½ log₂ x + ½ log₂ Λ`. -/
lemma neg_half_log2_div {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    (-(1 / 2)) * log2 (x / L) = (-(1 / 2)) * log2 x + (1 / 2) * log2 L := by
  rw [show x / L = x * L⁻¹ from div_eq_mul_inv x L, log2_mul' hx (inv_pos.mpr hL), log2_inv']; ring

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
