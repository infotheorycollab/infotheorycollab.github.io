import Mathlib

/-!
# Variance identities in the proof of Proposition `prop:su`

`U = X + αS₂` with `α = P/(P+σ₂²)`, `X ~ N(0,P)`, independent states of variances `Q₁, Q₂`.
Linear-Gaussian conditional variances are `Var(U) - Cov(U,Y)²/Var(Y)`.
-/

open Real

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

section
variable {P s1 s2 Q1 Q2 : ℝ}

/-- Costa's identity: `Var(U | Y₂) = Pσ₂²/(P+σ₂²)`, where `Var(U) = P + α²Q₂`,
`Cov(U, Y₂) = P + αQ₂`, `Var(Y₂) = P + Q₂ + σ₂²`. -/
theorem su_var_Y2 (hP : 0 < P) (hs2 : 0 < s2) (hQ2 : 0 ≤ Q2) :
    let α := P / (P + s2)
    P + α ^ 2 * Q2 - (P + α * Q2) ^ 2 / (P + Q2 + s2) = P * s2 / (P + s2) := by
  intro α
  have h1 : 0 < P + s2 := by positivity
  have h2 : 0 < P + Q2 + s2 := by positivity
  simp only [α]
  field_simp
  ring

/-- The variance gap of Proposition `prop:su`:
`Var(U|Y₂) - Var(U|Y₁) = P²[(P+σ₂²)² - (P+σ₁²+Q₁)(P+σ₂²+Q₂)] / ((P+σ₁²+Q₁)(P+σ₂²)²)`,
with `Var(U|Y₁) = P + α²Q₂ - P²/(P+σ₁²+Q₁)`. -/
theorem su_var_gap (hP : 0 < P) (hs1 : 0 < s1) (hs2 : 0 < s2) (hQ1 : 0 ≤ Q1) :
    let α := P / (P + s2)
    P * s2 / (P + s2) - (P + α ^ 2 * Q2 - P ^ 2 / (P + s1 + Q1)) =
      P ^ 2 * ((P + s2) ^ 2 - (P + s1 + Q1) * (P + s2 + Q2)) /
        ((P + s1 + Q1) * (P + s2) ^ 2) := by
  intro α
  have h1 : 0 < P + s2 := by positivity
  have h2 : 0 < P + s1 + Q1 := by positivity
  simp only [α]
  field_simp
  ring

/-- Under condition (su-cond) the cleaner receiver's conditional variance is no larger, and
both receivers support `½ log₂(P / Var(U|Y₂)) = ½ log₂(1 + P/σ₂²)`. -/
theorem su_rate (hP : 0 < P) (hs1 : 0 < s1) (hs2 : 0 < s2) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2)
    (hcond : (P + s1 + Q1) * (P + s2 + Q2) ≤ (P + s2) ^ 2) :
    (P + (P / (P + s2)) ^ 2 * Q2 - P ^ 2 / (P + s1 + Q1) ≤ P * s2 / (P + s2)) ∧
    1 / 2 * logb 2 (P / (P * s2 / (P + s2))) = 1 / 2 * logb 2 (1 + P / s2) := by
  constructor
  · have h := su_var_gap (Q2 := Q2) hP hs1 hs2 hQ1
    simp only at h
    have : 0 ≤ P ^ 2 * ((P + s2) ^ 2 - (P + s1 + Q1) * (P + s2 + Q2)) /
        ((P + s1 + Q1) * (P + s2) ^ 2) := by
      apply div_nonneg
      · apply mul_nonneg (by positivity); linarith
      · positivity
    linarith
  · congr 2
    field_simp
    ring

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
