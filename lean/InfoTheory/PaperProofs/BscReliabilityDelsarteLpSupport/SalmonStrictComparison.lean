import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.MrrwSecondBound

/-! # Comparing the Salmon rate with Burnashev's threshold -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

/-- Alrabiah–Guruswami (46), with the feasible pairs in the strict error domain. -/
def maskedMixedQubitRate (δ : ℝ) : ℝ :=
  sInf ((fun uv : ℝ × ℝ =>
    let (u, v) := uv
    let A := min 1 (((u ^ 2 - v ^ 2) ^ 2 + 2 * δ * u ^ 2 * (1 + u)) /
      (u ^ 2 * (1 - v ^ 2) + v ^ 2 * (u + v ^ 2)))
    1 + mrrwEntropy (u ^ 2) - mrrwEntropy A - mrrwEntropy (v ^ 2)) ''
      {uv | 0 ≤ uv.2 ∧ uv.2 ≤ uv.1 ∧ uv.1 ≤ 1 ∧
        uv.2 ^ 2 * (uv.1 ^ 2 - uv.2 ^ 2) < 2 * δ * uv.1 ^ 2 * (1 - uv.2 ^ 2)})

/-- Explicit cited inputs for the strict comparison, from Salmon's Theorem 1.1
and Proposition 5.5 and Alrabiah–Guruswami's 2MQC construction and Proposition 26. -/
structure SalmonCqComparisonInput (J : ℝ → ℝ) : Prop where
  /-- Apply the Delsarte bound for pairs with strict PGM error cutoff to the
  2MQC family, using the continuity argument leading to Corollary 24. -/
  delsarte_upper : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), J δ ≤ maskedMixedQubitRate δ
  strict_improvement : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), maskedMixedQubitRate δ < MRRW2 δ

/-- The strict comparison holds on the full open distance range. -/
theorem salmon_J_lt_MRRW (J : ℝ → ℝ) (cq : SalmonCqComparisonInput J)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    J δ < min (MRRW1 δ) (MRRW2 δ) := by
  rw [min_eq_right (mrrw2_le_mrrw1 (Ioo_subset_Icc_self hδ))]
  exact (cq.delsarte_upper δ hδ).trans_lt (cq.strict_improvement δ hδ)

/-- At the BSC tilt, the strict comparison lowers the old rate. -/
theorem salmon_J_lt_burnashev_threshold (J : ℝ → ℝ) (cq : SalmonCqComparisonInput J)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    J (qParam (zBSC p)) < burnashevThreshold p := by
  have hz₀ := zBSC_pos hp.1 (hp.2.trans (by norm_num))
  have hz₁ := zBSC_lt_one hp.1 hp.2
  exact salmon_J_lt_MRRW J cq ⟨qParam_pos hz₀, qParam_lt_half hz₀ hz₁⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``mrrw2_le_mrrw1, ``salmon_J_lt_MRRW, ``salmon_J_lt_burnashev_threshold] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
