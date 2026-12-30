import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Converse
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Horizon
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Padding
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Dichotomy
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.PureSlack

/-!
# Unbounded uniform regularization horizon for qubit channels

Entry module for the manuscript on the qubit regularization horizon.

* `kernelState_add_le_env` — Lemma 2 (two-matrix reduction), environment form:
  `S(A) + Σ_x d_x S(τ_x) ≤ S(E)` for `k` uses of `Z_p ∘ X_q`, from concavity of conditional
  entropy (`ConditionalEntropyConcave`, Lieb–Ruskai 1973, the single cited input).
* `hypercube_twoMatrixData`, `logdet_quadratic_reduction`, `logdetConst_lt` — Lemma 3 with
  `E = (2/3)e^{9/2} + e^8/4 + e^{25/2}/2 + 1 < 1.35·10^5`.
* `le_converse_gen`, `ensemble_converse_gen` — Theorem 1 for a general credit `(γ, u)`.
* `converse_general` — Theorem 1 for `𝒩_{δ,γ}` with any admissible credit `(γ, u)`.
* `info_le_quad_minus_L`, `tunedShortBlockBounds_of_concavity` — assembly at `γ = 8`,
  `u = 2^{-24}`.
* `not_statement_of_concavity` — the uniform-horizon statement fails for qubit channels,
  given the cited input.
* `theorem3_part1`, `theorem3_part3`, `theorem3_part4`, `theorem3_part4_diverges` — Theorem 3
  (every `j ≤ k`, the blocklength window, the superadditivity ratio), via `Horizon.lean`.
* `coherentInfoN_eq_famInfo` — the Core coherent information as `S(Tr_R Ω) - S(Ω)`.
* `coherentInfoRegN_padCh`, `quantumCapacity_padCh` — Lemma 4 (dimension padding).
* `exact_horizon_iff`, `quantumCapacity_eq_zero_of_min_eq_one`, `padded_gap`,
  `padded_horizon_gt`, `padded_ratio` — Theorem 4.
* `pure_slack` — Proposition 2, given the strict pinching inequality (`PinchingStrict`).

Cited inputs (named `Prop`s in `CitedInputs.lean`, carried as explicit hypotheses):
`ConditionalEntropyConcave` (Lieb–Ruskai) and `PinchingStrict` (Klein's inequality).
-/

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitUniformHorizonSharp QubitRepetition

/-- **Theorem 3(1)**, every `1 ≤ j ≤ k`, given concavity of conditional entropy. -/
theorem theorem3_part1 (hcite : ConditionalEntropyConcave) {k : ℕ} (hk : 0 < k) {j : ℕ}
    (hj : 0 < j) (hjk : j ≤ k) :
    7 / 500 * (2 ^ 35 : ℝ)⁻¹ / k ≤
      quantumCapacity (tunedPauli (deltaK k) (deltaK_pos hk) (deltaK_le hk)) -
        coherentInfoRegN (tunedPauli (deltaK k) (deltaK_pos hk) (deltaK_le hk)) j := by
  rw [← deltaK_gap_eq hk]
  exact gap_all_le (tunedShortBlockBounds_of_concavity hcite) hk hj hjk

/-- **Theorem 3(3)**, given concavity of conditional entropy. -/
theorem theorem3_part3 (hcite : ConditionalEntropyConcave) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹) :
    (∀ j : ℕ, 0 < j → (7 / 500 : ℝ) * δ ^ 2 ≤ coherentInfoRegN (tunedPauli δ hδ hδ') j →
        (2 ^ 35 : ℝ)⁻¹ / δ ^ 2 < j) ∧
      0 < repetitionBlock 2 δ ∧
      (7 / 500 : ℝ) * δ ^ 2 < coherentInfoRegN (tunedPauli δ hδ hδ') (repetitionBlock 2 δ) :=
  blocklength_window (tunedShortBlockBounds_of_concavity hcite) hδ hδ'

/-- **Theorem 3(4)**, quantitative form, given concavity of conditional entropy. -/
theorem theorem3_part4 (hcite : ConditionalEntropyConcave) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹) {k : ℕ} (hk : 0 < k) (hz : 4 * (k : ℝ) * δ ^ 2 ≤ z₀) :
    7 * Real.log 2 / 1000 * coherentInfoRegN (tunedPauli δ hδ hδ') k ≤
      8 * ratioConst * ((k : ℝ) * δ ^ 2) * Real.log (1 / ((k : ℝ) * δ ^ 2)) *
        quantumCapacity (tunedPauli δ hδ hδ') :=
  ratio_bound (tunedShortBlockBounds_of_concavity hcite) hδ hδ' hk hz

/-- **Theorem 3(4)**, divergence, given concavity of conditional entropy. -/
theorem theorem3_part4_diverges (hcite : ConditionalEntropyConcave) {k : ℕ} (hk : 0 < k) {M : ℝ}
    (hM : 0 < M) :
    ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹), δ ≤ δ₀ →
      M * coherentInfoRegN (tunedPauli δ hδ hδ') k ≤ quantumCapacity (tunedPauli δ hδ hδ') :=
  ratio_diverges (tunedShortBlockBounds_of_concavity hcite) hk hM

end InfoTheory.PaperProofs.QubitUnboundedHorizon

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitUnboundedHorizon.conditionalEntropyConcave_single,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.kernelState_add_le_env,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.biasedPauli_power_apply,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.biasedPauli_power_compApply,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.tauState_mat,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.overlap_inputEnsemble,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.hypercube_twoMatrixData,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.entropy_gap_le,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.logdet_quadratic_reduction,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.logdetConst_lt,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.le_converse_gen,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.ensemble_converse_gen,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.info_le_quad_minus_L,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.converse_general,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.tunedShortBlockBounds_of_concavity,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.not_statement_of_concavity,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.pinchingStrict_plus,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.converseBound_mono,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.converseBound_at_z₀_lt,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.rate_lt,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.gap_all_le,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.blocklength_window,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.ratio_bound,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.ratio_diverges,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.theorem3_part1,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.theorem3_part3,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.theorem3_part4,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.theorem3_part4_diverges,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoN_eq_famInfo,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.famInfo_isometry,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.famInfo_one_col,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoN_padCh_embed,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoN_padCh_le,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoRegN_padCh,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.quantumCapacity_padCh,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoRegN_nonneg',
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.quantumCapacity_eq_zero_of_min_eq_one,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.gapConst_gt,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.padded_gap,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.padded_horizon_gt,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.padded_ratio,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.exact_horizon_iff,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.coherentInfoN_zeroState,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.output_zeroState,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.tauState_zeroState_entropy,
      ``InfoTheory.PaperProofs.QubitUnboundedHorizon.pure_slack] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
