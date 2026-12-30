import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Profile
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.StateParams
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Opt
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.WeightedAlg
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.HighInr
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.TSAttain
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.TSAsymp
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.SuVariance
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.CitedInputs
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm2Cor
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.NoiseCoupling

/-!
# Exact finite-SNR capacities of the Gaussian carbon-copying channel

Paper: `paper/carbon-copying-dirty-paper/main.tex`.

This module collects the machine-checked real-analytic statements of the paper:

* Lemma 1 (`lem:F-props`): `FK_continuousOn`, `FK_strictAntiOn`, `FK_zero`, `FK_of_ge`,
  `FK_two_eq_F2`, `bBeta_chain`, `gBeta_eq_dBeta_iff`, `bBeta_eq_gBeta_iff`.
* Lemma 2 (`lem:opt`): `PhiK_saddle`, `PhiK_ge`, `PhiK_eq_at`, `LambdaK_opt`.
* Lemma 3 (`lem:noise-coupling`): `lem3_noise_coupling`, `C0Joint_eq_C0`, `errLawJoint_eq`
  (`NoiseCoupling`; the capacity with an arbitrary joint noise law, independent of the inputs and
  with marginals `N(0, σₖ² Iₙ)`, equals `C₀`; non-vacuity `hasGaussianMarginals_indep`).
* Lemma 4 (`lem:weighted-alg`): `weighted_cov_identities`, `Dfun_le_rhoStar`,
  `weightedRHS_min`, `weightedRHS_rhoStar`, `kappaStar_qmax`, `kappaStar_qmax_neg_one`,
  `geometric_choice`.
* Lemma 5 (`lem:high-inr`): `uStar_mem`, `uStar_eq`, `one_add_uStar_div`, `maxmin_le`,
  `maxmin_at_uStar`, `finiteQ1_objective_le`, `deltaQ_tendsto`.
* Proposition 1 (`prop:ts`): `Rts_attained`, `Rbcdpc_gt_Rts`, `gap_tendsto`.
* Proposition 2 (`prop:su`), variance step: `su_var_Y2`, `su_var_gap`, `su_rate`.
* The analytic cores of Theorem 1 (`thm:equal-var`) and Corollary 1 (`cor:ts-region`):
  `equalVar_saddle_value`, `equalVar_ts_optimal_iff`, `tsRegion_value`.

Operational layer (channel model, codes, achievable rates and `C₀` in `OpModel`):

* Theorem 1 (`thm:equal-var`), converse: `thm1_converse` (every achievable rate is at most
  `F_K(d_K)`, any `K ≥ 2`, via Fano, the genie `(A, L)`, conditional KL superadditivity, the
  orthogonal rotation onto `𝟙/√K` and Gaussian reference measures); capacity `C₀ = F_K(d_K)`:
  `thm1_C0`, with the achievability as the disclosed hypothesis `Thm1Achievability`
  (`CitedInputs`, non-vacuity `thm1Achievability_zero_instance`).
* Theorem 2(2)–(3) (`thm:weighted`), weighted-genie converse: `thm2_rate_le_core`,
  `thm2_weighted`, `thm2_weighted_neg_one` (`C₀ ≤ weightedRHS` for every `ρ ∈ (-1,1]`, and
  `C₀ ≤ B(κ, q)`), `thm2_F_bBeta` (`C₀ ≤ F(b_β)`), `thm2_gm` (`C₀ ≤ F(g_β)` when `g_β ≥ N`).
* Corollary 1 (`cor:ts-region`), first inclusion: `cor_ts_optimal`, with time-shared Costa coding
  as the disclosed hypothesis `TSAchievability`.

Not formalized: the achievability proofs of Appendix B (finite-alphabet quantization and
multivariate covering), Theorem 2(1), and the entropy-power-inequality converses of Theorem 3
and Proposition 2.
-/

open Real Set

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- Theorem 1, analytic core: for statistically equivalent states with `r = Q(1-β) > 0`, the
converse saddle value `Φ_K(q*, ρ*)` and the achievable value `Λ_K(d_K, t*)` coincide and equal
`F_K(d_K)`, `d_K = (K-1)Q(1-β)/K`. -/
theorem equalVar_saddle_value {K : ℕ} {P N Q β : ℝ} (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N)
    (hQ : 0 < Q) (hβ : β < 1) :
    PhiK K P N (min (Q * (1 - β)) (K * (P + N)))
        (min 1 (min (Q * (1 - β)) (K * (P + N)) / (K * N)))
      = FK K P N (((K : ℝ) - 1) / K * (Q * (1 - β))) ∧
    LambdaK K P N (((K : ℝ) - 1) / K * (Q * (1 - β)))
        (min P (max 0 ((((K : ℝ) - 1) / K * (Q * (1 - β))) / ((K : ℝ) - 1) - N)))
      = FK K P N (((K : ℝ) - 1) / K * (Q * (1 - β))) := by
  have hr : 0 < Q * (1 - β) := mul_pos hQ (by linarith)
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  refine ⟨(PhiK_saddle hK hP hN hr).2.2, (LambdaK_opt hK hP hN ?_).2⟩
  positivity

/-- `F_K(d)` equals the time-sharing value `1/(2K) log₂(1 + P/N)` iff `d ≥ (K-1)T`
(for `d ≥ 0`). -/
theorem FK_eq_ts_iff {K : ℕ} {P N d : ℝ} (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) (hd : 0 ≤ d) :
    FK K P N d = 1 / (2 * (K : ℝ)) * logb 2 (1 + P / N) ↔ ((K : ℝ) - 1) * (P + N) ≤ d := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have h1 := K_sub_one_pos hK
    have hc : 0 ≤ ((K : ℝ) - 1) * (P + N) := by positivity
    have := FK_strictAntiOn hK hP hN ⟨hd, hlt.le⟩ ⟨hc, le_rfl⟩ hlt
    rw [FK_of_ge hK hP hN le_rfl, ← h] at this
    exact lt_irrefl _ this
  · exact FK_of_ge hK hP hN

/-- Theorem 1(4), analytic core: time-sharing is optimal iff `Q(1-β) ≥ K(P+N)`. -/
theorem equalVar_ts_optimal_iff {K : ℕ} {P N Q β : ℝ} (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N)
    (hQ : 0 < Q) (hβ : β ≤ 1) :
    FK K P N (((K : ℝ) - 1) / K * (Q * (1 - β))) = 1 / (2 * (K : ℝ)) * logb 2 (1 + P / N)
      ↔ (K : ℝ) * (P + N) ≤ Q * (1 - β) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  have hr : 0 ≤ Q * (1 - β) := mul_nonneg hQ.le (by linarith)
  rw [FK_eq_ts_iff hK hP hN (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Corollary 1, analytic core: `F(g) = ¼ log₂(1 + P/N)` whenever `g ≥ P + N`. -/
theorem tsRegion_value {P N g : ℝ} (hP : 0 < P) (hN : 0 < N) (hg : P + N ≤ g) :
    F2 P N g = 1 / 4 * logb 2 (1 + P / N) := by
  rw [← FK_two_eq_F2 hP hN (by linarith)]
  have := FK_of_ge (K := 2) (le_refl 2) hP hN (d := g) (by norm_num; linarith)
  rw [this]; norm_num

run_cmd do
  let results : Array Lean.Name := #[
    ``FK_continuousOn, ``FK_strictAntiOn, ``FK_zero, ``FK_of_ge, ``FK_two_eq_F2,
    ``bBeta_chain, ``gBeta_eq_dBeta_iff, ``bBeta_eq_gBeta_iff,
    ``PhiK_saddle, ``PhiK_ge, ``PhiK_eq_at, ``LambdaK_opt,
    ``weighted_cov_identities, ``Dfun_le_rhoStar, ``weightedRHS_min, ``weightedRHS_rhoStar,
    ``kappaStar_qmax, ``kappaStar_qmax_neg_one, ``geometric_choice,
    ``uStar_mem, ``uStar_eq, ``one_add_uStar_div, ``ratio_eq, ``maxmin_le, ``maxmin_at_uStar,
    ``finiteQ1_objective_le, ``deltaQ_tendsto,
    ``Rts_attained, ``Rbcdpc_gt_Rts, ``Rts_ge_harm, ``Rts_le_max, ``gap_tendsto,
    ``su_var_Y2, ``su_var_gap, ``su_rate,
    ``equalVar_saddle_value, ``FK_eq_ts_iff, ``equalVar_ts_optimal_iff, ``tsRegion_value,
    ``thm1_converse, ``thm1_capacity, ``thm1_C0, ``thm1Achievability_zero_instance,
    ``thm1Achievability_consistent, ``codeW_info_bound, ``thm2_rate_le_core, ``thm2_weighted,
    ``thm2_weighted_neg_one, ``thm2_gm, ``thm2_F_bBeta, ``thm2_gm_rate, ``cor_ts_optimal,
    ``tsAchievability_zero_instance, ``errLawJoint_eq, ``errProbJoint_eq, ``C0Joint_eq_C0,
    ``lem3_noise_coupling, ``hasGaussianMarginals_indep]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
