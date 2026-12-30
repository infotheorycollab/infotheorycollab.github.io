import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.ActivePoint
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.OverlapConverse
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.SignedCountAchievability

/-!
# Paper Proofs: Communication-Constrained Closeness Testing

This module formalizes all numbered results of
`paper/comm-constrained-closeness-testing/main.tex` under namespace
`InfoTheory.PaperProofs.CommConstrainedClosenessTesting`:

- **Theorem 1** (`theorem_main`): Uniform NI/SI characterization and collapse
  across all `k ≥ 3`, `ε ∈ (0, 1)`, `ℓ ∈ [1, log₂ k)` with `c₀ = 2.4 × 10⁻⁶`, `C₀ = 8.04 × 10⁷`.
- **Corollary 1** (`corollary_central`): Uniform centralized closeness testing
  across all `k ≥ 2`, `ε ∈ (0, 1)` with `c₀ = 2.4 × 10⁻⁶`, `C₀ = 8.04 × 10⁷`.
- **Lemma 1** (`lemma_poisson_env`, in `PoissonEnv.lean`): Poisson repeat-count envelope.
- **Theorem 2** (`theorem_ni_ub_comm`, `theorem_ni_ub_central`, in `SignedCountAchievability.lean`):
  Non-interactive signed-count achievability (`ℓ`-bit and centralized).
- **Lemma 2** (`lemma_active_increment`, `lemma_active_increment_sharp`, in `ActivePoint.lean`):
  Active-point potential increment bound.
- **Theorem 3** (`theorem_si_comm_lb`, `theorem_si_comm_lb_fixed`, `theorem_si_comm_lb_var`,
  `theorem_si_comm_lb_central`, in `ActivePoint.lean`): General SI communication converse
  and fixed-length, variable-length, and centralized specializations.
- **Lemma 3** (`lemma_poisson_chi2`, `hasSum_lemma_poisson_chi2`, in `PoissonChi2.lean`):
  4D Poisson mixture chi-square identity.
- **Theorem 4** (`theorem_overlap_lb_valid`, in `OverlapConverse.lean`):
  Centralized overlap-sensitive converse `n > c₀ · B(k, ε)`.
-/

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- Helper: `c0 ≤ 1 / 72 < 1 / 51` and `c0 ≤ 1 / 42`. -/
private lemma c0_le_inv72 : c0 ≤ 1 / 72 := by unfold c0; norm_num
private lemma c0_le_inv42 : c0 ≤ 1 / 42 := by unfold c0; norm_num

/-- **Theorem 1 (Uniform NI/SI Characterization and Collapse)**:
    For every integer `k ≥ 3`, every `ε ∈ (0, 1)`, and every `ℓ ∈ [1, log₂ k)`:
    `c₀ · max(A(k, ε, ℓ), B(k, ε)) < n^*_SI(k, ε, 2^{⌊ℓ⌋+1}-1) ≤ n^*_SI(k, ε, 2^{⌊ℓ⌋})
     ≤ n^*_NI(k, ε, 2^{⌊ℓ⌋}) ≤ C₀ · max(A(k, ε, ℓ), B(k, ε))`,
    with `c₀ = 2.4 × 10⁻⁶` and `C₀ = 8.04 × 10⁷`. -/
theorem theorem_main {k : ℕ} (hk : 3 ≤ k) {ε ℓ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < Real.log (k : ℝ) / Real.log 2) :
    c0 * max (scaleA k ε ℓ) (scaleB k ε) < (nStarSI k ε (varBudget ℓ) : ℝ) ∧
    nStarSI k ε (varBudget ℓ) ≤ nStarSI k ε (fixedBudget ℓ) ∧
    nStarSI k ε (fixedBudget ℓ) ≤ nStarNI k ε (fixedBudget ℓ) ∧
    (nStarNI k ε (fixedBudget ℓ) : ℝ) ≤ C0 * max (scaleA k ε ℓ) (scaleB k ε) := by
  have hk2 : 2 ≤ k := by omega
  -- 1. Existence of valid fixed-length NI tester (Theorem 2)
  rcases theorem_ni_ub_comm hk hε0 hε1 hℓ1 hℓk with ⟨n0, hn0_le, hn0_val⟩
  have hne_NI : ({ n : ℕ | ValidNI k ε (fixedBudget ℓ) n }).Nonempty := ⟨n0, hn0_val⟩
  have hne_SI_fix : ({ n : ℕ | ValidSI k ε (fixedBudget ℓ) n }).Nonempty :=
    ⟨n0, hn0_val.toValidSI⟩
  have hbud_le : fixedBudget ℓ ≤ varBudget ℓ := by
    unfold fixedBudget varBudget
    have h1 : 1 ≤ 2 ^ Nat.floor ℓ := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega
  have hSI_mono : ∀ {L1 L2 n : ℕ}, L1 ≤ L2 → ValidSI k ε L1 n → ValidSI k ε L2 n := by
    intro L1 L2 n hL ⟨Y, inst, hY, π, hval⟩
    exact ⟨Y, inst, le_trans hY hL, π, hval⟩
  have hne_SI_var : ({ n : ℕ | ValidSI k ε (varBudget ℓ) n }).Nonempty :=
    ⟨n0, hSI_mono hbud_le hn0_val.toValidSI⟩
  -- 2. Upper bound on `nStarNI`
  have hNI_ub : (nStarNI k ε (fixedBudget ℓ) : ℝ) ≤ C0 * max (scaleA k ε ℓ) (scaleB k ε) := by
    have hle : nStarNI k ε (fixedBudget ℓ) ≤ n0 := Nat.sInf_le hn0_val
    have hcast : (nStarNI k ε (fixedBudget ℓ) : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hle
    exact le_trans hcast hn0_le
  -- 3. Monotonicity chain `nStarSI(var) ≤ nStarSI(fixed) ≤ nStarNI(fixed)`
  have hSI_le_NI : nStarSI k ε (fixedBudget ℓ) ≤ nStarNI k ε (fixedBudget ℓ) :=
    nStarSI_le_nStarNI hne_NI
  have hSI_var_le_fix : nStarSI k ε (varBudget ℓ) ≤ nStarSI k ε (fixedBudget ℓ) := by
    unfold nStarSI
    exact csInf_le_csInf (OrderBot.bddBelow _) hne_SI_fix
      (fun n hn => hSI_mono hbud_le hn)
  -- 4. Lower bound on `nStarSI(var)`: `nStarSI` is attained by a valid variable-length SI tester!
  have hvar_valid : ValidSI k ε (varBudget ℓ) (nStarSI k ε (varBudget ℓ)) :=
    Nat.sInf_mem hne_SI_var
  have hlb_A : c0 * scaleA k ε ℓ < (nStarSI k ε (varBudget ℓ) : ℝ) := by
    have h1 := theorem_si_comm_lb_var hk hε0 hε1 hℓ1 hvar_valid
    have hA_nn : 0 ≤ scaleA k ε ℓ := by unfold scaleA; positivity
    have hle : c0 * scaleA k ε ℓ ≤ (1 / 72 : ℝ) * scaleA k ε ℓ :=
      mul_le_mul_of_nonneg_right c0_le_inv72 hA_nn
    exact lt_of_le_of_lt hle h1
  have hlb_B : c0 * scaleB k ε < (nStarSI k ε (varBudget ℓ) : ℝ) :=
    theorem_overlap_lb_valid hk2 hε0 hε1 hvar_valid.toValidCentral
  have hlb_max : c0 * max (scaleA k ε ℓ) (scaleB k ε) < (nStarSI k ε (varBudget ℓ) : ℝ) := by
    have hc0 : 0 ≤ c0 := by unfold c0; norm_num
    rw [mul_max_of_nonneg _ _ hc0]
    exact max_lt hlb_A hlb_B
  exact ⟨hlb_max, hSI_var_le_fix, hSI_le_NI, hNI_ub⟩

/-- **Corollary 1 (Uniform Centralized Closeness Testing)**:
    For every integer `k ≥ 2` and every `ε ∈ (0, 1)`:
    `c₀ · max(√k / ε², B(k, ε)) < n^*_central(k, ε) ≤ C₀ · max(√k / ε², B(k, ε))`,
    with `c₀ = 2.4 × 10⁻⁶` and `C₀ = 8.04 × 10⁷`. -/
theorem corollary_central {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    c0 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) < (nStarCentral k ε : ℝ) ∧
    (nStarCentral k ε : ℝ) ≤ C0 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) := by
  -- 1. Upper bound via Theorem 2 (centralized)
  rcases theorem_ni_ub_central hk hε0 hε1 with ⟨n0, hn0_le, hn0_val⟩
  have hne : ({ n : ℕ | ValidCentral k ε n }).Nonempty := ⟨n0, hn0_val⟩
  have hub : (nStarCentral k ε : ℝ) ≤ C0 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) := by
    have hle : nStarCentral k ε ≤ n0 := Nat.sInf_le hn0_val
    have hcast : (nStarCentral k ε : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hle
    exact le_trans hcast hn0_le
  -- 2. Lower bound via Theorem 3(2) + Theorem 4
  have hval : ValidCentral k ε (nStarCentral k ε) := Nat.sInf_mem hne
  have hlb_sk : c0 * (Real.sqrt (k : ℝ) / ε ^ 2) < (nStarCentral k ε : ℝ) := by
    have h3 := theorem_si_comm_lb_central hk hε0 hε1 hval
    have hlt : Real.sqrt (k : ℝ) / (42 * ε ^ 2) < (nStarCentral k ε : ℝ) :=
      lt_trans h3.1 h3.2
    have hrew : Real.sqrt (k : ℝ) / (42 * ε ^ 2) = (1 / 42 : ℝ) * (Real.sqrt (k : ℝ) / ε ^ 2) := by ring
    rw [hrew] at hlt
    have hle : c0 * (Real.sqrt (k : ℝ) / ε ^ 2) ≤ (1 / 42 : ℝ) * (Real.sqrt (k : ℝ) / ε ^ 2) :=
      mul_le_mul_of_nonneg_right c0_le_inv42 (by positivity)
    exact lt_of_le_of_lt hle hlt
  have hlb_B : c0 * scaleB k ε < (nStarCentral k ε : ℝ) :=
    theorem_overlap_lb_valid hk hε0 hε1 hval
  have hlb : c0 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) < (nStarCentral k ε : ℝ) := by
    have hc0 : 0 ≤ c0 := by unfold c0; norm_num
    rw [mul_max_of_nonneg _ _ hc0]
    exact max_lt hlb_sk hlb_B
  exact ⟨hlb, hub⟩

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.CommConstrainedClosenessTesting
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
