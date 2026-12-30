import InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.CitedInputs
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PrelimStruct
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SupportingLine
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.TernaryCounterexample
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.BeyondRhoOne
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.AcyclicRub
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionDuality
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvEquivalence
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SubcriticalExact
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.TiltedSlope
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionAttainment
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionConverse
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvComplete
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SubcriticalComplete
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.StatementBridges
import Lean.Util.CollectAxioms

/-!
# Low-Rate Error Exponents of Binary-Input DMCs: Supporting-Line Geometry,
# Acyclic Agreement-Tilted Bounds, and Gilbert–Varshamov Equivalence

Top-level entry point and standard-axiom guard for the Lean 4 formalization of the paper
`dmc-low-rate-error-exponent`.

## Module Map

1. `DmcBinaryExpurgationSingleLetter` (imported, already kernel-verified):
   - **Proposition 1(1), eq. (6):** Uniform input optimality for the one-letter and block objectives.
2. `DmcLowRateErrorExponentSupport.Defs` & `CitedInputs`:
   - Shared channel, exponent, and distance definitions; explicit hypothesis structures for cited
     published theorems (Gallager 1965/1968 achievability & Thm. 5.6.3; Sion 1958 / Csiszár 1995
     minimax & Slater duality).
3. `DmcLowRateErrorExponentSupport.PrelimStruct`:
   - **Proposition 1(1)** (`exSet_eq_b_dGV`, `exSet_eq_az_sub_R`, `prop1_expurgated_eval`):
     closed-form evaluation of `e_z(R) = b δ_GV(R)` on `(0, s_W]` and `a_z - R` on `[s_W, a_z]`.
   - **Proposition 1(2)** (`prop1_closed_form_2x2`):
     closed-form `A_W(ρ)` for every `2 × 2` channel.
4. `DmcLowRateErrorExponentSupport.SupportingLine`:
   - **Lemma 1** (`lem_g_monotone`): monotonicity of `g_r`.
   - **Lemma 2** (`lem_hu_monotone`, `hyperbolic_identity`): comonotonicity of `h_u`.
   - **Theorem 1** (`thm_supporting_line_bounds`, `thm_supporting_line_strict`,
     `thm_supporting_line_deriv`): Global Supporting-Line Theorem at `ρ = 1`.
5. `DmcLowRateErrorExponentSupport.TernaryCounterexample`:
   - **Theorem 2** (`thm2_W3_unique_minimizer`, `AW_W3_one`, `thm2_W3_no_supporting_line`):
     strict failure of the supporting-line inequality for the `3 × 3` channel `W_3`,
     proved directly in Lean via exact rational power bounds.
6. `BeyondRhoOne`, `TiltedOptimality`, and `TiltedSlope`:
   - **Proposition 2** (`tilted_laws_of_minimizer`, `tilted_laws_realizable_at_minimizer`,
     `tilted_supportingLine_slope`, `prop2_canonical_weight_eliminates_q`): realizable tilted laws
     at an interior minimizing bias, exact supporting slope, and canonical elimination of the bias.
7. `PartitionDuality`, `PartitionBounds`, `PartitionAttainment`, `PartitionConverse`, and `DistanceUpper`:
   - **Lemma 3(1)** (`partition_duality_of_overlap`, `gp_attained`, `partition_dual_max_attained`):
     constant-composition duality with attained extrema.
   - **Lemma 3(2)** (`lem_sgb_finite_partition`, `lem_E_plus_le_Esp`,
     `same_branch_straight_line_of_list`): SGB finite-partition straight-line converse.
   - **Proposition 3** (`distSandwich_of_overlap`): both sides of the minimum-distance sandwich
     for `E_-(W, R)` and `E_+(W, R)`.
8. `GvEquivalence`, `GvDistanceLower`, and `GvComplete`:
   - **Theorem 3** (`thm3_critical_rate_ordering`, `thm3_Er_eq_az_sub_R`, `thm3_high_rate_exact`,
     `same_branch_gap_bound`, `gv_reliability_equivalence`, `gv_tightness_implies_reliability`):
     critical-rate ordering, high-rate exactness, same-branch gap bound, and Gilbert–Varshamov
     equivalence for the liminf and limsup.
9. `DmcLowRateErrorExponentSupport.AcyclicRub`:
   - **Lemma 4** (`lem_acyclic_bonferroni`): height-integral acyclic Bonferroni inequality.
   - **Theorem 4** (`thm_acyclic_rub`): acyclic agreement-tilted sub-distance energy bound.
10. `SubcriticalExact` and `SubcriticalComplete`:
   - **Theorem 5** (`truncatedKrawtchouk_of_overlap`, `subcritical_upper_bound`,
     `subcritical_exact_R1`, `thm5_unweighted_dominance_full`): truncated Krawtchouk converse,
     subcritical upper bound, exact reliability on `[R₁, C(W))`, and unweighted dominance.
11. `StatementBridges` and `DistanceUpper`:
   - **Proposition 1(1)** (`prop1_extended`, `prop1_extended_finite`, `prop1_extended_infinite`,
     `prop1_extended_eval`): exact block reduction and both finite and infinite regimes.
   - Attainment of the Gallager maximum, continuity of the Hölder weight, and the exact
     limit formulations of the reliability and distance branches.
-/

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.DmcLowRateErrorExponent
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
