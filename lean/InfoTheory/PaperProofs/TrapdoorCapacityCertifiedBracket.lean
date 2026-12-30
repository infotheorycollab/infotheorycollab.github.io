import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Channel
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WindowDual
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Joining
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Duality
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.StationaryProcess
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.MeanErgodic
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.DivBoundMain
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Convergence
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Birch
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ZeroRunFull
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ReversalAndExcessMis
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVar
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.IsolatedPair
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.TripleKernel
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.CitedInputs
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WitnessAndComparison
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ComparisonAndPropagation
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.NonMarkovA
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.NonMarkovBC

/-!
# Finite-Order Markov Inputs Do Not Achieve the Capacity of the Trapdoor Channel

Top-level entry module collecting and guarding all formalized results for Blackwell's
trapdoor channel without feedback:

- **Lemma 1 (`lem:belief`)**: `lemma_belief_prob`, `lemma_belief_condEntropy`, `lemma_belief_inputLaw`
- **Lemma 2 (`lem:window`)**: `lemma_window_dual`, `C_TD_le_rho_k`, `C_TD_le_rho_k_star`
- **Lemma 3 (`lem:joining`)**: `lemma_joining_single_entropy`, `lemma_joining_single_mismatch`,
  `lemma_joining_multi_block`, `lemma_joining_F_upper`
- **Lemma 4 (`lem:duality`)**: `lemma_duality_max`, `lemma_duality_flow_le_F`
- **Theorem 1 (`thm:convergence`)**: `thm_convergence` (combining `thm_convergence_a`,
  `thm_convergence_b`, `StationaryJointProcess.excess_entropy_bound`,
  `thm_convergence_c_full_support`, `thm_convergence_c_unique`)
- **Lemma 5 (`lem:zerorun`)**: `lemma_zerorun`
- **Lemma 6 (`lem:reversal`)**: `lemma_reversal_pair`, `lemma_reversal_triple`,
  `lemma_reversal_triple_doubly_stochastic`
- **Lemma 7 (`lem:localvar`)**: `lemma_localvar_singleton`, `lemma_localvar_pair`,
  `lemma_localvar_triple`
- **Proposition 1 (`prop:pair`)**: `prop_isolated_pair`
- **Lemma 8 (`lem:triplekernel`)**: `lemma_triple_tail_identity`
- **Lemma 9 (`lem:inverse`)**: `lemma_local_inverse`
- **Proposition 2 (`prop:witness`, analytic extensions & tail sums)**: `prop_witness_analytic`,
  `prop_witness_residual_sum` (conditional on `WitnessFiniteSquareCert`, certified in exact
  big-integer arithmetic by `code/verify_triples.py`)
- **Lemma 10 (`lem:comparison`)**: `lemma_comparison`
- **Theorem 2 (`thm:nonmarkov`)**: `thm_nonmarkov` (combining `thm_nonmarkov_a`,
  `thm_nonmarkov_b`, `thm_nonmarkov_b_sSup`, `thm_nonmarkov_c`, `thm_nonmarkov_c_limsup`)
- **Theorem 3 (`thm:upper`, analytic reduction)**: `thm_upper_from_cert` (conditional on
  `UpperBoundCert`, certified by `code/referee_verify_upper.py` and `code/certify_dual.py`)
- **Lemma 11 (`lem:birch`)**: `lemma_birch_lower_bound`
- **Theorem 4 (`thm:lower`, analytic reduction)**: `thm_lower_from_cert` (conditional on
  `LowerBoundCert`, certified by `code/referee_certify_lower.py`)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-- **Theorem 1 (`thm:convergence`, Window-dual convergence and optimal output structure)**:
Bundled statement of parts (a), (b), and (c). -/
theorem thm_convergence :
    (∀ (k : ℕ) (hk : 2 ≤ k), 0 ≤ rho_k_star k (by omega) - C_TD ∧ rho_k_star k (by omega) - C_TD ≤ 5 / (k : ℝ)) ∧
    (∃ P : StationaryJointProcess, P.statRate = C_TD ∧ P.toSpace ∈ Set.extremePoints ℝ stationarySet) ∧
    (∀ P Q : StationaryJointProcess, P.statRate = C_TD → Q.statRate = C_TD →
      ∀ n : ℕ, 1 ≤ n → P.outDist n = Q.outDist n) ∧
    (∀ P : StationaryJointProcess, P.statRate = C_TD →
      ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → Bool, 0 < (P.outDist n).pmf y) ∧
    (∀ P : StationaryJointProcess, P.statRate = C_TD →
      ∀ k : ℕ, 1 ≤ k → 0 ≤ shannonEntropy (P.outDist k) - (k : ℝ) * P.outEntropyRate ∧
        shannonEntropy (P.outDist k) - (k : ℝ) * P.outEntropyRate ≤ 5) := by
  refine ⟨fun k hk => thm_convergence_a hk, thm_convergence_b, ?_, ?_, ?_⟩
  · intro P Q hP hQ n hn
    exact thm_convergence_c_unique P Q hP hQ n hn
  · intro P hP n hn y
    exact thm_convergence_c_full_support hn P hP y
  · intro P hP k hk
    exact P.excess_entropy_bound hP hk

/-- **Proposition 2 (`prop:witness`, analytic extensions and global tail-sum bound)**:
Given the finite-square exact integer certificate `cert : WitnessFiniteSquareCert`, all
pointwise inequalities (`eq:wit_range`–`eq:wit_Lpos`) extend analytically to all `(i, j) ∈ ℕ²`
and the global residual sum satisfies `∑_{i, j ≥ 1} e_{ij} < 4 × 10^{-14}` (`eq:wit_res`). -/
theorem prop_witness_analytic (cert : WitnessFiniteSquareCert) :
    (∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ cert.W_hat i j ∧ cert.W_hat i j < 28) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → 0.45 < KTripleT cert.W_hat i j ∧ KTripleT cert.W_hat i j < 28) ∧
    (∀ i j, 5 ≤ i → 4 ≤ j → 0.30 < cert.W_hat i j) ∧
    (∀ i j, 5 ≤ i → 1 ≤ j → |KTripleT cert.W_hat i j - z_pair j| < 0.07) ∧
    (z_pair 1 + 0.007 < KTripleT cert.W_hat 7 1) ∧
    (∀ i, 5 ≤ i →
      0.069 < tripleLambda (KTripleT cert.W_hat) i 2 ∧
      0.069 < tripleLambda (KTripleT cert.W_hat) i 3) ∧
    (Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) p.1 p.2 else 0) ∧
      (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) p.1 p.2 else 0) <
        4 * (10 : ℝ) ^ (-14 : ℤ)) := by
  have hZ := Z_hat_bounds_all cert
  refine ⟨fun i j hi hj => W_hat_range_all cert i j hi hj,
    hZ.1,
    fun i j hi hj => W_hat_pos_all cert i j hi hj,
    hZ.2,
    cert.Z_7_1_gap,
    fun i hi => L_hat_pos_all cert i hi,
    prop_witness_residual_sum cert⟩

/-- **Theorem 2 (`thm:nonmarkov`, Non-optimality of all finite-order Markov inputs)**:
Bundled statement of parts (a), (b), and (c) conditional on the finite-square witness
certificate `cert : WitnessFiniteSquareCert`. -/
theorem thm_nonmarkov (cert : WitnessFiniteSquareCert) :
    (∀ (r : ℕ) (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
      (markovStationaryProcess κ π hπ).statRate < C_TD) ∧
    (∀ r : ℕ, sSup { R : ℝ | ∃ (κ : MarkovKernel r) (π : ProbDist (JointState r))
        (hπ : IsJointStationary κ π), R = (markovStationaryProcess κ π hπ).statRate } < C_TD) ∧
    (∀ (r : ℕ) (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool),
      Filter.limsup
        (fun n : ℕ => (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n)))
        Filter.atTop < C_TD) :=
  ⟨fun _ κ π hπ => thm_nonmarkov_a cert κ π hπ,
   fun r => thm_nonmarkov_b_sSup cert r,
   fun _ κ π₀ s₀ => thm_nonmarkov_c_limsup cert κ π₀ s₀⟩

/-- **Theorem 3 (`thm:upper`, analytic reduction)**:
Any certified window-16 dual pair `(ℓ, h)` with `ρ_{16}(ℓ, h) = bound` implies `C_TD ≤ bound`. -/
theorem thm_upper_from_cert {bound : ℝ} (cert : UpperBoundCert bound) :
    C_TD ≤ bound := by
  rw [← cert.rho_eq]
  exact C_TD_le_rho_k (by omega) cert.ℓ cert.h

/-- **Theorem 4 (`thm:lower`, analytic reduction)**:
Any certified order-7, `N = 20` Birch lower bound `bound ≤ H(Y_{20} | Y_1^{19}, Z_0) - μ`
implies `bound ≤ C_TD`. -/
theorem thm_lower_from_cert {bound : ℝ} (cert : LowerBoundCert bound) :
    bound ≤ C_TD :=
  le_trans cert.birch_ge (lemma_birch_lower_bound cert.κ cert.π cert.hπ 20 (by omega))

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### Standard-Axiom Guard -/

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let headline : List Lean.Name := [
    -- Lemma 1 (lem:belief)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.C_n_symm,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_belief_prob,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_belief_condEntropy,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_belief_inputLaw,
    -- Lemma 2 (lem:window)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_window_dual,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.C_TD_le_rho_k,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.C_TD_le_rho_k_star,
    -- Lemma 3 (lem:joining)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_joining_single_entropy,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_joining_single_mismatch,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_joining_multi_block,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.C_n_tendsto_C_TD,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_joining_F_upper,
    -- Lemma 4 (lem:duality)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_duality_max,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_duality_flow_le_F,
    -- Theorem 1 (thm:convergence)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_convergence_a,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_convergence_b,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.StationaryJointProcess.excess_entropy_bound,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_div_bound,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_convergence_c_full_support,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.extremePoint_isOutputMeanErgodic,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_convergence_c_unique,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_convergence,
    -- Lemma 5 (lem:zerorun)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_zerorun,
    -- Lemma 6 (lem:reversal)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_reversal_pair,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_reversal_triple,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_reversal_triple_doubly_stochastic,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.excess_mismatch_singleton,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.excess_mismatch_pair,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.excess_mismatch_triple,
    -- Lemma 7 (lem:localvar)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_localvar_singleton,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_localvar_pair,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_localvar_triple,
    -- Proposition 1 (prop:pair)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.K2_inverse,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.prop_isolated_pair,
    -- Lemma 8 (lem:triplekernel)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_triple_tail_identity,
    -- Lemma 9 (lem:inverse)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_local_inverse,
    -- Proposition 2 (prop:witness)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.prop_witness_residual_sum,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.prop_witness_analytic,
    -- Lemma 10 (lem:comparison)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_comparison,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.no_triple_kkt_solution,
    -- Theorem 2 (thm:nonmarkov)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov_a,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov_b,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov_b_sSup,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov_c,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov_c_limsup,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_nonmarkov,
    -- Theorem 3 (thm:upper)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.upperBoundCert_nonvacuous,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_upper_from_cert,
    -- Lemma 11 (lem:birch)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lemma_birch_lower_bound,
    -- Theorem 4 (thm:lower)
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.lowerBoundCert_nonvacuous,
    ``InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket.thm_lower_from_cert
  ]
  for result in headline do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
  -- Also audit EVERY public theorem in the `InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket` namespace
  let env ← Lean.getEnv
  let pfx := `InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
  for (name, cinfo) in env.constants.toList do
    if pfx.isPrefixOf name && !name.isInternal then
      match cinfo with
      | .thmInfo _ =>
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter fun ax => !allowed.contains ax
        unless extra.isEmpty do
          throwError "{name} depends on disallowed axioms: {extra}"
      | _ => pure ()
