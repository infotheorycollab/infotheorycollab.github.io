import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B2Velocity
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Bernstein
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B3Q14
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B3Q310
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B3Q25
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Barrier

/-!
# An explicit multi-step converse for information velocity over BSC tandems

Entry module for the paper `paper/information-velocity-bsc-tandem/`. Ledger:

* Lemma 1 (`lem:primal`, dual-op ⇒ primal form): `primal`; its conditional form used in
  Step 1 of Theorem 1 is `cond_primal`.
* Theorem 1 (`thm:b-step-converse`): `b_step_converse` (strong converse with constants
  `C, c`), `velocity_le` (`v_m ≤ v_B`), with the intermediate steps `tandem_rec`
  (Step 1–2 recursion), `exp_induction`/`exists_lam` (Step 3) and `succ_le` (Step 4).
* Theorem 2 (`thm:b2-converse`):
  - (1) `dualOp_two`, `weights_b2`, `vB_b2_eq`, `velocity_le_vub2`, `b2_strong_converse`;
  - (2) `Rfun_le_Rub`, `Rfun_rep`, `Rfun_phase`;
  - (3) `vub2_third`, `one_sub_vub2`, `rho_tendsto`.
* Corollary 1 (`cor:slope`): `cor_slope`.
* Proposition 1 (`prop:barrier`, barrier for the weights): `beta_barrier`, `beta_barrier'`;
  - (i) `vB2_barrier`, `vub2_optimal`;
  - (ii) `vB_barrier`, `vB_barrier_quad`;
  - (iii) `one_sub_vB2_le`.
* Theorem 3 (`thm:b3`): `not_dualOp_rep3_Q14`, `not_dualOp_rep3_Q310`, `not_dualOp_rep3_Q25`
  with `etaRep_Q14`, `etaRep_Q310`, `etaRep_Q25`.
* Appendix A (Bernstein certificate, `R(·; 1) ≤ 16/7`): `Ppoly_nonneg`, `Rfun_a1_eta1`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Lean in
run_cmd do
  for result in [
      -- Lemma 1
      ``primal, ``cond_primal,
      -- Theorem 1
      ``tandem_rec, ``exp_induction, ``exists_lam, ``succ_le, ``b_step_converse, ``velocity_le,
      -- Theorem 2
      ``dualOp_two, ``weights_b2, ``vB_b2_eq, ``vub2_lt, ``velocity_le_vub2,
      ``b2_strong_converse, ``Rfun_le_Rub, ``Rfun_rep, ``Rfun_phase, ``vub2_third,
      ``one_sub_vub2, ``rho_zero, ``rho_tendsto,
      -- Corollary 1
      ``cor_slope,
      -- Proposition 1
      ``beta_barrier, ``beta_barrier', ``vB2_barrier, ``vub2_optimal, ``vB_barrier,
      ``vB_barrier_quad, ``one_sub_vB2_le,
      -- Theorem 3
      ``etaRep_Q14, ``etaRep_Q310, ``etaRep_Q25,
      ``not_dualOp_rep3_Q14, ``not_dualOp_rep3_Q310, ``not_dualOp_rep3_Q25,
      -- Appendix A
      ``Ppoly_nonneg, ``Rfun_a1_eta1] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.InformationVelocityBscTandem
