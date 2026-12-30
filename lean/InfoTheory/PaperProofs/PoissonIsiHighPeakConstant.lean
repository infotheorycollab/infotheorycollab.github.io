import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Main

/-!
# The high-peak capacity constant of the two-tap Poisson channel with intersymbol interference

The outputs are independent given the inputs, with `Y_t ~ Pois(λ0 + p0 X_t + p1 X_{t-1})` and
`0 ≤ X_t ≤ A`.  Let `ρ` be the eigenvalue of the kernel `(p0 y + p1 x)^{-1/2}` on `[0,1]` that has
a positive continuous eigenfunction.  The capacity is
`(1/2) log A + log (max(p0,p1) ρ) - (1/2) log (2 π e) + o(1)` nats per use.
-/

-- Fail the build if an exported theorem uses anything beyond the standard axioms.
open Lean Elab Command in
run_cmd do
  let names : Array Name := #[
    `exists_isPerronRoot, `isPerronRoot_unique, `perron_le_of_Kop_le, `le_perron_of_le_Kop,
    `PerronPair.anti, `perronRoot_zero, `perronRoot_scale, `perronRoot_anti, `perronRoot_symm,
    `perronRoot_lt, `le_perronRoot, `poissonEntropy_ge, `sqrtError_le, `step_test, `step_cost,
    `capN_ge, `normalizer, `Params.tsum_wP_le, `Params.neg_log_wP_le, `Params.capN_le_param,
    `capN_le_rate, `capFree_swap, `capFree_le_capN, `capN_le_capFree, `capN_dominant,
    `Params.tsum_wt_le, `path_test, `capacity_bounds, `capacity_uniform, `capacity_limit,
    `capacity_penalty, `kappa_memoryless, `penalty_pos, `penalty_le, `penalty_mono, `penalty_scale]
  for n in names do
    let full := `InfoTheory.PaperProofs.PoissonIsiHighPeakConstant ++ n
    unless (← getEnv).contains full do throwError "missing theorem {full}"
    for ax in ← liftCoreM (collectAxioms full) do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{full} depends on the non-standard axiom {ax}"
