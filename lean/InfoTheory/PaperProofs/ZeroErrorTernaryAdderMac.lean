import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Constants
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.BinaryCertData
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.BinaryConverse
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Converse
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Stability
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.LowerTower
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.SmallN

/-!
# Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel

Top-level entry module re-exporting all formalized results and verifying via `run_cmd`
that every theorem in `InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac` depends solely
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Lemma 1 (`binary_adder_converse`): `C_0^{(2)} ≤ 1.481`
- Theorem 1(a) (`ternary_reduction_bound`, `ternary_strict_separation_of_binary`):
  four-way symmetrization + mask-revelation reduction and `C_0^{(2)} < 3/2 → C_0^{(3)} < C_Sh^{(3)}`
- Theorem 1(b) (`ternary_unconditional_converse`): `C_0^{(3)} ≤ 2.27137 < C_Sh^{(3)}`
- Theorem 2(a) (`gibbs_pinsker_ternary`, `shannonEntropy_conv3_eq_Csh3_iff`,
  `linear_stability_ternary`): Gibbs–Pinsker identity, unique maximizers, and `c_0 = 1/8` stability
- Theorem 2(b) (`even_support_corner_converse`, `even_support_corner_akkn`):
  even-support corner reduction and `< 2.226834 < C_Sh^{(3)}` via Austrin et al. (2018)
- Lemma 2 (`unitStep_lifting`) + monotonicity (`winPoly_eval_one_mono`, `liftAllow_coeff_mono`)
- Theorem 3(a) (`adaptive_splitting_6_3`): two-level adaptive interval splitting at `(6, 3)`
- Theorem 4 (`maxUDProduct_three_one`, `maxUDProduct_three_two`, `maxUDProduct_three_three_ge`,
  `maxUDProduct_three_five_ge`, `non_attainment_le_three`, `isUD_hyperoctAct`).
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
