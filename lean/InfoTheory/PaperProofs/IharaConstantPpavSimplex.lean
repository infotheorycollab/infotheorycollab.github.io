import Lean
import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.MainTheorems

/-!
# The PPAV Tsfasman–Vlăduţ Simplex and Sharp Drinfeld–Vlăduţ Bound Over Every Prime Power

Guarded top-level verification module re-exporting and axiom-auditing every stated lemma,
proposition, theorem, and corollary of the manuscript:
- **Lemma 1** (`lemma_euler_integrality`, `lemma_euler_quotient`, `lemma_euler_prefix_matching`)
- **Lemma 2** (`lemma_prefix`)
- **Lemma 3** (`lemma_congruences_eventually`, `lemma_congruences`)
- **Lemma 4** (`lemma_diag_kernel_C1`, `lemma_diag_kernel_mean`)
- **Lemma 5** (`lemma_rouche`)
- **Proposition 1** (`proposition_T_strip`, `proposition_T_biholomorphic`)
- **Proposition 2** (`proposition_estimates`, `proposition_estimates_disk`,
  `proposition_estimates_interval`, `proposition_estimates_growth`)
- **Theorem 1** (`theorem_main_prefix`)
- **Theorem 2** (`theorem_simplex`)
- **Corollary 1** (`corollary_dv_sharp`)
- **Non-vacuity of cited arithmetic-geometry model** (`ppavModel_nonempty`)

The `run_cmd` guard at the end verifies that every listed declaration depends **only** on the
three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

open Lean in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.ppavModel_nonempty,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_euler_integrality,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_euler_quotient,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_euler_prefix_matching,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.mobius_tail_positivity,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_T_strip,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_T_biholomorphic,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_diag_kernel_C1,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_diag_kernel_mean,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_estimates_disk,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_estimates_interval,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_estimates_growth,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.proposition_estimates,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_rouche,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_prefix,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_congruences,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.lemma_congruences_eventually,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.fejer_inequality,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.theorem_main_prefix,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.theorem_simplex,
    ``InfoTheory.PaperProofs.IharaConstantPpavSimplex.corollary_dv_sharp
  ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Declaration {decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
