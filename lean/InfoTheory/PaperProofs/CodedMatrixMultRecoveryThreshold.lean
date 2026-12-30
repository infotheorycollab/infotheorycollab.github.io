import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Achiev
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Norm
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Elim
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.StrassenRigidity
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.SymBlockObstruction
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.PolyObstruction
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.ChainAndVosper
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.CitedInputs
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Segre
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem3
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem4
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Geometric

/-!
# Optimal Recovery Threshold for Coded Matrix Multiplication

Machine-checked formalization of the numbered results of
`paper/coded-matrix-mult-recovery-threshold/main.tex`.

- `Defs`: Definition 1 (`LinearCodedScheme`, `HasBlockRecoveryThreshold`), Eq. (4)
  (`HasRecoveryThreshold`) and their equivalence, `optThresholdFinite`, `optThreshold`,
  and **Lemma 1** (dimension collapse and zero-set bound).
- `Theorem222Achiev`: Entangled Polynomial schemes for `(2,2,2)` (`K ≤ 9`) and `(2,3,2)`
  (`K ≤ 14`) over every infinite field.
- `Theorem222Norm`, `Theorem222Elim`: **Theorem 1** (`K*_F(2,2,2) = 9` over every infinite field;
  no scheme with `N ≥ 127` has threshold `≤ 8` over any field).
- `CitedInputs`: the published theorems assumed as explicit hypotheses, each with a proved
  instance: `BilinearRank222GeSeven` (Winograd; Hopcroft–Kerr), `DeGrooteUniqueness`
  (de Groote 1978, factorwise isotropy form), `SegreLinearSectionComponents` (Segre degree +
  refined Bézout), `LinearVosperBSZ` (Bachoc–Serra–Zémor 2017, Thm. 33).
- `Segre`: **Theorem 2** (a) finite-`N` equivalence and (b) function-field reduction, from
  `SegreLinearSectionComponents`.
- `Geometric`: **Theorem 2(c)** (`K*` equals the least `dim span(Z)` over irreducible admissible `Z`;
  `≤` over every field) and **Corollary 1** (for `(2,2,2)` every such `Z` spans `≥ 9` dimensions).
- `StrassenRigidity`: **Lemma 2** (Strassen rank-1 rigidity in every characteristic), the naive
  8-worker scheme and the Wang–Duursma `(N = 9, K = 8)` scheme.
- `Theorem3`: **Theorem 3** (`K*_F(2,2,2;N) ≥ 8` for `N ≥ 8`, `K*_F(2,2,2;8) = 8`,
  `K*_F(2,2,2;9) = 8`, transition point `N_max ∈ [9,126]`) and the finite-field remark.
- `SymBlockObstruction`: **Proposition 1** (symmetric block obstruction, all characteristics).
- `ChainAndVosper`: **Lemma 4** (chain decomposition), **Lemma 3(a)** (linear Cauchy–Davenport),
  Lemma 3(b) for `n = 2`, and the Strassen-block rank bound `R_F(2,p₂,2) ≤ ⌈7p₂/2⌉`.
- `Theorem4`: **Theorem 4** (`K* ≥ p₁p₂ + p₂p₃`, fixed-`N` and uniform) and **Corollary 2**.
- `PolyObstruction`: **Theorem 5** and **Corollary 3** (univariate polynomial obstruction).
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The coded-matrix-mult axiom guard found no theorems."
  logInfo m!"Coded matrix multiplication axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
