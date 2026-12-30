import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.Defs
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.CitedInputs
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaCube
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaC1
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaSandwich
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaDist
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.PropCert
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaGauss
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.TheoremVS
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.TheoremR1

/-!
# Sum-Rate Optimality of Gaussian Berger–Tung Coding for Vector–Scalar Gaussian Sources
# via Explicit Dual Certificates

Guarded entry module for `paper/vector-gaussian-sum-rate-certificates/main.tex`.

## Paper-to-Lean correspondence

* **Lemma 1 (`lem:gauss`)**:
  - Attainment of Gaussian minimum: `gaussianProgram_exists_globalMinimizer`
  - Infimum over nonsingular test channels equals `R_BT`: `RBT_strict_eq_RBT`
  - `R_sum ≤ R_BT` (given Berger–Tung achievability): `Rsum_le_RBT`
  - Every local minimizer is a KKT point: `isKKT_of_isLocalMinimizer`
* **Lemma 2 (`lem:wc`)**: `CITED` from Wang–Chen (IEEE T-IT 60(9):5533–5552, 2014, Def. 2 & Thm. 5),
  packaged as the explicit hypothesis `WangChenOuterBound` in `CitedInputs.lean` (with non-vacuity
  `wangChenOuterBound_nonvacuous`).
* **Proposition 1 (`prop:cert`)**:
  - Dual certificate implies `Z ∈ 𝓩(Σ)` and `Ψ_Z(D + ε I) ≥ f(B) - ε tr(L)`: `dualCert_psiZ_ge`
  - Sum-rate tightness `R_sum = R_BT = (1/2) f(B)` and global optimality: `dualCert_sumRate_optimal`
* **Lemma 3 (`lem:sandwich`)**:
  - Part (a) Gram condition implies dual certificate: `exists_dualCert_of_gram_lt`
  - Part (b) `d₂ = 1` lens condition implies Gram condition & certificate:
    `exists_gram_lt_of_lens`, `exists_dualCert_of_lens`
* **Lemma 4 (`lem:c1`)**:
  - `‖c₁‖ < 1` for all normalized KKT data: `dotProduct_c1_lt_one`, `specNorm_c1_lt_one`,
    `vecNorm_c1_lt_one`
* **Lemma 5 (`lem:cube`)**:
  - Exact cubic factorization `1 - g_s(ℓ) = (1 - s)² (1 - s ℓ)³ / (1 - s + s² ℓ) > 0`:
    `one_sub_gS_eq`, `one_sub_gS_pos`
  - `f_s(ℓ) = g_s(ℓ) - 4 s (1 - s) ℓ ≤ g_s(ℓ)` and `< 1`: `fS_eq_gS_sub`, `fS_le_gS`,
    `gS_lt_one`, `fS_lt_one`
  - `δ(σ) < 1`: `deltaSigma_lt_one`
* **Lemma 6 (`lem:dist`)**:
  - Ellipsoid characterization `𝒱 = c₁ + √m₂ M₁^{1/2} 𝔹`: `mem_VSet_iff_ellipsoid`
  - Point-to-ellipsoid distance `dist(2C, 𝒱) ≤ δ(σ) < 1`: `exists_mem_VSet_dist_le_deltaSigma`
* **Theorem 1 (`thm:vs`)**:
  - Vector–scalar sum-rate optimality (`d₂ = 1` and `d₁ = 1`) and every KKT point is global:
    `theorem_vector_scalar_d2`, `theorem_vector_scalar_d1`
* **Theorem 2 (`thm:r1`)**:
  - Rank-one cross-covariance with `B₂ ≻ 0` or `B₁ ≻ 0`:
    `theorem_rankOne_of_B2_posDef`, `theorem_rankOne_of_B1_posDef`
  - Sufficient condition `D₂ ≺ Cov(X₂ | X₁) = (A₂₂)⁻¹`:
    `posDef_B2_of_D2_lt_condCov`, `theorem_rankOne_of_D2_lt_condCov`
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if resultNamespace.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
