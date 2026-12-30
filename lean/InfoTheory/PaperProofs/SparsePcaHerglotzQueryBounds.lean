import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.PolynomialOrbit
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ScanLimit
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ScalarGaussian
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.VectorHerglotz
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.DyadicEnvelope
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ExteriorWedge
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.TruncatedRotation
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ShiftMoments
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.RectangularPhase
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.MovingSpan
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.CircularVariation
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.NonAdaptiveTV
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.MainTV

/-! Complete unconditional formal proofs for the sparse PCA Herglotz paper.

* Theorem 1(1): `herglotz_scalar_gaussian` (Support/ScalarGaussian.lean).
* Theorem 1(2): `herglotz_vector_gaussian` (Support/VectorHerglotz.lean).
* Lemma 1: `dyadic_envelope` (Support/DyadicEnvelope.lean), with its zero-set
  hypothesis discharged unconditionally by `polynomialZeroSetNull_holds`
  (Support/MovingSpan.lean).
* Lemma 2: `shift_cov_contraction`, `lemma2_shift_moments` (Support/ShiftMoments.lean).
* Lemma 3: `lemma3_moving_span` (Support/MovingSpan.lean, using Support/ExteriorWedge.lean).
* Lemma 4: `lemma4_circular_variation` (Support/CircularVariation.lean, using Support/TruncatedRotation.lean).
* Theorem 2: `theorem2_step1_nonadaptive` (Support/NonAdaptiveTV.lean) and
  `theorem2_main_tv` (Support/MainTV.lean).
* Corollary 1: `corollary1_lambda_div_p_le_M_cube`, `corollary1_tv_bound_tendsto_zero`
  (Support/RectangularPhase.lean), and `corollary1_indistinguishability` (Support/MainTV.lean).
* Proposition 1: `scan_typeI`, `scan_typeII`, `signedScan_error_tendsto_zero`
  (Support/ScanLimit.lean). -/

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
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

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
