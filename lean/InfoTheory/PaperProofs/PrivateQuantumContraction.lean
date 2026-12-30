import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.Defs
import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.FidelityContraction
import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.FisherUmegaki
import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.PetzOrderTwo
import Lean

/-!
Axiom-guarded entry module for the paper
"Contraction of Relative Entropy and Fisher Information Under Quantum Local Differential Privacy".

Every main theorem, proposition, and supporting lemma formalized in the
`PrivateQuantumContractionSupport` modules is checked below to depend only
on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.PaperProofs.PrivateQuantumContraction

run_cmd do
  for result in #[
      -- Preliminaries & binary randomized response channel (Section II)
      ``isPurePrivate_imp_projDiameter,
      ``crossRatio_le_exp_diam,
      ``adjoint_projDiameter_bound,
      ``exists_support_isometry,
      ``restrict_to_output_support,
      ``binaryRRChannel_isPurePrivate,
      ``binaryRRChannel_exactProjDiameter,
      -- Theorem 1 (Fidelity & order-1/2 sandwiched Rényi contraction + sharpness, Section III)
      ``twoByTwo_cosh_bound,
      ``intersecting_intervals_fidelity_bound,
      ``fidelity_contraction_projDiameter_posDef,
      ``fidelity_contraction_projDiameter,
      ``fidelity_contraction_purePrivate,
      ``fidelity_contraction_sharp_projDiameter,
      ``fidelity_contraction_sharp_purePair,
      ``sandwichedRenyiHalf_contraction_purePrivate,
      ``sandwichedRenyiHalf_universal_coeff_eq,
      -- Theorem 2 (Symmetric monotone Fisher metrics & Umegaki contraction + sharpness, Section IV)
      ``fidelity_second_order_expansion,
      ``fisher_GA_contraction,
      ``petzReverseChannel_projDiameter,
      ``fisher_GH_contraction,
      ``inv_cKernel_eq_interp,
      ``fisher_cs_contraction,
      ``fisher_integral_contraction,
      ``inv_logMean_eq_cKernel_integral,
      ``fisher_BKM_contraction,
      ``umegakiRelEnt_eq_bkm_integral,
      ``umegaki_contraction_posDef,
      ``negVonNeumannNat_convex,
      ``umegakiRelEnt_isometry_conj,
      ``umegaki_contraction_projDiameter,
      ``umegaki_contraction_purePrivate,
      ``metricG_integral_sharp_projDiameter,
      ``umegaki_sharp_projDiameter,
      -- Theorem 3 (Petz order-2 nonlinear privacy curve & universal coefficient, Section V)
      ``gCurve_concaveOn,
      ``binaryRR_classical_chiSq_le,
      ``petzChiSq_attains_gCurve,
      ``polytope_two_support_decomp,
      ``petzChiSq_variational_le,
      ``petzChiSq_variational_eq,
      ``petzChiSq_preparation_le,
      ``petzChiSq_joint_convex,
      ``petzChiSq_isometry_conj,
      ``petzChiSq_contraction_purePrivate,
      ``hLogCurveDeriv_strictAntiOn,
      ``petzRenyiTwo_universal_coeff_pos,
      ``petzRenyiTwo_universal_coeff_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PrivateQuantumContraction
