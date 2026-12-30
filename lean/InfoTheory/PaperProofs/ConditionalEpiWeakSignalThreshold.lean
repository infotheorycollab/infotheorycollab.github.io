import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PhaseTransition
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SmoothSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyContinuity
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SignalRate
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.UniformSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MatrixCR
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CompactWitness
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyTail
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.BumpBound
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ExtendedReverse
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianReverse
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.OneGaussian
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GapLiminf
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Deficits
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictDeficits
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictGap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CutoffWitness
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LinearLiminf
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SingularNeighborhood
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NondegenerateCovariance
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CourtadeInstance
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CutoffCompletion
import Lean.Util.CollectAxioms

/-!
The exponential test and the compact witness information inequality.
The support separation proof recovers a single atom at each scale.
It uses no independence or regularity of the perturbations.
The finite weak-signal estimate, uniform lower limit and explicit moment rate allow arbitrary input laws.
The cutoff argument yields directional and matrix Cramér–Rao bounds.
The matrix reverse entropy power inequality, its Gaussian equality cases, the three-term
decomposition of the small-common-summand gap, the explicit cutoff and the linear
neighborhood take Courtade's reverse entropy power inequality (`Reverse.courtade`) as an
explicit hypothesis; `Reverse.courtade_gaussian_instance` checks it on a Gaussian pair.
-/
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold

open Lean in
run_cmd do
  for result in #[``test_pointwise, ``test_bound, ``separation_test, ``rectangle,
      ``observable, ``Bump.large, ``Bump.separated, ``Bump.positive, ``Bump.mass_gain,
      ``Bump.detects, ``Bump.information, ``Bump.mass_control, ``Bump.total,
      ``Bump.mass_pos, ``Bump.variance_series, ``Bump.entropy_series, ``Bump.vanishing,
      ``Bump.regular, ``Bump.mix_smooth, ``Bump.energy_mix, ``Bump.regular_mix, ``Bump.law_mixture, ``Bump.compact_witness,
      ``CR.deriv_limit, ``CR.square_limit, ``CR.affine_bound, ``CR.variance_bound, ``CR.score_bound, ``CR.second_positive, ``CR.matrix_cramer_rao,
      ``Weak.finite_signal, ``Weak.center_signal, ``Weak.scaled_lower, ``Weak.uniform_lower,
      ``Weak.universal_lower,
      ``Weak.power_information, ``Weak.fractional_error, ``Weak.tail_estimate, ``Weak.rate_centered, ``Weak.explicit_rate,
      ``Ent.noise_identity, ``Ent.entropy_continuous,
      ``Potential.Law.directional, ``Potential.Law.score, ``Potential.Law.hess_mean, ``Potential.Law.signal_bound, ``Potential.Law.signal_limit,
      ``Potential.Law.mixed, ``Potential.mixture, ``Potential.from_density, ``Potential.gaussian_conv, ``Potential.student_upper, ``Potential.logistic_upper, ``Potential.power_upper, ``Rare.negative_regime,
      ``Reverse.extend_scalar, ``Reverse.courtade_gaussian_instance,
      ``Reverse.anisotropic_extended, ``Reverse.finite_reverse, ``Reverse.determinant_bound,
      ``Reverse.gaussian_reverse_equality, ``Reverse.gaussian_right_rigidity,
      ``Reverse.gaussian_right_strict, ``Reverse.commonGap_comm,
      ``Reverse.finite_fisher_gap_liminf, ``Reverse.infinite_fisher_gap_liminf,
      ``Reverse.covariance_gap_liminf, ``Reverse.finite_deficits, ``Reverse.strict_of_nongaussian,
      ``Reverse.strict_slope_of_deficit, ``Reverse.strict_slope_one_gaussian,
      ``Reverse.uniform_strict, ``Reverse.cutoff_for_tests, ``Reverse.cutoff_bounds,
      ``Reverse.determinant_normalized_liminf, ``Reverse.linear_neighborhood_positive,
      ``Reverse.large_linear_neighborhood, ``Reverse.minimumStretch_inverse,
      ``Reverse.positive_centered_covariance,
      ``Reverse.trace_pos_of_positive, ``Reverse.cutoff_fields_exist,
      ``Reverse.cutoff_for_tests_right, ``Reverse.matrix_stam] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
