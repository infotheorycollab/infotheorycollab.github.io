import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.ConstSeedEquiv
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.GoodSeed
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TailCancel
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.RadialTail
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TraceControl
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.MatrixCalculusAndBayes
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.EquivariantBarrier
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.EquivariantBarrierMain
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantKnownCov
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantUnknownCovPrior
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantUnknownCov
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantUnknownCovMain
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Obstructions

/-!
# Private Gaussian Mean Estimation Under Log-Concave Perturbation: Entry Module

Verifies all 9 numbered results of `private-gaussian-logconcave-release-barrier`:
- Proposition 1 (`prop:const-seed-equiv`): `const_seed_equivariance_iff`
- Lemma 1 (`lem:good-seed`): `good_seed_reduction`, `good_seed_conditional_passing_indist`
- Lemma 2 (`lem:tail-cancel`, Parts 1–3): `tail_cancel_quantile`, `tail_cancel_unmixed`, `tail_cancel_mixed`
- Corollary 1 (`cor:gsm-doubling`): `stdNormalTail_doubling`, `gsm_doubling`
- Lemma 3 (`lem:radial-tail`): `radial_tail_bound`, `universal_quantile_bound`
- Lemma 4 (`lem:trace-control`, Parts 1–2): `reverse_markov_prob`, `trace_control_unmixed`, `trace_control_mixed`
- Theorem 1 (`thm:equivariant`, Parts 1–2): `thm_equivariant_unmixed`, `thm_equivariant_mixed`
- Theorem 2 (`thm:nonequivariant`, Parts (a)–(b)): `thm_nonequivariant_known_cov`, `thm_nonequivariant_unknown_cov`
- Proposition 2 (`prop:obstructions`, Parts 1–2): `gronwall_cutoff_bound`, `block_chaining_opt`,
  `cauchy_1d_tail_ratio`, `cauchy_mv_sensitivity`
-/

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

run_cmd do
  for result in #[
      ``const_seed_equivariance_iff,
      ``good_seed_reduction,
      ``good_seed_conditional_passing_indist,
      ``tail_cancel_quantile,
      ``tail_cancel_unmixed,
      ``tail_cancel_mixed,
      ``stdNormalTail_doubling,
      ``gsm_doubling,
      ``radial_tail_bound,
      ``universal_quantile_bound,
      ``reverse_markov_prob,
      ``trace_control_unmixed,
      ``trace_control_mixed,
      ``thm_equivariant_unmixed,
      ``thm_equivariant_mixed,
      ``thm_nonequivariant_known_cov,
      ``thm_nonequivariant_unknown_cov,
      ``gronwall_cutoff_bound,
      ``block_chaining_opt,
      ``cauchy_1d_tail_ratio,
      ``cauchy_mv_sensitivity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
