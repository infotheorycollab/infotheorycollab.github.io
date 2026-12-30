import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Cliques
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Five
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Semisim
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Posets
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Triangular
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Averages
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Intertwine
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Cycle
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Diagonal
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Orbit
import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Fields

/-! Guarded results for MSR subspace families. -/
open Lean InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers in
run_cmd do
  for result in [``Family.generated_stable, ``Family.stable_of_stabilizer,
      ``Family.stable_iff_nonzero, ``Family.contraction, ``Family.codim_contraction,
      ``Family.intersection_bound, ``Family.disjoint_of_small,
      ``Family.line_upper, ``Family.binary_upper,
      ``Family.no_neighbors, ``Family.restriction, ``Family.quotient,
      ``Family.stabilizer_pair, ``LineExamples.basisFamily, ``LineExamples.frameFamily,
      ``leftIdeal, ``contraction_caps, ``Family.stab_leftIdeal, ``Family.hybrid,
      ``Family.neighborhood_bound, ``Family.neighborhood_pair, ``Family.pairwise_bound,
      ``Schur.bound, ``Family.word_independent, ``Family.clique_bound, ``Family.clique_schur,
      ``Family.diagonal_clique, ``DiagonalExamples.tensor_diagonal,
      ``GraphSystem.realizes, ``odd_realizes, ``odd_field_realizes,
      ``even_realizes, ``even_field_realizes, ``disjoint_power_exact,
      ``five_realizes, ``valuation_even, ``valuation_odd, ``valuation_lower,
      ``Semisim.linear_bound, ``Semisim.exact_ranks, ``Semisim.universal,
      ``Incidence.straighten, ``Incidence.expanding_bound, ``Incidence.cube_bound,
      ``Incidence.cube_potential, ``Incidence.alg_iso, ``Incidence.cut_iso,
      ``Incidence.repair, ``Incidence.translate_unipotent, ``Incidence.obstruction,
      ``Incidence.triangle_ratio, ``Incidence.ratio_limit, ``Incidence.alt_eq,
      ``Incidence.chain_grade, ``Incidence.alternate_grade, ``Incidence.poly_limit,
      ``Shannon.Code.determination, ``Shannon.Code.helper_eq, ``Shannon.Code.pointwise_step,
      ``Shannon.Code.pointwise, ``Shannon.Code.recurrence, ``Shannon.Code.residual_step,
      ``Shannon.Code.exponential, ``Shannon.Code.residual, ``Shannon.Code.h_one,
      ``Shannon.Code.h_two, ``Shannon.Code.pair_bound, ``Shannon.Code.bootstrap,
      ``Shannon.Code.bootstrap_u, ``Shannon.Code.weaker, ``Shannon.Code.concavity_three,
      ``Small.form_bounds, ``Small.intertwine, ``Small.even_range, ``Small.singular,
      ``Cycle.impossible_any, ``Family.extract, ``Family.disjoint_small_upper, ``nonmonotone,
      ``Cycle.irreducible, ``Composite.composite,
      ``Relations.Config.five_bound, ``Family.six_three_upper, ``Family.extracted_bound,
      ``Family.commuting_off_frame, ``Family.no_frame_power,
      ``Family.Four.coordinates, ``Family.Four.upper, ``Triple.same, ``Triple.stabilizer,
      ``Transfer.bad_card, ``Transfer.extend, ``Transfer.Mode.simultaneous,
      ``Transfer.assemble, ``Transfer.Plan.select, ``Transfer.Slice.rank,
      ``Transfer.buildCode, ``Transfer.transfer, ``Transfer.linear_size,
      ``Transfer.clifford, ``Transfer.six_binary, ``Transfer.six_ternary] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
