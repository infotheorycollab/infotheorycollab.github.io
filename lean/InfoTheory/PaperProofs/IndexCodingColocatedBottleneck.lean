import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayWeights
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Embedding
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelaySharp
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ClosureFirst
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SparseLift
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Promised
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactRE
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.TightDistance
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ComputableGap
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GapFactor
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Sandwich
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.NaiveCapacity
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SelectorBound
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Pippenger
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LowerCut
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Obstruction
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SparsePair
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedPrim
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedSpec
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.BetaFromHCG
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ConeDistComp
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FiveWay
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.AlgebraicObstruction
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EntropyContinuity
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EntropicConverse
import Lean.Util.CollectAxioms

/-! Complete Lean 4 formalization entry point for the manuscript
"Co-Located Bottleneck Reductions, Almost-Entropic Embeddings, and Computability
Obstructions for the Index Coding Broadcast Rate". Every numbered theorem,
proposition, lemma, and corollary is imported and checked against standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) below. -/

namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck

open Lean in
run_cmd do
  for n in #[``confusion_rate, ``finite_upper, ``independence_bits,
      ``finite_rate_formula, ``naive_exact, ``naive_cut, ``smuggling,
      ``choose_signal, ``Audited.bound, ``Pipe.sandwich, ``Pipe.edgeless,
      ``RangeBound.relaxed, ``RangeBound.saturation, ``RangeBound.deficit,
      ``Pipe.complete_capacity, ``Pipe.sharp_gap, ``Pipe.gap_factor,
      ``RootGap.eval_shift, ``RootGap.separation, ``RootGap.computable_gap,
      ``sharp_unit, ``kill_modular, ``matus_csirmaz,
      ``search_iff, ``zero_lower_re,
      ``Render.covers, ``Render.p_graph, ``Render.iso, ``Render.legal, ``Render.single_query, ``Render.from_promise,
      ``Render.from_nets, ``Render.beta_of_strict, ``Render.pippenger,
      ``Sparse.sparse_lift,
      ``Region.code_point, ``Region.achieved, ``Region.minimum_upper, ``Region.minimum_lower, ``Region.closure_first,
      ``Relay.sharp_converse, ``Relay.stages_for, ``Relay.groupSize, ``Relay.groupJoint,
      ``Relay.embedding, ``Relay.ratio, ``Relay.clearWeights,
      ``UpperCut.rate_above, ``UpperCut.obstruct,
      ``UpperCut.p_liftPair, ``UpperCut.of_names, ``UpperCut.shift,
      ``Embed.prim_embed, ``Embed.embed_spec,
      ``BetaFromHCG.uniform_of_lower_re, ``BetaFromHCG.uniform_of_hcg,
      ``ConeDistComp.hcg_of_coneDist, ``ConeDistComp.coneDist_of_hcg, ``ConeDistComp.hcg_iff_coneDist,
      ``FiveWay.hcg_of_uniform, ``FiveWay.four_way, ``FiveWay.five_way, ``FiveWay.pippenger_implies_beta,
      ``AlgebraicObstruction.realFormulaLanguage_nonempty, ``AlgebraicObstruction.isInfimum_unique,
      ``AlgebraicObstruction.no_first_order_formula, ``AlgebraicObstruction.no_optimization_program,
      ``AlgebraicObstruction.uniform_incompatible_with_polynomial,
      ``AlgebraicObstruction.sparse_high_girth_obstructions,
      ``EntropicConverse.shannonEntropy_dist_le, ``EntropicConverse.l1_map_le,
      ``EntropicConverse.entropic_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
