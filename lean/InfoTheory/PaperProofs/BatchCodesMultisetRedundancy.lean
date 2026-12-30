import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerPrime
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Planar
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.UpperLowerLimits
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Coefficient
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Reduction
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerQuantitative
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.UpperFixed
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerBinary
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerExterior
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Partitions
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Dual
import Lean.Util.CollectAxioms

/-! Guarded results on primitive multiset batch code redundancy. -/
open Lean InfoTheory.PaperProofs InfoTheory.PaperProofs.BatchCodesMultisetRedundancy in
run_cmd do
  for decl in [
      ``BatchLower.reads_iff_decoder, ``BatchLower.linearize, ``BatchLower.full_rank, ``BatchLower.dimensions,
      ``BatchLower.distance, ``BatchLower.singleton, ``BatchLower.shorten,
      ``BatchLower.prime_bound, ``BatchLower.quantitative, ``BatchLower.binary_bound, ``BatchLower.rao_vardy,
      ``BatchUpper.upper, ``BatchUpper.fixed, ``BatchUpper.constants,
      ``BatchUpper.growing, ``BatchUpper.growing_order,
      ``Triangle.triangle, ``Triangle.affinePlane, ``Triangle.avoidTriangle,
      ``complementLines, ``readingIdentity, ``readingCriterion, ``readingSupport,
      ``evenCompletion, ``oddExcluded, ``correction33, ``binaryAlternative, ``fredholm33,
      ``trianglePack, ``finishTriangle, ``safeServes, ``all42, ``serves33, ``classify,
      ``BatchLower.fixed_lower, ``BatchLower.growing_lower, ``coefficient,
      ``planarMap, ``planarSize, ``system33, ``non33, ``sound, ``decode_encode, ``reduction] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axs}"
