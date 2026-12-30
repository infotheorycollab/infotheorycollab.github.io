import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TableTwo
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TableThree
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoBitHalf
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.CapacityOutput
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Polylog
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Deficit
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Quantitative
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoAsymptotic
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.FiniteHalf
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Peak
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.PositiveExponent
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.IntegerLog
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Operational
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Complement
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.PairPartition
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Sharpness
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Partition
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MapConverse
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Binary

/-! Analytical and finite-channel results for the coded trace capacity-deficit converse. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

run_cmd do
  for result in #[``trace_arimoto, ``trace_strong_converse, ``positive_exponent,
      ``checkTerm_sound, ``genie_finite, ``reconstructible_rate, ``traceCapacity_le_block,
      ``pair_deficit, ``trace_pair_deficit, ``trace_bhattacharyya_deficit, ``trace_tv_threshold,
      ``trace_tv_double, ``trace_tv_budget, ``trace_tv_exponential, ``minimum_budget_bound,
      ``hellinger_pointwise, ``binaryCapacity_le_tv_hellinger,
      ``bec_tv_sharp, ``bsc_fair_optimal, ``bsc_hellinger_sharp,
      ``mutualInfo_partition, ``entropy_add_mean_le_logSumExp, ``capacity_partition,
      ``randomizedSuccessMass_le_mapMass, ``mapMass_le_twoPointTV,
      ``randomizedProductSuccessMass_le_twoPointTV, ``binaryCapacity_le_tv,
      ``tvDistance_le_sqrt_one_sub_affinity_sq, ``traceAffinity_power_rows,
      ``binaryCapacity_deficit_ge_affinity_sq, ``mixedTraceMass_pos,
      ``positive_exponent_any_maximizer, ``qualitative_transfer, ``quantitative_transfer,
      ``quantitative_minimum, ``quantitative_deficit, ``deficit_exponent_tends_to_zero,
      ``quantitative_pairs, ``polylog_lower, ``polylog_exponential,
      ``two_capacity, ``two_strict, ``two_gap, ``two_pair_bound, ``pair_asymptotic,
      ``two_asymptotic, ``trace_bag_sufficient, ``topsoe_bound,
      ``certified_capacities, ``certified_exponents, ``two_bit_upper_endpoints,
      ``table_two, ``table_three] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit
