import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BinaryInformation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BinaryChi
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.EntropyModulus
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AnalyticProfiles
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitBounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitSeries
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PoissonSource
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ExponentialLag
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountParity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectGrid
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RareTrial
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpControl
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TrialLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.GeometricApprox
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TrialLaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountCompare
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountEvent
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HazardPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HazardEstimate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectEvent
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PastWord
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpSource
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpUnique
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpBudget
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpLag
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryChannels
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryExcess
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemorySchedule
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryCost
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryNumbers
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalUpper
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastArea
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalTail
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WindowScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixDepth
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalFinite
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastBsc
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscSignal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscProduct
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastBec
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastProxy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastReveal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastMass
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalChannels
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLower
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalAreaLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRiemann
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OneReveal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenPairTest
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenForecast
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenCondition
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMixing
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AgeMinorization
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FreshMix
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixingChoices
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixingWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DoeblinBound
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalTV
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SignPairTV
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalCompare
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRisk
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalCorrelation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenEvolution
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalApproximation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalOverlap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMarkov
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SuffixPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkerPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenAfter
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkedPath
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenPath
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMarker
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalData
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalBias
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalChain
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortConstants
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortChannels
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLimits
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortRates
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLower
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortUniform
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortOptimization
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortBudget
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLagLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortDecay
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortProfile
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingReturn
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextBounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextRow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistorySuffix
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryRow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryCylinder
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnComparison
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnPairs
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnEstimate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnCorrector
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBec
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEnvelope
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ExponentialArea
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LogSeries
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PriorLag
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagPotential
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitSlope
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealBound
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderReveal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PriorDeficit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBsc
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLoss
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PredictGap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderRisk
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderVariance
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BayesQuadratic
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBayes
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderFilter
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMarkov
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderPast
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryExtension
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMoments
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderStationary
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalArea
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FeedbackLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FeedbackGain
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FeedbackBounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SpkFeedback
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryGap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderGap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderPenalty
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NearOptimalMemory
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryFloor
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingBounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingMemory
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingWords
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NearOptimalRates
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TriangleLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagControl
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StabilityBudget
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagStability
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StableProfile
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.JointCapacity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ScaledBlock
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ScaledLoss
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NoiseScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BecWeights
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealBudget
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ParityGap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealEnergy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealTail
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscWeights
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshProjection
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshKL
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshDensity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CubicLog
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshBound
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshFlip
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairSum
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellTail
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellCount
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellEncode
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellWeight
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellResidue
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSpread
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairPhase
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairLocal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSeeds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellBias
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellLaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellRead
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkovCapacity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.IntegerCapacity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.IntegerRealization
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WindowLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureIncrement
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PastObservation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockLoss
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CapacityConverse
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StationaryCapacity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockMaximum
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockProjection
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ChannelProjection
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PhaseInformation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedPhase
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StationaryConverse
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileConverse
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileValues
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricEntropy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileSum
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureConverse
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureChannel
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEntropy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureMask
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.Signs

/-! Stationary reduction, pair converses, and the high-noise loss lower
bound for the (1,∞)-constrained BEC and BSC capacities. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

run_cmd do
  for result in #[``phase_eq, ``signs,
      ``maskAvg_lower, ``maskAvg_gap, ``maskAvg_pair,
      ``bool_deficit, ``obsH_empty, ``obsH_insert, ``obsH_pair,
      ``reveal_mi, ``maskAvg_iid, ``bec_mi,
      ``deficit_phase, ``accumulate, ``bec_block, ``bec_pair, ``StationaryInput.moments, ``stationary_bec_pair,
      ``maskAvg_first, ``maskAvg_last, ``windowH_subadd, ``bec_rate_exists, ``bec_pair_converse,
      ``profile_sum, ``profile_integral, ``profile_sum_correlations,
      ``conditionalBit_mass, ``outputGap_conditional, ``outputGap_predictor, ``bscWindow_gap,
      ``bsc_character, ``bsc_single, ``bsc_double, ``raw_predict, ``bsc_window_pair,
      ``out_edge, ``out_front, ``out_back, ``increment_eq, ``increment_anti, ``gap_eq, ``block_bsc_mi, ``bsc_rate_gap, ``bsc_pair_converse,
      ``profile_constants, ``profile_tail, ``profile_min, ``profile_error, ``profile_converse,
      ``integral_negMulLog, ``integral_deficit, ``integral_quadratic, ``profile_bec, ``profile_bsc,
      ``av_lagSpin, ``lagSpin_step, ``stationary_lags, ``stationary_profile,
      ``stationary_bec_converse, ``stationary_bsc_converse,
      ``av_ext, ``av_padded, ``av_iid_init, ``av_iid_tail,
      ``padded_front, ``padded_back, ``padded_window, ``padded_legal,
      ``iid_channel_info, ``channel_info_difference, ``phase_information, ``phase_information_lower,
      ``projected_joint, ``projected_info, ``projected_info_eq, ``iid_coordinate_map,
      ``maskOf_mem, ``bec_power_info,
      ``product_read_pmf, ``complete_blocks_info,
      ``fullSite_eq, ``fullSite_index, ``fullCell_injective, ``fullSite_injective,
      ``fullSite_law, ``padded_information, ``padded_rate_lower,
      ``block_attained, ``block_maximum,
      ``stationaryRates_bdd, ``stationarize_block, ``stationaryRates_nonempty, ``block_capacity_lower,
      ``block_capacity_limit, ``stationary_rate_upper, ``capacity_of_rate_bound,
      ``stationary_reduction, ``bec_rate_transfer, ``bec_stationary_reduction, ``bsc_stationary_reduction,
      ``capacity_loss_lower, ``bec_capacity_converse, ``bsc_capacity_converse,
      ``uniform_word_KL, ``bsc_block_loss, ``kept_entropy, ``kept_mean, ``bec_block_loss,
      ``inputPast_test, ``inputPast_snd, ``power_forget, ``inputPast_back, ``inputPast_anti,
      ``output_snoc, ``scaled_entropy, ``erasure_entropy_step, ``erasure_block_info, ``erasure_information_step,
      ``gap_limit, ``bec_gap_limit, ``bsc_gap_limit,
      ``continuous_readWindow, ``read_center, ``center_marginal, ``stationary_realization, ``realized_legal,
      ``windowLaw_measure, ``fromPaths_legal, ``integerRates_eq, ``integer_capacity,
      ``zero_order, ``markov_capacity_le,
      ``alternate_spin, ``repair_spin, ``cell_start_sign, ``cell_inside_sign, ``cell_cut_defects,
      ``cell_inside_step, ``cell_cut_step, ``cellRead_legal,
      ``av_cellLaw, ``av_seed_init, ``av_seed_tail, ``cell_front, ``cell_back,
      ``cell_window, ``cellSource_legal,
      ``two_fair_seeds, ``conditional_cell_mean, ``cell_bias, ``cell_single, ``cell_defect,
      ``fair_flip, ``fair_two, ``cellZ_mean, ``cellZ_right, ``cellZ_disjoint,
      ``cellZ_same, ``cellZ_adjacent, ``cellZ_pair,
      ``short_offset, ``short_phase_sum, ``long_offset, ``long_phase_sum,
      ``cell_pair_offset, ``cell_pair_average, ``cell_pair_short, ``cell_pair_long, ``cell_pair_bound,
      ``seed_separated, ``cellCharacter_flip, ``spread_step, ``spread_conditional,
      ``start_phase_unique, ``start_phase_exists, ``spread_moment,
      ``weight_cover, ``weight_product, ``weight_product_bound, ``weight_nonempty, ``weight_all,
      ``jump_eq, ``close_code, ``residue_jump, ``residue_code,
      ``count_close, ``count_residue,
      ``cellMoment_abs, ``cell_tail_close, ``cell_tail_spread, ``cell_tail,
      ``ordered_pair, ``cellMoment_two, ``sum_square_bound, ``triangle_energy, ``pair_cost_cover,
      ``pair_cost_total, ``cell_pair_sum,
      ``walshSeries_insert, ``walshWeight_insert, ``walshSeries_flip, ``walshSeries_reflect, ``walsh_second_step,
      ``walsh_fourth_step,
      ``av_mixed, ``walshWeight_nonneg, ``walsh_parseval, ``walsh_bonami, ``walsh_third,
      ``cubic_log_left, ``cubic_log_right, ``cubic_log,
      ``walsh_kernel, ``walsh_center, ``walsh_density,
      ``kl_from_density, ``centered_cubic, ``centered_chisq,
      ``projected_walsh_KL, ``full_walsh_KL, ``kept_card, ``kept_kl_le,
      ``bsc_coeff, ``bsc_energy, ``bsc_energy_loss, ``cell_single_cost, ``cell_pair_cost,
      ``cell_energy, ``bsc_cell_loss,
      ``reveal_probability, ``av_finset_sum, ``large_probability, ``large_probability_short,
      ``reveal_cost_bound, ``large_cost_sum, ``large_cost_low, ``large_cost_high, ``large_cost_cell,
      ``deficit_linear, ``deficit_deriv, ``deficit_quartic,
      ``conditional_sign_mass, ``parity_gap, ``pair_parity_bound,
      ``cell_sign_eval, ``reveal_empty, ``reveal_single, ``reveal_pair_short, ``reveal_pair_long,
      ``sum_deficit_upper, ``secondBudget_nonneg, ``secondBudget_sum, ``both_nonneg, ``both_probability,
      ``two_budget,
      ``charge_cover, ``single_charge_mean, ``pair_charge_mean, ``bec_cell_loss,
      ``biasOpt_bounds, ``profileC_decimals, ``noise_window, ``NoiseWindow.scale,
      ``scaledQ_identity, ``scaledBec_identity, ``scaled_bounds, ``scaled_costs,
      ``NoiseWindow.energy, ``NoiseWindow.cubic, ``scaled_bsc_loss, ``scaled_bec_loss,
      ``bsc_unconstrained_le, ``cell_capacity_upper, ``sixth_scale, ``bec_capacity_upper, ``bsc_capacity_upper,
      ``high_noise_capacity,
      ``stable_bec, ``stable_bsc, ``StableProfile.separation, ``profile_stability,
      ``stationary_steps, ``stable_lag_sum,
      ``bec_witness, ``bsc_witness, ``scaled_pair_budget, ``stability_budget,
      ``lag_error_step, ``lag_error_interval, ``stabilityCost_bias, ``stabilityCost_lags, ``uniform_lag_control,
      ``defect_probability, ``corrScale_mul, ``stability_small, ``bias_limit, ``defect_limit,
      ``corrScale_pos, ``idealLength_pos, ``ramp_to_ideal, ``triangle_uniform, ``triangle_limit,
      ``bec_near_optimal, ``bsc_near_optimal,
      ``altBit_flip, ``altHistory_meas, ``alt_cylinder, ``alt_extension, ``alt_mass,
      ``alt_conditional, ``alternating_transition, ``alternating_step, ``alternating_geometric,
      ``alt_of_adjacent, ``alt_lag, ``alt_indicator_upper, ``alt_indicator_lower, ``av_add,
      ``alternating_bounds,
      ``idealLength_le, ``scaled_defects_limit, ``scaled_lag_limit, ``alternating_limit,
      ``lag_floor_limit, ``lag_interval_limit, ``memory_threshold, ``memory_liminf,
      ``bec_memory_lower, ``bsc_memory_lower,
      ``order_penalty, ``markov_rates_nonempty, ``markov_loss_bound,
      ``upper_remainder, ``order_gap,
      ``ideal_length_factor, ``length_factor_bounds, ``length_factor_decimals, ``markov_capacity_gap,
      ``spk_units, ``spk_nats,
      ``half_entropy_upper, ``spk_quadratic, ``feedback_loss_of_max, ``feedback_loss,
      ``scaled_feedback_gain, ``feedback_gain_bounds,
      ``feedback_window, ``feedback_gain_asymptotic, ``feedback_increase, ``feedback_ratio_limit,
      ``renewal_profile_continuous, ``renewal_split, ``renewal_main, ``renewal_tail, ``renewal_area,
      ``renewal_areas,
      ``FirstOrder.denom_pos, ``FirstOrder.start_nonneg, ``FirstOrder.row_nonneg, ``FirstOrder.start_sum, ``FirstOrder.row_sum,
      ``FirstOrder.start_invariant, ``FirstOrder.weight_nonneg, ``FirstOrder.weight_snoc, ``FirstOrder.weight_cons, ``FirstOrder.weight_total,
      ``FirstOrder.av_snoc, ``unique_empty, ``FirstOrder.front_law, ``FirstOrder.back_law, ``stationary_sections,
      ``FirstOrder.legal,
      ``FirstOrder.first_law, ``FirstOrder.bias, ``FirstOrder.row_sign, ``FirstOrder.correlation_step, ``FirstOrder.correlation_eq,
      ``FirstOrder.lag,
      ``first_order_parameter, ``first_order_bias_limit,
      ``history_le, ``recent_le_history, ``recent_mono, ``finitePasts_inter, ``finitePasts_generate,
      ``finite_history_integral,
      ``integral_realized, ``recent_word_event, ``first_order_recent,
      ``first_order_conditional, ``FirstOrder.markov, ``FirstOrder.integer_source, ``FirstOrder.rate_mem,
      ``inputPast_slice, ``FirstOrder.update, ``predict_bound, ``predict_mass, ``abs_predict,
      ``predict_av,
      ``bsc_predict_output, ``FirstOrder.bsc_transition,
      ``bayes_weighted, ``bayes_variance, ``bayes_identity,
      ``FirstOrder.centered_step, ``FirstOrder.variance_step, ``FirstOrder.risk_step,
      ``predict_empty, ``FirstOrder.risk_bound, ``FirstOrder.second_moment,
      ``bsc_window_pr, ``bsc_window_prior, ``bsc_predict_gap, ``deficit_prior_bound,
      ``FirstOrder.bsc_window_bound, ``FirstOrder.bsc_loss,
      ``first_order_scale, ``FirstOrder.normalized, ``first_order_envelope_limit,
      ``rate_le_markov, ``first_order_bsc, ``bsc_short_upper,
      ``weighted_apply, ``predict_deficit, ``inputPast_start,
      ``FirstOrder.step_sign, ``FirstOrder.erased_prior, ``FirstOrder.revealed_prior, ``FirstOrder.reveal_step,
      ``FirstOrder.propagate_step, ``FirstOrder.prior_envelope, ``FirstOrder.bec_loss,
      ``convex_deficit, ``deficit_slope_mono, ``deficit_small_lag, ``deficit_lag_modulus,
      ``lagPotential_nonneg, ``lagPotential_step,
      ``FirstOrder.propagate_abs, ``FirstOrder.lag_cost,
      ``logTerm_sum, ``logTerm_integral, ``integral_log_ratio,
      ``deficit_log_ratio, ``exponential_area,
      ``FirstOrder.erasure_normalized, ``first_order_bias_zero, ``erasure_envelope_limit,
      ``first_order_bec, ``erasure_area_pos, ``short_optimum, ``bec_short_upper,
      ``av_mono_sign, ``av_unitSign, ``signedOperator_anti, ``return_corrector,
      ``ReturnChain.distinct, ``av_abs_bound, ``ReturnChain.bound_bad, ``ReturnChain.correct, ``ReturnChain.two_step,
      ``return_iterate, ``return_minimum, ``return_error,
      ``ReturnChain.bound_good, ``ReturnChain.bound_test, ``ReturnChain.bad_step, ``PairProcess.beta_nonneg, ``PairProcess.crossing_bound,
      ``PairProcess.bilinear_diff, ``PairProcess.bilinear_bound, ``PairProcess.corrected_zero, ``PairProcess.corrected_one, ``PairProcess.corrected_two,
      ``ReturnChain.signed_error, ``PairProcess.compare, ``PairProcess.return_bound,
      ``historyAtom_meas, ``historyAtom_extension, ``stationary_word_mass, ``historyAtom_recent, ``history_extension,
      ``history_snoc_mass, ``historyRow_mass, ``historyRow_blocked,
      ``suffix_atom, ``suffix_markov, ``suffix_step,
      ``roll_alt, ``context_next,
      ``context_test, ``context_front, ``context_back,
      ``atom_le_test, ``context_one_mass, ``context_defect_mass, ``context_beta,
      ``context_lag, ``context_flow, ``alternating_return,
      ``short_bec, ``short_bsc, ``ShortProfile.slope_integrable, ``ShortProfile.geometric, ``geometric_tail,
      ``ShortProfile.modulus, ``ShortProfile.compare_sum, ``short_pair_bound,
      ``short_decay_power, ``short_return_error, ``short_decay,
      ``short_lag_limit,
      ``short_cutoff, ``short_budget,
      ``short_area_limit, ``short_minimum,
      ``scaled_bias_bounded, ``short_uniform,
      ``short_capacity_threshold, ``short_capacity_lower, ``first_order_threshold,
      ``rate_nats, ``tends_sandwich, ``ShortLaws.first_order, ``ShortLaws.capacity,
      ``sandwich_limit, ``ShortLaws.limits,
      ``bec_short_memory, ``bsc_short_memory,
      ``short_cube_bound, ``short_constants,
      ``av_mixLaw, ``HiddenBinary.cons, ``HiddenBinary.future_front, ``HiddenBinary.init_law, ``HiddenBinary.tail_law,
      ``HiddenBinary.bias,
      ``Blocks.mean_pos, ``Blocks.average, ``Blocks.move, ``Blocks.restart, ``Blocks.invariant,
      ``Blocks.bias,
      ``cellNumber_local, ``data_local, ``renewal_average, ``mean_uniform, ``renewal_mean,
      ``renewal_bit_mean, ``renewal_cell_sum, ``renewal_data_sum, ``renewal_sign_sum, ``renewal_bias,
      ``data_position, ``blockCell_alt, ``data_join, ``data_structure,
      ``renewal_first, ``renewal_last, ``renewal_legal_step, ``renewal_marker,
      ``av_pos_witness, ``HiddenBinary.pmf_step, ``HiddenBinary.future_path, ``HiddenBinary.path,
      ``Blocks.step_inside, ``Blocks.step_zero, ``Blocks.trace_read, ``Blocks.trace_marker, ``Blocks.marked_legal,
      ``renewal_marked,
      ``HiddenBinary.after_nonneg, ``HiddenBinary.after_stat, ``HiddenBinary.after_sum, ``HiddenBinary.after_zero, ``HiddenBinary.predict_longer,
      ``HiddenBinary.predict_stat,
      ``Blocks.has_marker, ``Blocks.before_marker, ``Blocks.last_after, ``Blocks.marker_predicts, ``Blocks.recent_predicts,
      ``HiddenBinary.predict_suffix, ``HiddenBinary.predict_recent,
      ``HiddenBinary.predict_conditional, ``Blocks.marked_order, ``renewal_integer_source, ``renewal_rate_mem,
      ``renewal_defect, ``renewal_scale_large, ``renewal_scaled_defect, ``renewal_rate,
      ``cellEnd_upper, ``portion_count, ``data_portion_count, ``marker_portion_count, ``overlap_formula,
      ``overlap_zero,
      ``lastOverlap_left, ``triangular_truncation, ``lastOverlap_right, ``renewal_profile_mem, ``lastOverlap_error,
      ``overlap_numerator, ``overlap_profile,
      ``HiddenBinary.act_zero, ``HiddenBinary.act_succ, ``HiddenBinary.act_add, ``HiddenBinary.act_stat, ``HiddenBinary.at_lag,
      ``HiddenBinary.pair_law, ``Blocks.inside_act, ``Blocks.beyond_act,
      ``rawData_zero, ``rawBlock_zero, ``rawBlock_fresh, ``raw_future,
      ``same_cell_index, ``rawData_pair, ``rawBlock_pair, ``raw_corr,
      ``rawData_sign, ``data_order, ``guard_sum, ``guard_mean, ``guard_bound,
      ``raw_stationary, ``renewal_discrepancy,
      ``HiddenBinary.pair_sign, ``HiddenBinary.product_diff, ``raw_sign_bound, ``renewal_corr,
      ``fairPair_means, ``lagPair_means, ``pair_tv_bound,
      ``overlap_bound, ``renewal_delta_le, ``renewal_pair, ``renewal_tail_corr, ``renewal_profile_corr,
      ``expectation_interval, ``Minorizes.reduce, ``Minorizes.span, ``tv_event, ``Minorizes.mixing,
      ``mixTime_bounds, ``mixTime_target, ``mix_choice, ``PartialTotal.last, ``PartialTotal.step,
      ``uniform_single, ``uniform_portion,
      ``freshOne_nonneg, ``freshOne_next, ``freshAt_nonneg, ``fresh_sum, ``fresh_minorize,
      ``restrictAge_fresh, ``restrictAge_le, ``freshMixLaw_av, ``restrictAge_lower,
      ``age_coefficient, ``renewal_mixing,
      ``tagged_entropy, ``indexed_av, ``indexed_entropy, ``condition_mix, ``condition_prepend,
      ``forecast_test, ``forecast_mix, ``forecast_prepend, ``av_exchange, ``HiddenBinary.forecast_step,
      ``forecast_mix_bound, ``HiddenBinary.forecast_bound, ``forecast_input, ``forecast_channel, ``HiddenBinary.bec_bound,
      ``HiddenBinary.bsc_bound,
      ``tv_test_abs, ``HiddenBinary.pair_test, ``HiddenBinary.pair_test_close, ``HiddenBinary.mean_close,
      ``OnePrediction.corr, ``split_abs, ``fair_pair_slice, ``prediction_rescale, ``HiddenBinary.near_reveal,
      ``HiddenBinary.far_reveal,
      ``OnePrediction.cap, ``profileAt_mem, ``profileAt_zero, ``renewalEnvelope_mem, ``renewal_window,
      ``renewal_anti, ``renewal_riemann,
      ``renewal_area_limit, ``renewal_delta_zero, ``renewal_lag_limit,
      ``renewal_finite_lower, ``renewal_lower,
      ``bec_renewal_lower, ``bsc_renewal_lower,
      ``forecast_slice, ``forecast_mass, ``forecast_marginal, ``mass_total, ``mass_pos,
      ``sign_at_bound, ``forecast_deficit,
      ``reveal_row, ``reveal_likelihood, ``signal_empty, ``signal_single,
      ``proxy_average, ``deficit_sign, ``deficit_signal, ``proxy_bound,
      ``sum_lag_reverse, ``WindowControl.bec,
      ``product_remainder, ``bsc_floor, ``bsc_overlap_formula,
      ``squared_signal, ``double_signal_bound, ``signal_energy,
      ``posterior_quartic, ``forecast_floor, ``posterior_signal, ``WindowControl.bsc,
      ``bec_renewal_finite, ``symmetric_envelope, ``bsc_renewal_finite,
      ``mixDepth_le, ``mixDepth_large, ``mix_base, ``mixDepth_top, ``mixResidual_small,
      ``forecastHalf_le, ``mixResidual_zero, ``forecast_ready, ``forecast_square,
      ``renewal_error_estimate, ``tail_estimate,
      ``forecast_area_limit,
      ``forecast_bias_scale, ``forecast_weight, ``forecast_denom,
      ``normalized_forecast, ``forecast_upper,
      ``bec_renewal_limit, ``bsc_renewal_limit,
      ``renewal_32_estimate, ``renewal_32_numbers,
      ``memoryK_bound, ``memoryK_numbers, ``renewal_bias_budget, ``length_factor_opt, ``memory_cost,
      ``memory_scale_limit, ``memory_order_limit,
      ``MemoryLaws.loss, ``MemoryLaws.loss32, ``MemoryLaws.lower_scaled,
      ``choose_cells, ``MemoryLaws.excess, ``MemoryLaws.large,
      ``MemoryLaws.bounds, ``bec_memory_bounds, ``bsc_memory_bounds,
      ``sharp_lag_limit,
      ``sharp_budget, ``sharp_necessary,
      ``sharp_identification, ``sharp_hazard_limits,
      ``sharp_source, ``bec_sharp_stats, ``bsc_sharp_stats,
      ``pastWord_meas, ``pastWord_snoc, ``pastWord_step,
      ``defectEvent_meas, ``defectEvent_mass, ``pastWord_zero, ``pastWord_transition,
      ``history_mono, ``defect_past, ``hazard_upper, ``paired_upper,
      ``real_inter_partition, ``hazard_pair,
      ``edgeCount_succ, ``countHit_zero, ``countHit_step, ``countHit_meas, ``hitProb_step,
      ``hitNext_close,
      ``PairControl.double_next, ``PairControl.step, ``PairControl.even, ``count_compare,
      ``trial_none, ``trial_zero, ``trial_atom, ``trial_parity,
      ``exp_negative_step, ``geometric_exp, ``exp_negative_lipschitz,
      ``choose_real_step, ``choose_weight_limit, ``geometric_limit, ``trial_poisson,
      ``SharpStats.rare,
      ``scaled_half, ``RarePairs.scaled, ``RarePairs.increment,
      ``path_increment, ``grid_le, ``grid_succ, ``grid_meas, ``grid_scale,
      ``RarePairs.grid,
      ``count_parity, ``count_corr_bound,
      ``pair_exponent_error, ``exponential_lag_estimate, ``RarePairs.profile,
      ``SharpStats.poisson, ``bec_poisson_defects, ``bsc_poisson_defects,
      ``deficit_series_open, ``deficit_term_bound, ``shifted_square_summable, ``deficit_series,
      ``deficit_tail_sum, ``deficit_global, ``deficit_convex, ``deficit_strict, ``deficit_deriv_open,
      ``deficit_second,
      ``analytical_profile, ``analytical_profiles,
      ``eta_step, ``eta_split, ``eta_ordered, ``entropy_nats_sum, ``entropy_pointwise,
      ``kl_centered_term, ``kl_centered_bound, ``sign_variance, ``sign_covariance, ``centered_binary,
      ``binary_fractions, ``sign_chisq, ``binary_information_covariance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
