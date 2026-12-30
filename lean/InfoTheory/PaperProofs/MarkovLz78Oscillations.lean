import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CoincidentRates
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RegularDiameter
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalBalanceJacobian
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneGrowth
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceAttenuation
import Lean
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BalanceContraction
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BinaryDiscrepancy
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ParserAndProfile
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStack
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSensitivity
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTBinomialDifferences
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPoissonMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMatchTail
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDepthStopping
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLogCutoff
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackScoreIdentity
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPrependObservables
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTIndependentThinning
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordThinning
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMarkovWords
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackBalance
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackParser
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveWeightContinuity
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveProfileAssembly
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserText
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserStream
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSplitObservables
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackConcentration
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalPaths
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovReturnBlocks
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ReturnOccupation
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ReturnWordLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.SmallSpan
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ProfileFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.UniformWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTTaylor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalTelescoping
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkColumnFloor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonDSTDataOfEquations
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RewardDecay
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.StripBalance
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTGrowth
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRewardLeft
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRewardRight
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalRewardTailJoin
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonDSTRenewalData
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTShiftedProduct
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonAffineCoefficients
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonAffineSeriesDerivative
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalPoissonDSTData
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RewardGammaIntegral
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexFibers
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ShiftedPairs
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FiveStateArithmetic
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FiveStateEntire
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackRootRecurrence
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMeanRecurrence
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackWindowMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FirstReturnSpan
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStreamAgreement
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDePoissonEnvelope
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalSeparatedEnvelope
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ScalarRenewalInput
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FirstReturnLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrements
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTNeumannPaths
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitBlocks
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPairEvent
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStream
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackCanonicalMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStreamPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStoppedMark
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptivePrefixCoupling
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrementTail
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalBound
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackObservations
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.OperationalParserAssembly
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapePrefixes
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeStackLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeRealization
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FirstReturnMean
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackFiniteHorizon
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFiniteMarkErrors
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFixedPoissonComparison
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalReindex
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeTransition
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeDepthCap
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMarkErrorConcentration
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFixedStackProfiles
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackProfileTransfer
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovReturnRenewalLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeSourceMeasure
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovScalarRenewalLimit
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeConcentration
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeGoodEvents
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovOperationalProfile
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTOrderedPathWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathIndex
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathCutoffs
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLevelProductBound
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTInfinitePathWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTGradedAtoms
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.WeightedExponentialSeries
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTShiftedPathSums
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathMoments
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathRewards
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierDerivativeLimit
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathFourierTransform
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelBounds
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LatticeStripShift
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceLog
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceStep
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLogProfileFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRenewalFourierWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelStripSeries
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceFixedPoint
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceTaylor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceStripThreshold
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodicFourierShift
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LatticeStripRelativeError
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTStrip
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTBalanceStrip
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTBalanceRemainder
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LeadingBalanceHarmonic
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalBalanceLeadingFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovSmallSpanTheorem
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ClosedBoundaryFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceEnvelope
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.InteriorFourierDerivatives
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.HalfPlaneProfileBoundary
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedLaplaceRates
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BoundaryLaplaceExtraction

/-!
# Oscillations in LZ78 Redundancy for Markov Sources — Top-Level Guarded Entry Point

Re-exports and axiom-guards checked results supporting
*Oscillations in LZ78 Redundancy for Markov Sources*:

- **Section II (Markov Setup & Balance Contraction):**
  `PosMarkov.existsUnique_stationary`, `PosMarkov.existsUnique_fundCol`,
  `PosMarkov.isNonlattice_or_isLattice`, `PosMarkov.exists_int_cost_eq_potential_diff`,
  `balanceMap_contraction`, `existsUnique_balanceFixedPoint`, `continuous_balanceFixedPoint`,
  `balanceFixedPoint_periodic`, `balanceFixedPoint_const`.
- **Section II–III & Theorem 1 (`theorem_markov_lz78_profile`):**
  `log_factorial_sandwich`, `idealLZ78Cost_sandwich`, `dstInsert_preserves_one_missing`,
  `taylorRecurrence_eq_prodUInvPartial`, `redundancy_expansion_of_bracketing`,
  `markovRenewalInput_of_scalar`, `adaptiveTapeGood_prob`,
  `stationaryMarkovSourceRho_eq_tape`, `theorem_markov_lz78_profile`.
- **Section III.A–B (Common Fourier Weights Eq. (6) & Binary Discrepancy):**
  `PosMarkov.prodU_mul_prodUInv`, `PosMarkov.sum_alphaWeight`, `PosMarkov.sum_betaWeight`,
  `PosMarkov.sum_betaWeight_row`, `norm_sq_fourierKernel`, `fourierKernel_ne_zero`,
  `existsUnique_binaryParam`, `binaryCounterexample_isLattice`,
  `binary_discrepancy_first_harmonic_ne_zero`, `binary_discrepancy_phase_sum_ne_zero`.
- **Section IV & Theorem 2 (`theorem_small_span`, `theorem_compact_local_finiteness`):**
  `simultaneous_phase_alignment`, `exists_aligned_harmonic_ge`,
  `theorem_small_span`, `theorem_compact_local_finiteness`.
- **Section V (Complexified Balance Fibers & Isolated-Fiber Obstruction):**
  `deriv2_canonicalHalfPlaneDepth`, `deriv2_canonicalHalfPlaneMark`,
  `exists_equiv_canonicalBalanceJacobian`, `exists_canonicalBalanceCurve_of_constant`,
  `exists_stable_boundary_contact`, `irredCurve_has_finite_boundary_point`, `laplace_geometric_uniqueness`,
  `monic_poly_min_vanishing_deriv`, `isolated_fibers_rate_sum_contradiction`.
- **Section VI & Appendix D (Shifted Classes, Harmonic Barriers & `2 ≤ s ≤ 4`):**
  `proper_subset_means_linearIndependent`, `quotient_preserves_linearIndependent`,
  `harmonicBarrier_nonneg`, `one_le_harmonicBarrier_iff`, `tendsto_mul_harmonicBarrier`,
  `two_shifted_classes_card_ge_four`, `no_two_shifted_classes_le_four`,
  `five_state_exactly_two_pairs`.
- **Section VII and Theorem 3:**
  `pairCoeff_tendsto_zero_forces_norm_eq`, `pairCoeff_residue_translation_forces_u_eq_one`,
  `pairCoeff_tendsto_zero_forces_phase_sign`, `algebraic_Q_inv_of_lattice_matrix`,
  `shift_recurrence_eventually_zero`, `exact_cancellation_implies_Q_nat`,
  `five_state_Q_mem_two_three_five`, `phase_alignment_of_prime_Q`,
  `Q_eq_two_impossible_of_odd_parity`, `exists_functional_killing_top_nonconst`,
  `left_half_plane_exp_bound`, `expanding_circle_lower_bound`,
  `uncountable_interior_lifts_of_null_trace`.
  The final theorem `theorem_markov_lz78` discharges the nonconstancy assumption
  of `theorem_main` for the stationary operational source by
  `canonicalDefect_isolation_le_four` and `canonicalDefect_isolation_five`.
  The latter uses `exists_aligned_configuration`, `DefectPair.entire`,
  `DefectPair.many_unshifted` and `DefectPair.diagonal_curve` to avoid the
  expanding-circle and null-trace arguments.
- **Examples of a renewal reward and a half-disc (these do not prove the cited inputs):**
  `janson_nonvacuity_zero`, `trivialBoundaryHalfDisc`.
-/

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

noncomputable section

open Complex Set

/-- Restriction to an open subdomain follows by applying the proper
image theorem to the identity map. -/
private theorem analytic_restrict_of_closed {s : ℕ} {D : DemaillyAnalyticSetInput}
    {U W C : Set (Fin s → ℂ)} (hU : IsOpen U) (hW : IsOpen W)
    (hC : D.IsAnalyticSet U C) (hclosed : IsClosed {z : U | z.val ∈ C}) :
    D.IsAnalyticSet (U ∩ W) (C ∩ W) := by
  have hid : HolomorphicOn (fun z => z) U := differentiableOn_id
  have hrel : IsClosed ((Subtype.val : U → (Fin s → ℂ)) ⁻¹' C) := hclosed
  rw [isClosed_induced_iff] at hrel
  obtain ⟨F, hF, heq⟩ := hrel
  have he (z : Fin s → ℂ) (hz : z ∈ U) : z ∈ F ↔ z ∈ C := by
    change (⟨z, hz⟩ : U) ∈ Subtype.val ⁻¹' F ↔ (⟨z, hz⟩ : U) ∈ Subtype.val ⁻¹' C
    rw [heq]
  have hX : (fun z : Fin s → ℂ => z) '' C ∩ (U ∩ W) = C ∩ W := by
    rw [image_id', ← inter_assoc, inter_eq_self_of_subset_left (D.analytic_subset hC)]
  rw [← hX]
  refine D.proper_image_analytic hU (hU.inter hW) hC hid ?_
  intro K hK hc
  have hEq : C ∩ (fun z : Fin s → ℂ => z) ⁻¹' K = F ∩ K := by
    ext z
    exact ⟨fun h => ⟨(he z (hK h.2).1).mpr h.1, h.2⟩,
      fun h => ⟨(he z (hK h.2).1).mp h.1, h.2⟩⟩
  rw [hEq]
  exact hc.inter_left hF

/-- The proper coordinate image is analytic off the removed plane,
with finite fibers there. This alone does not supply normalization
of the continued curve. -/
theorem analytic_projection_finite_fibers {s m : ℕ} {D : DemaillyAnalyticSetInput}
    {C : Set (Fin s → ℂ)} (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    {p : Fin s → ℂ} {r : ℝ} {V : Set (Fin m → ℂ)} (hV : IsOpen V)
    (e : Fin m → Fin s)
    (hproper : ∀ K ⊆ V \ ImagSubspace m, IsCompact K →
      IsCompact ((C ∩ Metric.ball p r) ∩ (fun z k => z (e k)) ⁻¹' K)) :
    let f := fun z : Fin s → ℂ => fun k => z (e k)
    let X := C ∩ Metric.ball p r
    D.IsAnalyticSet (V \ ImagSubspace m) (f '' X ∩ (V \ ImagSubspace m)) ∧
      ∀ y ∈ V \ ImagSubspace m, (X ∩ f ⁻¹' {y}).Finite := by
  intro f X
  let U := RightHalfPlanePow s ∩ Metric.ball p r
  have hU : IsOpen U := (isOpen_rightHalfPlanePow s).inter Metric.isOpen_ball
  have hX : D.IsAnalyticSet U X := analytic_restrict_of_closed (isOpen_rightHalfPlanePow s)
    Metric.isOpen_ball (D.irredCurve_isAnalytic hC) hclosed
  have hP : IsClosed (ImagSubspace m) := by
    rw [show ImagSubspace m = ⋂ i : Fin m, {z : Fin m → ℂ | (z i).re = 0} by
      ext z; simp [ImagSubspace]]
    exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_re.comp (continuous_apply i))
      continuous_const
  have hf : HolomorphicOn f U := by
    unfold HolomorphicOn f
    fun_prop
  refine ⟨D.proper_image_analytic hU (hV.sdiff hP) hX hf hproper, ?_⟩
  intro y hy
  apply D.compact_analytic_finite hU _ (hproper {y} (singleton_subset_iff.mpr hy) isCompact_singleton)
  have hg : HolomorphicOn (fun z => f z - y) U :=
    DifferentiableOn.sub hf (differentiableOn_const y)
  have he : X ∩ f ⁻¹' {y} = X ∩ {z ∈ U | f z - y = 0} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h => ⟨h.1, D.analytic_subset hX h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  exact D.inter_analytic hX (D.zeroSet_analytic hU hg)

/-- Demailly II.8.1(b), applied locally on the image of an open
piece of a pure one-dimensional space. A finite proper holomorphic
map onto a nonempty analytic image preserves pure dimension one. -/
def FiniteCurveImageDimensionInput (D : DemaillyAnalyticSetInput) : Prop :=
  ∀ {s m : ℕ} {U W C : Set (Fin s → ℂ)} {V : Set (Fin m → ℂ)}
    {f : (Fin s → ℂ) → Fin m → ℂ},
    IsOpen U → IsOpen W → IsOpen V → D.IsIrredCurve U C → HolomorphicOn f U →
    (∀ K ⊆ V, IsCompact K → IsCompact ((C ∩ W) ∩ f ⁻¹' K)) →
    (∀ y ∈ V, ((C ∩ W) ∩ f ⁻¹' {y}).Finite) →
    (f '' (C ∩ W) ∩ V).Nonempty → D.IsAnalyticSet V (f '' (C ∩ W) ∩ V) →
    D.IsAnalyticCurve V (f '' (C ∩ W) ∩ V)

/-- Continuation of the projected locus across the removed plane.
The returned curve contains the local image, without claiming that
its full normalization lifts to the original balance locus. -/
theorem projected_curve_continuation {s m : ℕ} {D : DemaillyAnalyticSetInput}
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    {C : Set (Fin s → ℂ)} (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    {p : Fin s → ℂ} (hp : p ∈ closure C) {r : ℝ} (hr : 0 < r)
    {V : Set (Fin m → ℂ)} (hV : IsOpen V) (e : Fin m → Fin s) (hm : 0 < m)
    (hpV : (fun k => p (e k)) ∈ V)
    (hpI : (fun k => p (e k)) ∈ ImagSubspace m)
    (hproper : ∀ K ⊆ V \ ImagSubspace m, IsCompact K →
      IsCompact ((C ∩ Metric.ball p r) ∩ (fun z k => z (e k)) ⁻¹' K)) :
    let f := fun z : Fin s → ℂ => fun k => z (e k)
    let Y := f '' (C ∩ Metric.ball p r) ∩ (V \ ImagSubspace m)
    D.IsAnalyticCurve (V \ ImagSubspace m) Y ∧ f p ∈ closure Y ∧ ∃ W Z, IsOpen W ∧ f p ∈ W ∧ W ⊆ V ∧
      D.IsAnalyticCurve W Z ∧ Y ∩ W ⊆ Z := by
  intro f Y
  have hf : Continuous f := continuous_pi fun k => continuous_apply (e k)
  have hcl : f p ∈ closure Y := by
    apply mem_closure_iff.mpr
    intro o ho hop
    obtain ⟨z, ⟨hzr, hzo, hzv⟩, hzc⟩ := mem_closure_iff.mp hp
      (Metric.ball p r ∩ f ⁻¹' (o ∩ V))
      (Metric.isOpen_ball.inter ((ho.inter hV).preimage hf))
      ⟨Metric.mem_ball_self hr, hop, hpV⟩
    refine ⟨f z, hzo, ⟨z, ⟨hzc, hzr⟩, rfl⟩, hzv, fun h => ?_⟩
    exact (D.irredCurve_subset hC hzc (e ⟨0, hm⟩)).ne' (h ⟨0, hm⟩)
  obtain ⟨han, hfin⟩ := analytic_projection_finite_fibers hC hclosed hV e hproper
  have hP : IsClosed (ImagSubspace m) := by
    rw [show ImagSubspace m = ⋂ i : Fin m, {z : Fin m → ℂ | (z i).re = 0} by
      ext z; simp [ImagSubspace]]
    exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_re.comp (continuous_apply i))
      continuous_const
  have hf' : HolomorphicOn f (RightHalfPlanePow s) := by
    unfold HolomorphicOn f
    fun_prop
  have hne : Y.Nonempty := by
    obtain ⟨z, _, hz⟩ := mem_closure_iff.mp hcl univ isOpen_univ (mem_univ _)
    exact ⟨z, hz⟩
  have hcurve := hdim (isOpen_rightHalfPlanePow s) Metric.isOpen_ball (hV.sdiff hP)
    hC hf' hproper hfin hne han
  exact ⟨hcurve, hcl, hdumas hV hpV hpI hcurve hcl⟩

/-- Once a normalized chart is occupied on the right and imaginary
on the diameter, shrinking it gives the positive derivatives required
for coefficient extraction, with the same lifts on the smaller chart. -/
theorem exists_boundaryHalfDisc_of_chart {m : ℕ} {r : ℝ} (hr : 0 < r)
    {Y : Set (Fin m → ℂ)} (f : ℂ → Fin m → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (fun w => f w i) (Metric.ball 0 r))
    (hi : ∀ w ∈ Metric.ball (0 : ℂ) r, w.re = 0 → f w ∈ ImagSubspace m)
    (hp : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.re → f w ∈ RightHalfPlanePow m ∩ Y) :
    ∃ (p : Fin m → ℂ) (B : BoundaryHalfDisc m p),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re → B.f w ∈ Y := by
  obtain ⟨z, ρ, hz, hρ, hsub, hreg⟩ := exists_regular_subdisc hr f hg hi
    (fun w hw hw' => (hp w hw hw').1)
  exact ⟨f z, ⟨z, hz, ρ, hρ, f, fun i => (hg i).mono hsub, rfl,
    fun w hw => hi w (hsub hw), hreg, fun w hw h => (hp w (hsub hw) h).1⟩,
    fun w hw h => (hp w (hsub hw) h).2⟩

open Filter
open scoped Topology

/-- Standard local facts on complex analytic curves. The local
parametrization is Demailly II.4.19, II.4.27 and Dumas Lemma 7.3:
on each branch choose a coordinate nonzero on its tangent line,
shear the other coordinates to straighten that line and undo the
shear after parametrization. The coordinate may depend on the branch.
The third field is II.4.26 at a smooth point, with non-isolation
required to exclude a zero-dimensional germ. -/
structure LocalCurveInput (D : DemaillyAnalyticSetInput) where
  Regular : ∀ {m : ℕ}, Set (Fin m → ℂ) → (Fin m → ℂ) → Prop
  relatively_closed : ∀ {m : ℕ} {U C : Set (Fin m → ℂ)}, IsOpen U →
    D.IsAnalyticCurve U C → ∀ y ∈ closure C, y ∈ U → y ∈ C
  equal_germ : ∀ {m : ℕ} {U V C Y : Set (Fin m → ℂ)} {y : Fin m → ℂ},
    IsOpen U → IsOpen V → D.IsAnalyticCurve U C → D.IsAnalyticCurve V Y →
    y ∈ U → y ∈ V → y ∈ Y → y ∈ closure (Y \ {y}) → Regular C y →
    Y ∩ U ⊆ C → ∀ᶠ x in 𝓝 y, x ∈ C → x ∈ Y
  power_charts : ∀ {m : ℕ} {U C : Set (Fin m → ℂ)} {p : Fin m → ℂ},
    IsOpen U → D.IsAnalyticCurve U C → p ∈ U → p ∈ closure C →
    ∀ᶠ y in 𝓝 p, y ∈ C → y ≠ p →
      ∃ (i : Fin m) (k : ℕ) (r : ℝ) (γ : ℂ → Fin m → ℂ), k ≠ 0 ∧ 0 < r ∧ γ 0 = p ∧
        (∀ j, DifferentiableOn ℂ (fun t => γ t j) (Metric.ball 0 r)) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) r, γ t ∈ U ∩ C ∧ γ t i = p i + t ^ k ∧
          (t ≠ 0 → Regular C (γ t))) ∧ ∃ t ∈ Metric.ball (0 : ℂ) r, γ t = y
  no_isolated : ∀ {m : ℕ} {U C : Set (Fin m → ℂ)}, IsOpen U →
    D.IsIrredCurve U C → ∀ y ∈ C, y ∈ closure (C \ {y})

private theorem isClosed_imaginary_plane (m : ℕ) : IsClosed (ImagSubspace m) := by
  rw [show ImagSubspace m = ⋂ i : Fin m, {z : Fin m → ℂ | (z i).re = 0} by
    ext z; simp [ImagSubspace]]
  exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_re.comp (continuous_apply i))
    continuous_const

/-- A finite fiber cannot contain a relatively open neighborhood on
the original curve. Thus its image has no isolated points. -/
theorem projection_nonisolated {s m : ℕ} {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) {C : Set (Fin s → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    {W : Set (Fin s → ℂ)} (hW : IsOpen W)
    {V : Set (Fin m → ℂ)} (hV : IsOpen V)
    {f : (Fin s → ℂ) → Fin m → ℂ} (hf : Continuous f)
    (hfin : ∀ y ∈ V, ((C ∩ W) ∩ f ⁻¹' {y}).Finite) :
    let Y := f '' (C ∩ W) ∩ V
    ∀ y ∈ Y, y ∈ closure (Y \ {y}) := by
  intro Y y hy
  obtain ⟨⟨z, ⟨hzc, hzw⟩, rfl⟩, hzv⟩ := hy
  apply mem_closure_iff.mpr
  intro o ho hzo
  let F := (C ∩ W) ∩ f ⁻¹' {f z}
  have hF : F.Finite := hfin _ hzv
  have hn := L.no_isolated (isOpen_rightHalfPlanePow s) hC z hzc
  obtain ⟨w, ⟨⟨hww, hwo, hwv⟩, hwF⟩, hwc, hwz⟩ := mem_closure_iff.mp hn
    ((W ∩ f ⁻¹' (o ∩ V)) ∩ (F \ {z})ᶜ)
    ((hW.inter ((ho.inter hV).preimage hf)).inter hF.sdiff.isClosed.isOpen_compl)
    ⟨⟨hzw, hzo, hzv⟩, fun h => h.2 rfl⟩
  exact ⟨f w, hwo, ⟨⟨w, ⟨hwc, hww⟩, rfl⟩, hwv⟩, fun he => hwF ⟨⟨⟨hwc, hww⟩, he⟩, hwz⟩⟩

/-- Recover an occupied normalized chart from a continued analytic
curve. The proof does not require lifting its continuation. -/
theorem exists_halfDisc_of_continuation {m : ℕ} {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D)
    {V U Z Y : Set (Fin m → ℂ)} {p : Fin m → ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U ⊆ V) (hpU : p ∈ U)
    (hpI : p ∈ ImagSubspace m) (hpY : p ∈ closure Y)
    (hZ : D.IsAnalyticCurve U Z) (hY : D.IsAnalyticCurve (V \ ImagSubspace m) Y)
    (hsub : Y ∩ U ⊆ Z) (hpos : Y ⊆ RightHalfPlanePow m)
    (hno : ∀ y ∈ Y, y ∈ closure (Y \ {y})) (hm : 0 < m) :
    ∃ (q : Fin m → ℂ) (B : BoundaryHalfDisc m q),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re → B.f w ∈ Y := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hne (y : Fin m → ℂ) (hy : y ∈ Y) : y ∉ ImagSubspace m :=
    fun he => (hpos hy j₀).ne' (he j₀)
  have hpZ : p ∈ closure Z := by
    apply mem_closure_iff.mpr
    intro o ho hop
    obtain ⟨z, ⟨hzo, hzu⟩, hzy⟩ := mem_closure_iff.mp hpY (o ∩ U) (ho.inter hU) ⟨hop, hpU⟩
    exact ⟨z, hzo, hsub ⟨hzy, hzu⟩⟩
  obtain ⟨o, ho, hpo, hos⟩ := mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hpU) (L.power_charts hU hZ hpU hpZ))
  obtain ⟨y, hyo, hyy⟩ := mem_closure_iff.mp hpY o hpo hos
  obtain ⟨hyU, hcov⟩ := ho hyo
  obtain ⟨i, k, r, γ, hk, hr, _, hγ, hγZ, t, ht, hty⟩ := hcov
    (hsub ⟨hyy, hyU⟩) (fun he => hne y hyy (he ▸ hpI))
  have hop := hV.sdiff (isClosed_imaginary_plane m)
  have hopen (u : ℂ) (hu : u ∈ Metric.ball 0 r) (hu₀ : u ≠ 0) (huy : γ u ∈ Y) :
      ∀ᶠ v in 𝓝 u, γ v ∈ Y := by
    have huU := (hγZ u hu).1.1
    have hs := L.equal_germ hU hop hZ hY huU ⟨hUV huU, hne _ huy⟩ huy (hno _ huy)
      ((hγZ u hu).2.2 hu₀) hsub
    have hc : ContinuousAt γ u := continuousAt_pi.mpr fun j =>
      ((hγ j).differentiableAt (Metric.isOpen_ball.mem_nhds hu)).continuousAt
    filter_upwards [Metric.isOpen_ball.eventually_mem hu, hc.eventually hs] with v hv h
    exact h (hγZ v hv).1.2
  have hclosed (u : ℂ) (hu : u ∈ Metric.ball 0 r) (hcl : γ u ∈ closure Y) (hn : γ u ∉ Y) :
      γ u ∈ ImagSubspace m := by
    by_contra h
    exact hn (L.relatively_closed hop hY _ hcl ⟨hUV (hγZ u hu).1.1, h⟩)
  have hpow (u : ℂ) (hu : u ∈ Metric.ball 0 r) : (γ u i).re = (u ^ k).re := by
    rw [(hγZ u hu).2.1, Complex.add_re, hpI i, zero_add]
  obtain ⟨ρ, f, hρ, hf, hfi, hfy⟩ := exists_occupied_diameter_of_power_chart
    (Y := Y) (fun z hz => hpos hz) hr hk i γ hγ hpow
    ⟨t, ht, by rwa [hty]⟩ hopen hclosed
  exact exists_boundaryHalfDisc_of_chart hρ f hf hfi (fun w hw hw' =>
    ⟨hpos (hfy w hw hw'), hfy w hw hw'⟩)

/-- A proper projection away from the imaginary plane admits local lifts
of an occupied boundary half-disc. -/
theorem exists_halfDisc_of_proper {s m : ℕ} {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    (hdumas : DumasContinuationInput D) {C : Set (Fin s → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    {p : Fin s → ℂ} (hp : p ∈ closure C)
    (hm : 0 < m) (e : Fin m → Fin s)
    (he : ∀ i, i ∈ imaginaryIndices p ↔ ∃ k, e k = i)
    {W : Set (Fin s → ℂ)}
    (hprop : let f := fun z : Fin s → ℂ => fun k => z (e k)
      ∃ (r : ℝ) (V : Set (Fin m → ℂ)), 0 < r ∧ Metric.closedBall p r ⊆ W ∧
        IsOpen V ∧ f p ∈ V ∧ ∀ K ⊆ V \ ImagSubspace m, IsCompact K →
          IsCompact ((C ∩ Metric.ball p r) ∩ f ⁻¹' K)) :
    ∃ (q : Fin m → ℂ) (B : BoundaryHalfDisc m q),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
        ∃ z ∈ C ∩ W, ∀ j, z (e j) = B.f w j := by
  let f := fun z : Fin s → ℂ => fun j => z (e j)
  have hf : Continuous f := continuous_pi fun j => continuous_apply (e j)
  obtain ⟨r,V,hr,hrW,hV,hpV,hproper⟩ := hprop
  let Y := f '' (C ∩ Metric.ball p r) ∩ (V \ ImagSubspace m)
  have hpI : f p ∈ ImagSubspace m := fun j =>
    (Finset.mem_filter.mp ((he _).mpr ⟨j, rfl⟩)).2
  obtain ⟨hY, hpY, U, Z, hU, hpU, hUV, hZ, hsub⟩ :=
    projected_curve_continuation hdim hdumas hC hclosed hp hr hV e hm hpV hpI hproper
  have hpos : Y ⊆ RightHalfPlanePow m := by
    rintro _ ⟨⟨z, ⟨hz, _⟩, rfl⟩, _⟩ j
    exact D.irredCurve_subset hC hz (e j)
  have hfin := (analytic_projection_finite_fibers hC hclosed hV e hproper).2
  have hno := projection_nonisolated L hC Metric.isOpen_ball
    (hV.sdiff (isClosed_imaginary_plane m)) hf hfin
  obtain ⟨q, B, hB⟩ := exists_halfDisc_of_continuation L hV hU hUV hpU hpI hpY hZ hY
    hsub hpos hno hm
  refine ⟨q, B, fun w hw hw' => ?_⟩
  obtain ⟨z, ⟨hz, hzr⟩, heq⟩ := (hB w hw hw').1
  exact ⟨z, ⟨hz, hrW (Metric.ball_subset_closedBall hzr)⟩, fun j => congrFun heq j⟩

/-- Appendix C for the canonical defect sum. The half-disc has lifts
in every prescribed neighborhood of the chosen minimal boundary point.
No continuation of a lift is asserted. -/
theorem exists_markov_projected_halfDisc {s m : ℕ} {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    (hdumas : DumasContinuationInput D) (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) {C : Set (Fin s → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    (hbal : ∀ z ∈ C, ∀ j, ∑ i, canonicalHalfPlaneDefect M d i (z i) j = 0)
    {p : Fin s → ℂ} (hp : p ∈ closure C)
    (hstable : ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow s →
        imaginaryIndices z = imaginaryIndices p)
    (hm : 0 < m) (e : Fin m → Fin s)
    (he : ∀ i, i ∈ imaginaryIndices p ↔ ∃ k, e k = i)
    (hiso : ∀ᶠ z in 𝓝 p,
      (∑ i ∈ (imaginaryIndices p)ᶜ, canonicalHalfPlaneDefect M d i (z i)) =
      (∑ i ∈ (imaginaryIndices p)ᶜ, canonicalHalfPlaneDefect M d i (p i)) →
      ∀ i ∉ imaginaryIndices p, z i = p i)
    {W : Set (Fin s → ℂ)} (hW : W ∈ 𝓝 p) :
    ∃ (q : Fin m → ℂ) (B : BoundaryHalfDisc m q),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
        ∃ z ∈ C ∩ W, ∀ j, z (e j) = B.f w j := by
  exact exists_halfDisc_of_proper L hdim hdumas hC hclosed hp hm e he
    (exists_proper_canonical_projection M hd (D.irredCurve_subset hC) hclosed
      hbal hp hstable e he hiso hW)

theorem exists_matching_rate_germs {s m : ℕ} {ι : Type*} [Countable ι]
    {C : Set (Fin s → ℂ)}
    {q : Fin m → ℂ} (B : BoundaryHalfDisc m q) (e : Fin m → Fin s)
    (hhom : ∀ i j (u b : ℝ), 0 < u →
      ¬ {x ∈ C | x (e i) = (u : ℂ) * x (e j) + (b : ℂ) * I}.Countable → b = 0 ∧
        ∀ x ∈ C, x (e i) = (u : ℂ) * x (e j))
    (hlift : ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
      ∃ z ∈ C, ∀ j, z (e j) = B.f w j)
    (a : ι → Fin m) (freq : ι → ℝ) (hfreq : ∀ i, 0 < freq i)
    {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ Metric.ball B.ζ0 B.r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hre : z₀.re = 0) :
    ∃ z ∈ W, z.re = 0 ∧ ∀ i j,
      freq i * (deriv (fun w => B.f w (a i)) z).re =
      freq j * (deriv (fun w => B.f w (a j)) z).re →
      (∀ w ∈ Metric.ball B.ζ0 B.r,
        (freq i : ℂ) * B.f w (a i) = (freq j : ℂ) * B.f w (a j)) ∧
      ∀ x ∈ C, freq i * (x (e (a i))).re = freq j * (x (e (a j))).re := by
  let U := Metric.ball B.ζ0 B.r
  let V := U ∩ RightHalfPlane
  have hU : IsOpen U := Metric.isOpen_ball
  have hc : IsPreconnected U := (convex_ball _ _).isPreconnected
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const Complex.continuous_re)
  let v := B.ζ0 + ((B.r / 2 : ℝ) : ℂ)
  have hv : v ∈ V := by
    have hr := B.hr
    constructor
    · simp only [U, v, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ B.r / 2 by positivity)]
      exact half_lt_self hr
    · change 0 < v.re
      simp only [v, Complex.add_re, B.hζ0_re, zero_add, Complex.ofReal_re]
      positivity
  have hunc (k : Fin m) : ¬ ((fun w => B.f w k) '' V).Countable := by
    refine uncountable_coordinate_image hc hV ⟨v, hv⟩ inter_subset_left
      ((B.holo k).analyticOnNhd hU) ?_
    intro c heq
    have he : B.f v k = B.f B.ζ0 k := (heq hv.1).trans (heq (Metric.mem_ball_self B.hr)).symm
    exact (B.in_rhp v hv.1 hv.2 k).ne' (by rw [he, B.imag_on_diam _ (Metric.mem_ball_self B.hr) B.hζ0_re])
  let g := fun i w => (freq i : ℂ) * B.f w (a i)
  have hg (i : ι) : DifferentiableOn ℂ (g i) U :=
    (differentiableOn_const _).mul (B.holo (a i))
  obtain ⟨z, hz, hzr, hmatch⟩ := exists_regular_rate_point hU hc g hg hW hWU hz₀ hre
  refine ⟨z, hz, hzr, fun i j hij => ?_⟩
  have hd (k : ι) : deriv (g k) z =
      ((freq k * (deriv (fun w => B.f w (a k)) z).re : ℝ) : ℂ) := by
    have h := ((B.holo (a k)).differentiableAt (hU.mem_nhds (hWU hz))).hasDerivAt
    rw [show deriv (g k) z = _ from (h.const_mul (freq k : ℂ)).deriv, Complex.ofReal_mul]
    exact congrArg ((freq k : ℂ) * ·) (Complex.ext rfl (B.deriv_pos_on_diam z (hWU hz) hzr (a k)).2)
  have hrel := hmatch i j (by rw [hd, hd, hij])
  let b := (g i z - g j z).im / freq i
  let u := freq j / freq i
  have hli : (freq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hfreq i).ne'
  have hconst : g i z - g j z = (freq i : ℂ) * ((b : ℂ) * I) := by
    apply Complex.ext
    · simp [g, B.imag_on_diam z (hWU hz) hzr]
    · simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_im, mul_one, zero_mul, add_zero, b]
      have := (hfreq i).ne'
      field_simp
  have hl : ¬ {x ∈ C | x (e (a i)) = (u : ℂ) * x (e (a j)) + (b : ℂ) * I}.Countable := by
    intro hcount
    apply hunc (a i)
    refine (hcount.image (fun x => x (e (a i)))).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, he⟩ := hlift w hw.1 hw.2
    refine ⟨x, ⟨hx, ?_⟩, he _⟩
    rw [he, he]
    have h := (hrel w hw.1).trans hconst
    change (freq i : ℂ) * B.f w (a i) - (freq j : ℂ) * B.f w (a j) = _ at h
    apply mul_left_cancel₀ hli
    rw [mul_add, ← mul_assoc, show (freq i : ℂ) * (u : ℂ) = (freq j : ℂ) by
      rw [show u = freq j / freq i from rfl, Complex.ofReal_div]; field_simp]
    linear_combination h
  obtain ⟨hb,hx⟩ := hhom (a i) (a j) u b (div_pos (hfreq _) (hfreq _)) hl
  constructor
  · intro w hw
    exact sub_eq_zero.mp ((hrel w hw).trans (by rw [hconst,hb,Complex.ofReal_zero,zero_mul,mul_zero]))
  intro x hxc
  rw [hx _ hxc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold u
  have := (hfreq i).ne'
  field_simp

/-- A countable family of positive, real multiples of the lifted
coordinates admits simultaneous phase matching on the diameter.
The real-axis intersection is used via the homogeneous-lift property. -/
theorem exists_matching_phase_point {s m : ℕ} {ι : Type*} [Countable ι]
    {C : Set (Fin s → ℂ)} {D : DemaillyAnalyticSetInput}
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (harc : (C ∩ range (canonicalBalanceArc M hJ)).Nonempty)
    {q : Fin m → ℂ} (B : BoundaryHalfDisc m q) (e : Fin m → Fin s)
    (hlift : ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
      ∃ z ∈ C, ∀ j, z (e j) = B.f w j)
    (a : ι → Fin m) (freq : ι → ℝ) (hfreq : ∀ i, 0 < freq i)
    {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ Metric.ball B.ζ0 B.r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hre : z₀.re = 0) :
    ∃ z ∈ W, z.re = 0 ∧ ∀ i j,
      freq i * (deriv (fun w => B.f w (a i)) z).re =
      freq j * (deriv (fun w => B.f w (a j)) z).re →
      (freq i : ℂ) * B.f z (a i) = (freq j : ℂ) * B.f z (a j) := by
  obtain ⟨z,hz,hr,hg⟩ := exists_matching_rate_germs B e
    (fun i j u b _ h => homogeneous_of_uncountable_lifts hC M hJ harc _ _ u b h)
    hlift a freq hfreq hW hWU hz₀ hre
  exact ⟨z,hz,hr,fun i j h => (hg i j h).1 z (hWU hz)⟩

/-- An occupied diameter rules out a local analytic relation whose
derivative in the depth direction is nonzero along that diameter. -/
theorem no_regular_boundary_relation {s m : ℕ} [NeZero m]
    {C : Set (Fin s → ℂ)} {D : DemaillyAnalyticSetInput}
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (harc : (C ∩ range (canonicalBalanceArc M hJ)).Nonempty)
    {q : Fin m → ℂ} (B : BoundaryHalfDisc m q) (e : Fin m → Fin s)
    (hlift : ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
      ∃ z ∈ C, ∀ j, z (e j) = B.f w j)
    {d : ℝ} (hd : 0 < d) {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ Metric.ball B.ζ0 B.r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hre : z₀.re = 0)
    (P : BoundaryData m s → ℂ)
    (hP : ∀ z ∈ W, z.re = 0 → AnalyticAt ℂ P (boundaryData M d e (B.f z)) ∧
      fderiv ℂ P (boundaryData M d e (B.f z)) ((0,0),1) ≠ 0)
    (hvan : ∀ z ∈ W, 0 < z.re → P (boundaryData M d e (B.f z)) = 0) : False := by
  let Q := Real.exp d
  have hQ : 1 < Q := Real.one_lt_exp_iff.mpr hd
  let freq (p : (Fin m × Fin s) × ℤ) := orbitBase M e p.1 * Q ^ p.2
  have hfreq (p) : 0 < freq p := mul_pos (Real.exp_pos _) (zpow_pos (Real.exp_pos _) _)
  obtain ⟨z, hz, hzr, hmatch⟩ := exists_matching_phase_point hC M hJ harc B e hlift
    (fun p => p.1.1) freq hfreq hW hWU hz₀ hre
  let r (i) := (deriv (fun x => B.f x i) z).re
  have hr (i) : 0 < r i := (B.deriv_pos_on_diam _ (hWU hz) hzr i).1
  have hd' (i) : deriv (fun x => B.f x i) z = (r i : ℂ) :=
    Complex.ext rfl (B.deriv_pos_on_diam _ (hWU hz) hzr i).2
  have hzero (i) := B.imag_on_diam _ (hWU hz) hzr i
  obtain ⟨σ,θ,hσ,hu,hc,ht⟩ := exists_coherent_boundary_phases Q (orbitBase M e)
    (fun p => r p.1) (fun p => B.f z p.1) (fun p => hzero p.1) (by
      intro p q hpq
      apply hmatch p q
      change freq p * r p.1.1 = freq q * r q.1.1
      rw [mul_comm, mul_comm _ (r q.1.1)]
      simpa only [freq, mul_assoc] using hpq)
  have hf (i) : AnalyticAt ℂ (fun x => B.f x i) z :=
    (B.holo i).analyticOnNhd Metric.isOpen_ball _ (hWU hz)
  obtain ⟨hana, hne⟩ := hP z hz hzr
  apply hne
  apply kills_depth_of_tiltedFlux M hd e r hr θ hu hc
  intro t ht'
  have htp := zero_lt_one.trans_le ht'
  have hjet := scaledJet_boundaryData M hd e B.f hf hzero r hr hd' hσ θ ht htp
  have hx := tendsto_approachPoint hQ hσ z t
  have hpos (k) : 0 < (approachPoint Q σ z t k).re := by
    simp only [approachPoint, Complex.add_re, hzr, zero_add, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (pow_pos (Real.exp_pos _) _)) htp
  refine hjet.kills hana ?_ ?_
  · refine tendsto_boundaryData M hd e (fun i => (hzero i).ge)
      (tendsto_pi_nhds.mpr fun i => (hf i).continuousAt.tendsto.comp hx) ?_
    filter_upwards [hx.eventually (hW.mem_nhds hz)] with k hk
    exact fun i => (B.in_rhp _ (hWU hk) (hpos k) i).le
  · filter_upwards [hx.eventually (hW.mem_nhds hz)] with k hk
    filter_upwards [hW.mem_nhds hk, (Complex.continuous_re.tendsto _).eventually
      (Ioi_mem_nhds (hpos k))] with w hw hp
    exact hvan w hw hp

/-- Consequently an occupied boundary graph cannot have a proper base
projection in any neighborhood where its lifts satisfy the given equations. -/
theorem no_lifted_graph {s m : ℕ} [NeZero m]
    {C : Set (Fin s → ℂ)} {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (harc : (C ∩ range (canonicalBalanceArc M hJ)).Nonempty)
    {d : ℝ} (hd : 0 < d) (e : Fin m → Fin s)
    {p : Fin s → ℂ} (F : (Fin s → ℂ) → BoundaryData m s)
    (hf : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ F x)
    (hi : ∀ᶠ x in 𝓝 p, (F x).1 = (F p).1 → x = p)
    (he : ∀ x ∈ C, F x = boundaryData M d e (fun j => x (e j)))
    (hoc : ∀ W ∈ 𝓝 p, ∃ (q : Fin m → ℂ) (B : BoundaryHalfDisc m q),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
        ∃ z ∈ C ∩ W, ∀ j, z (e j) = B.f w j) : False := by
  obtain ⟨W,hW,hc,hr⟩ := exists_local_graph_relation hD F hf hi
  obtain ⟨q,B,hB⟩ := hoc W hW
  let U := Metric.ball B.ζ0 B.r
  let X (w) := boundaryData M d e (B.f w)
  have hu : IsOpen U := Metric.isOpen_ball
  have hz : B.ζ0 ∈ U := Metric.mem_ball_self B.hr
  obtain ⟨hcont,hdiff⟩ := boundaryData_halfDisc M hd B e
  have him : ∀ w ∈ U, 0 ≤ w.re → X w ∈ F '' W := by
    apply closed_halfDisc_image hu hcont hc.isClosed
    intro w hw hp
    obtain ⟨z,⟨hzc,hzw⟩,heq⟩ := hB _ hw hp
    exact ⟨z,hzw,(he _ hzc).trans (congrArg (boundaryData M d e) (funext heq))⟩
  obtain ⟨P,ha,hvan,hn⟩ := hr _ (him _ hz B.hζ0_re.ge)
  apply hn
  refine boundary_relation_persists hu hz B.hζ0_re X ((0,0),1) hcont hdiff ?_ ha ?_
  · have hl (w) (hw : w ∈ U) (hp : 0 < w.re) : ∃ z ∈ C, ∀ j, z (e j) = B.f w j := by
      obtain ⟨z,hz',heq⟩ := hB _ hw hp
      exact ⟨z,hz'.1,heq⟩
    exact fun V hv hvu w hw h0 Q hQ heq =>
      no_regular_boundary_relation hC M hJ harc B e hl hd hv hvu hw h0 Q hQ heq
  · have ht := eventually_nhdsWithin_iff.mp
      ((hcont _ ⟨hz,B.hζ0_re.ge⟩).tendsto.eventually hvan)
    filter_upwards [hu.eventually_mem hz,ht] with w hw h
    exact fun hp => h ⟨hw,hp⟩ (him w hw hp)

/-- Local discreteness of the actual defect sum on a proper nonempty
coordinate subset. Coordinates outside that subset are unconstrained. -/
def IsolatedCanonicalDefectFibers {s : ℕ} (M : PosMarkov s) (d : ℝ) : Prop :=
  ∀ J : Finset (Fin s), J.Nonempty → J ≠ Finset.univ →
  ∀ p : Fin s → ℂ, (∀ i ∈ J, 0 < (p i).re) →
  ∀ᶠ z in 𝓝 p, (∑ i ∈ J, canonicalHalfPlaneDefect M d i (z i)) =
      (∑ i ∈ J, canonicalHalfPlaneDefect M d i (p i)) → ∀ i ∈ J, z i = p i

/-- Section V for the canonical profile. This includes the all-imaginary
case, where the central total mass may be zero. -/
theorem canonical_profile_nonconstant_of_isolation {s : ℕ} {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hi : IsolatedCanonicalDefectFibers M d)
    (b : ℝ) :
    ¬ ∀ x, M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M)) x = b := by
  intro hB
  obtain ⟨C,hC,hcl,hunc,hbal,hb⟩ := exists_canonicalBalanceCurve_of_constant E M hJ hd hB
  have harc : (C ∩ range (canonicalBalanceArc M hJ)).Nonempty :=
    by
      by_contra h
      exact hunc ((Set.not_nonempty_iff_eq_empty.mp h).symm ▸ Set.countable_empty)
  obtain ⟨p,hp,hI,hpos,hst⟩ := exists_stable_boundary_contact (D.irredCurve_subset hC) hb
  let I := imaginaryIndices p
  have hiso : ∀ᶠ z in 𝓝 p,
      (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (z i)) =
      (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (p i)) → ∀ i ∉ I, z i = p i := by
    by_cases hn : (Iᶜ : Finset (Fin s)).Nonempty
    · have hne : Iᶜ ≠ Finset.univ := by
        obtain ⟨i,hi⟩ := hI
        exact fun h => Finset.mem_compl.mp (h.symm ▸ Finset.mem_univ i) hi
      filter_upwards [hi Iᶜ hn hne p (fun i h => hpos i (Finset.mem_compl.mp h))] with z hz
      exact fun he i h => hz he i (Finset.mem_compl.mpr h)
    · exact Eventually.of_forall fun z _ i h => (hn ⟨i,Finset.mem_compl.mpr h⟩).elim
  have hl := fun z hz => (hbal z hz).1
  by_cases hall : I = Finset.univ
  · let _ : NeZero s := ⟨M.s_pos.ne'⟩
    have he (i) : i ∈ imaginaryIndices p ↔ ∃ k, id k = i := by
      change i ∈ I ↔ _
      simp [hall]
    obtain ⟨q,B,hoc⟩ := exists_markov_projected_halfDisc L hdim hdumas M hd.1 hC hcl
      hl hp.1 hst M.s_pos id he hiso (Filter.univ_mem : Set.univ ∈ 𝓝 p)
    have hBC (w) (hw : w ∈ Metric.ball B.ζ0 B.r) (ht : 0 < w.re) : B.f w ∈ C := by
      obtain ⟨x,hx,h⟩ := hoc w hw ht
      exact (show x = B.f w from funext h) ▸ hx.1
    obtain ⟨w,hw,h0,hsl⟩ := exists_slit_halfDisc_center B
    refine no_lifted_graph hD hC M hJ harc hd.1 id (p := B.f w)
      (complementaryGraph M d b Finset.univ id)
      (complementaryGraph_differentiable M hd.1 b _ _ (by simp) hsl)
      (Eventually.of_forall fun x hx => congrArg Prod.fst hx) ?_
      (fun _ h => halfDisc_recenter B hBC hw h0 h)
    intro x hx
    have ha (j) : x j = ∑ i, canonicalHalfPlaneMark M d i j (x i) := by
      have h := hl x hx j
      rwa [← canonicalBalanceResidual_eq_sum, canonicalBalanceResidual, sub_eq_zero] at h
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext j
      simpa [complementaryGraph,boundaryData] using ha j
    · simpa [complementaryGraph,boundaryData] using (hbal x hx).2.symm
  · have hsl : (∑ i, p i) ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      rw [Complex.re_sum]
      have hn : ∃ i, i ∉ I := by
        by_contra! h
        exact hall (Finset.eq_univ_of_forall h)
      obtain ⟨j,hj⟩ := hn
      refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,hpos j hj⟩
      by_cases h : i ∈ I
      · exact (Finset.mem_filter.mp h).2.ge
      · exact (hpos i h).le
    let m := Fintype.card ↥I
    have hm : 0 < m := Fintype.card_pos_iff.mpr (by
      obtain ⟨i,hi⟩ := hI
      exact ⟨⟨i,hi⟩⟩)
    let _ : NeZero m := ⟨hm.ne'⟩
    let e : Fin m ≃ ↥I := (Fintype.equivFin ↥I).symm
    let a (k : Fin m) := (e k).val
    have he (i) : i ∈ imaginaryIndices p ↔ ∃ k, a k = i := by
      constructor
      · intro h
        obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
        exact ⟨k,congrArg Subtype.val hk⟩
      · rintro ⟨k,rfl⟩
        exact (e k).property
    exact no_lifted_graph hD hC M hJ harc hd.1 a (complementaryGraph M d b I a)
      (complementaryGraph_differentiable M hd.1 b I a hpos hsl)
      (complementaryGraph_isolated M d b I e hiso)
      (fun x hx => complementaryGraph_eq M d b I e x (hl x hx) (hbal x hx).2)
      (fun _ h => exists_markov_projected_halfDisc L hdim hdumas M hd.1 hC hcl
        hl hp.1 hst hm a he hiso h)

/-- A single defect coordinate is locally separated by any off-diagonal
mark. Its derivative at one is strictly positive on the real ray. -/
theorem canonicalDefect_singleton_isolated {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d)
    (i j : Fin s) (hne : j ≠ i) {p : ℂ} (hp : 0 < p.re) :
    ∀ᶠ w in 𝓝 p, canonicalHalfPlaneDefect M d i w =
      canonicalHalfPlaneDefect M d i p → w = p := by
  let g := canonicalHalfPlaneMark M d i j
  have hU : IsOpen RightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hdg : DifferentiableOn ℂ g RightHalfPlane :=
    fun _ h => (differentiableAt_mark_rhp M hd.1 i j h).differentiableWithinAt
  have ha := hdg.analyticOnNhd hU
  have hsep : ∀ᶠ w in 𝓝[≠] p, g w ≠ g p := by
    by_contra h
    have hfreq : ∃ᶠ w in 𝓝[≠] p, g w = g p := h
    have hEq : EqOn g (fun _ => g p) RightHalfPlane :=
      ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_halfSpace_re_gt 0).isPreconnected hp hfreq
    have h1 : ((1 : ℝ) : ℂ) ∈ RightHalfPlane := by simp [RightHalfPlane]
    have hev : g =ᶠ[𝓝 ((1 : ℝ) : ℂ)] fun _ => g p :=
      (hU.eventually_mem h1).mono fun _ hw => hEq hw
    obtain ⟨hr,hpos,_⟩ := canonicalMarkDerivativeRow_spec M hJ hd (x := 1) one_pos i
    have hz := hev.deriv_eq
    rw [deriv_const',show deriv g _ = _ from hr j] at hz
    exact (Complex.ofReal_ne_zero.mpr (M.eps_pos.trans_le (hpos j)).ne') hz
  filter_upwards [eventually_nhdsWithin_iff.mp hsep] with w hw
  intro he
  by_contra hn
  apply hw hn
  simpa [canonicalHalfPlaneDefect,hne,g] using congrFun he j

theorem binary_canonicalDefect_isolation (M : PosMarkov 2)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) :
    IsolatedCanonicalDefectFibers M d := by
  intro J hJ' hproper p hp
  have hlt := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ J) hproper)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  have hpos := hJ'.card_pos
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have hi := canonicalDefect_singleton_isolated M hJ hd i j hj (hp i (Finset.mem_singleton_self i))
  filter_upwards [((continuous_apply i).tendsto p).eventually hi] with z hz
  simp only [Finset.sum_singleton,Finset.mem_singleton]
  exact fun h k hk => hk.symm ▸ hz h

/-- Operational form of the nonconstancy conclusion under the local
discreteness criterion, with the actual stationary source parser. -/
theorem theorem_markov_lz78_of_isolation {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 5)
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (hMc : McDiarmidFiniteTwoSidedInput)
    (hi : ∀ d, M.IsLattice d → IsolatedCanonicalDefectFibers M d) :
    let B := M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ l : ℝ, Tendsto (fun n => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ))
        atTop (𝓝 l)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 l) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) := by
  let Op := stationaryMarkovOperationalParser M hJ hMc
  have hm := theorem_main_from_janson hs hs' M (canonicalPoissonDSTData M)
    (markovRenewalInput_of_scalar hJ) Op (fun {_} _ hd => by
      rintro ⟨b,hb⟩
      exact canonical_profile_nonconstant_of_isolation E L hdim hdumas hD M hJ hd (hi _ hd) b hb)
  have he (n : ℕ) : operationalRho M Op.S Op.μ n = stationaryMarkovSourceRho M n :=
    (stationaryMarkovSourceRho_eq_tape M n).symm
  simp_rw [he] at hm
  exact hm

/-- Binary stationary Markov sources satisfy the full operational dichotomy. -/
theorem theorem_markov_lz78_binary
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov 2) (hJ : JansonScalarRenewalInput)
    (hMc : McDiarmidFiniteTwoSidedInput) :
    let B := M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (2 : ℝ) - 1 - B x)
    ((∃ l : ℝ, Tendsto (fun n => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ))
        atTop (𝓝 l)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 l) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) :=
  theorem_markov_lz78_of_isolation le_rfl (by decide) E L hdim hdumas hD M hJ hMc
    (fun _ hd => binary_canonicalDefect_isolation M hJ hd)

/-- Minimize over the projected systems, starting at the actual canonical
failure. Every strict subsystem must already be locally discrete. -/
theorem exists_minimal_projected_curve {s : ℕ} {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hs : s ≤ 5) (hfail : ¬ IsolatedCanonicalDefectFibers M d) :
    ∃ (m : ℕ) (S : ProjectedDefects M d m) (v : Fin s → ℂ) (C : Set (Fin m → ℂ)),
      (∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete) ∧
      D.IsIrredCurve (RightHalfPlanePow m) C ∧ IsClosed {z : RightHalfPlanePow m | z.val ∈ C} ∧
      ∀ z ∈ C, S.total z = v := by
  classical
  let Bad (m : ℕ) := ∃ S : ProjectedDefects M d m, ¬ S.Discrete
  have hbad : ∃ m, Bad m := by
    unfold IsolatedCanonicalDefectFibers at hfail
    obtain ⟨J,hfail⟩ := not_forall.mp hfail
    obtain ⟨_,hfail⟩ := Classical.not_imp.mp hfail
    obtain ⟨hj,hfail⟩ := Classical.not_imp.mp hfail
    obtain ⟨p,hfail⟩ := not_forall.mp hfail
    obtain ⟨hp,hfail⟩ := Classical.not_imp.mp hfail
    let m := Fintype.card ↥J
    let e : Fin m ≃ ↥J := (Fintype.equivFin ↥J).symm
    let u : Fin m ↪ Fin s := ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective⟩
    have hm : m < s := by
      have h := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ J) hj)
      simpa [m] using h
    let S := ProjectedDefects.original M hJ hd u hm
    let f (z : Fin s → ℂ) (i) := z (u i)
    have hf : Continuous f := continuous_pi fun i => continuous_apply (u i)
    have heq (z) : S.total (f z) = ∑ i ∈ J, canonicalHalfPlaneDefect M d i (z i) := by
      rw [← Finset.sum_attach J (fun i => canonicalHalfPlaneDefect M d i (z i))]
      exact e.sum_comp (fun i => canonicalHalfPlaneDefect M d i.val (z i.val))
    refine ⟨m,S,fun h => hfail ?_⟩
    filter_upwards [(hf.tendsto p).eventually (h (f p)
      (fun i => hp _ (e i).property))] with z hz
    intro h i hi
    have hh := hz ((heq z).trans (h.trans (heq p).symm))
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [f,u,Function.Embedding.coeFn_mk,hj] using congrFun hh j
  let m := Nat.find hbad
  have hmin (n) (hn : n < m) (R : ProjectedDefects M d n) : R.Discrete := by
    by_contra h
    exact hn.not_ge (Nat.find_min' hbad ⟨R,h⟩)
  obtain ⟨S,hS⟩ := Nat.find_spec hbad
  obtain ⟨p,hp⟩ := not_forall.mp hS
  obtain ⟨hp,hp'⟩ := Classical.not_imp.mp hp
  have hunc := S.uncountable_fiber (D := D) hd.1 hp hp'
  obtain ⟨C,hC,hcl,ht,_⟩ := S.exists_curve_meeting E hd.1 hs hmin
    (v := S.total p) hunc (fun _ h => h)
  exact ⟨m,S,S.total p,C,hmin,hC,hcl,ht⟩

private theorem eq_div_of_scaled_eq {a b r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : a*r = b*s) {x y : ℂ} (he : (a : ℂ)*x = (b : ℂ)*y) :
    x / (r : ℂ) = y / (s : ℂ) := by
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [← mul_assoc, he, ← mul_assoc, mul_right_comm (b : ℂ), mul_right_comm (a : ℂ),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul,h]

theorem no_regular_tangent_relation {s m k : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (e : Fin k → Fin s) (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (j : Fin k) (b : Fin s → ℂ)
    {q : Fin k → ℂ} (B : BoundaryHalfDisc k q)
    {C : Set (Fin m → ℂ)} (a : Fin k → Fin m)
    (hhom : ∀ i l (u h : ℝ), 0 < u →
      ¬ {x ∈ C | x (a i) = (u : ℂ) * x (a l) + (h : ℂ) * I}.Countable → h = 0 ∧
        ∀ x ∈ C, x (a i) = (u : ℂ) * x (a l))
    (hlift : ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
      ∃ z ∈ C, ∀ i, z (a i) = B.f w i)
    {p : Fin m → ℂ} (hp : p ∈ C) (hpos : ∀ i, 0 < (p i).re)
    {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ Metric.ball B.ζ0 B.r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hre : z₀.re = 0)
    (P : ((Fin s → ℂ) × ℂ) → ℂ) :
    let A := fun i => ((p (a i)).re : ℂ)
    let X := fun w => (b,0) + tangentProjection M d e T A j (boundaryData M d e (B.f w))
    AnalyticAt ℂ P (X z₀) → fderiv ℂ P (X z₀) (0,1) ≠ 0 →
    (∀ w ∈ U, 0 < w.re → P (X w) = 0) → False := by
  intro A X hP hne hvan
  let Y w := boundaryData M d e (B.f w)
  let H := tangentProjection M d e T A j
  let v (w : ℂ) (i : Fin k) := deriv (fun y => B.f y i) w
  let V w := T (markVelocity M d e (B.f w) (v w) - markVelocity M d e A (v w))
  have hf (w) (hw : w ∈ U) (i) : AnalyticAt ℂ (fun y => B.f y i) w :=
    (B.holo i).analyticOnNhd Metric.isOpen_ball _ (hsub hw)
  have hc : ContinuousOn X (U ∩ {w | 0 ≤ w.re}) :=
    continuousOn_const.add (H.continuous.comp_continuousOn
      ((boundaryData_halfDisc M hd B e).1.mono (Set.inter_subset_inter_left _ hsub)))
  have hdX (w) (hw : w ∈ U) (hp' : 0 < w.re) : HasDerivAt X (V w,v w j) w :=
    hasDerivAt_tangentProjection M hd e T A j b (v w)
      (fun i => (hf w hw i).differentiableAt.hasDerivAt) (B.in_rhp _ (hsub hw) hp')
  have hq : v z₀ j ≠ 0 := by
    intro h
    exact (B.deriv_pos_on_diam _ (hsub hz₀) hre j).1.ne' (congrArg Complex.re h)
  obtain ⟨x,hx,hx0,W,hW,hWU,⟨w,hw,hw0⟩,hreg⟩ :=
    regular_relation_detects_tangent hU hz₀ hre X V (fun w => v w j) hc hdX
      (hf _ hz₀ j).deriv.continuousAt hq P hP hne hvan
  let Q := Real.exp d
  have hQ : 1 < Q := Real.one_lt_exp_iff.mpr hd
  let freq (p : (Fin k × Fin s) × ℤ) := orbitBase M e p.1 * Q ^ p.2
  have hfreq (p) : 0 < freq p := mul_pos (Real.exp_pos _) (zpow_pos (Real.exp_pos _) _)
  obtain ⟨z,hz,hzr,hmatch⟩ := exists_matching_rate_germs B a hhom hlift
    (fun p => p.1.1) freq hfreq hW (hWU.trans hsub) hw hw0
  let r (i) := (v z i).re
  have hzb := hsub (hWU hz)
  have hr (i) : 0 < r i := (B.deriv_pos_on_diam _ hzb hzr i).1
  have hd' (i) : v z i = (r i : ℂ) := Complex.ext rfl (B.deriv_pos_on_diam _ hzb hzr i).2
  have hzero (i) := B.imag_on_diam _ hzb hzr i
  have heq (l n : (Fin k × Fin s) × ℤ)
      (h : r l.1.1 * orbitBase M e l.1 * Q ^ l.2 = r n.1.1 * orbitBase M e n.1 * Q ^ n.2) :
      freq l * r l.1.1 = freq n * r n.1.1 := by
    rw [mul_comm, mul_comm _ (r n.1.1)]
    simpa only [freq,mul_assoc] using h
  obtain ⟨σ,θ,hσ,hu,hcoh,ht⟩ := exists_coherent_boundary_phases Q (orbitBase M e)
    (fun p => r p.1) (fun p => B.f z p.1) (fun p => hzero p.1) (fun l n h =>
      (hmatch l n (heq l n h)).1 z hzb)
  let L := fderiv ℂ P (X z)
  let G := (L.comp (ContinuousLinearMap.inl ℂ (Fin s → ℂ) ℂ)).comp T
  obtain ⟨ha,hneq⟩ := hreg _ hz hzr
  have hL (t : ℝ) (ht' : 1 ≤ t) : G (tiltedFlux M d e r θ t).1.2 = 0 := by
    have htp := zero_lt_one.trans_le ht'
    have hjet := scaledJet_boundaryData M hd e B.f (hf _ (hWU hz)) hzero r hr hd' hσ θ ht htp
    have hx' := tendsto_approachPoint hQ hσ z t
    have hpos' (n) : 0 < (approachPoint Q σ z t n).re := by
      simp only [approachPoint, Complex.add_re, hzr, zero_add, Complex.ofReal_re]
      exact mul_pos (inv_pos.mpr (pow_pos (Real.exp_pos _) _)) htp
    let F := fun y => (b, (0:ℂ)) + H y
    have hF : AnalyticAt ℂ F (Y z) := analyticAt_const.add (H.analyticAt _)
    change AnalyticAt ℂ P (F (Y z)) at ha
    have hPa : AnalyticAt ℂ (P ∘ F) (Y z) := ha.comp hF
    have hy : Tendsto (fun n => Y (approachPoint Q σ z t n)) atTop (𝓝 (Y z)) := by
      refine tendsto_boundaryData M hd e (fun i => (hzero i).ge)
        (tendsto_pi_nhds.mpr fun i => (hf _ (hWU hz) i).continuousAt.tendsto.comp hx') ?_
      filter_upwards [hx'.eventually (hU.mem_nhds (hWU hz))] with n hn
      exact fun i => (B.in_rhp _ (hsub hn) (hpos' n) i).le
    have hkill := hjet.kills hPa hy (by
      filter_upwards [hx'.eventually (hU.mem_nhds (hWU hz))] with n hn
      filter_upwards [hU.mem_nhds hn,(Complex.continuous_re.tendsto _).eventually
        (Ioi_mem_nhds (hpos' n))] with y hy hp'
      exact hvan y hy hp')
    have hder : HasFDerivAt F H (Y z) := H.hasFDerivAt.const_add (b,0)
    rw [(ha.differentiableAt.hasFDerivAt.comp _ hder).fderiv,
      ContinuousLinearMap.comp_apply] at hkill
    unfold H at hkill
    rw [tangentProjection_tiltedFlux] at hkill
    exact hkill
  have hvel := markVelocity_eq_at_positive_tangents M hd e A (B.f x) (v x)
    (fun i => hpos (a i)) (B.in_rhp _ (hsub hx) hx0) r hr θ hu hcoh (by
      intro l n he
      have hs := heq l n he
      obtain ⟨hfun,hp'⟩ := hmatch l n hs
      intro f h
      apply eq_div_of_scaled_eq (hfreq l) (hr _) (hr _) hs
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · unfold A
        exact_mod_cast hp' _ hp
      · exact hfun x (hsub hx)
      · have hev : (fun y => (freq l : ℂ) * B.f y l.1.1) =ᶠ[𝓝 x]
            (fun y => (freq n : ℂ) * B.f y n.1.1) :=
          (Metric.isOpen_ball.eventually_mem (hsub hx)).mono hfun
        exact (((hf _ hx l.1.1).differentiableAt.hasDerivAt.const_mul (freq l : ℂ)).congr_of_eventuallyEq
          hev.symm).unique ((hf _ hx n.1.1).differentiableAt.hasDerivAt.const_mul (freq n : ℂ))) G hL
  apply hneq
  change G (markVelocity M d e (B.f x) (v x) - markVelocity M d e A (v x)) = 0
  rw [map_sub,hvel,sub_self]

theorem ProjectedDefects.occupied {s m k : ℕ} {M : PosMarkov s} {d : ℝ}
    (S : ProjectedDefects M d m) {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    (hdumas : DumasContinuationInput D) (hs : s ≤ 5) (hd : 0 < d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {b : Fin s → ℂ} {C : Set (Fin m → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow m) C)
    (hclosed : IsClosed {z : RightHalfPlanePow m | z.val ∈ C})
    (hbal : ∀ z ∈ C, S.total z = b)
    {p : Fin m → ℂ} (hp : p ∈ closure C)
    (hpos : ∀ i ∉ imaginaryIndices p, 0 < (p i).re)
    (hstable : ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow m →
        imaginaryIndices z = imaginaryIndices p)
    (hk : 0 < k) (e : Fin k ≃ ↥(imaginaryIndices p))
    {W : Set (Fin m → ℂ)} (hW : W ∈ 𝓝 p) :
    ∃ (q : Fin k → ℂ) (B : BoundaryHalfDisc k q),
      ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re →
        ∃ z ∈ C ∩ W, ∀ j, z (e j) = B.f w j := by
  let I := imaginaryIndices p
  let f := fun z : Fin m → ℂ => fun j => z (e j)
  have hsub := D.irredCurve_subset hC
  have he (i) : i ∈ imaginaryIndices p ↔ ∃ j, (e j).val = i := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    · rintro ⟨j,rfl⟩
      exact (e j).property
  refine exists_halfDisc_of_proper L hdim hdumas hC hclosed hp hk
    (fun j => e j) he (exists_proper_projection_off_plane hsub hclosed f
      (continuous_pi fun j => continuous_apply (e j).val) ?_ ?_ hW)
  · have hcont : ContinuousOn S.total (closure C) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      apply (S.row_continuous hd i).comp (continuous_apply i).continuousOn
      intro z hz
      exact closure_minimal (fun w hw => (hsub hw i).le)
        (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))) hz
    have hsum : EqOn S.total (fun _ => b) (closure C) :=
      (show EqOn S.total (fun _ => b) C from fun _ hz => hbal _ hz).of_subset_closure
        hcont continuousOn_const subset_closure (Subset.refl _)
    have hj : Iᶜ ≠ Finset.univ := by
      let j : Fin k := ⟨0,hk⟩
      exact fun h => Finset.mem_compl.mp
        (show (e j).val ∈ Iᶜ by rw [h]; exact Finset.mem_univ _) (e j).property
    filter_upwards [S.subset_isolated hs hmin Iᶜ hj
      (p := p) (fun i h => hpos i (Finset.mem_compl.mp h))] with z hz hzc hzproj
    have hEq (i : Fin m) (hi : i ∈ I) : z i = p i := by
      obtain ⟨j,rfl⟩ := (he i).mp hi
      exact congrFun hzproj j
    have hsame : (∑ i ∈ I, S.row i (z i)) = ∑ i ∈ I, S.row i (p i) :=
      Finset.sum_congr rfl fun i hi => by rw [hEq i hi]
    funext i
    by_cases hi : i ∈ I
    · exact hEq i hi
    · refine hz ?_ i (Finset.mem_compl.mpr hi)
      apply add_left_cancel (a := ∑ j ∈ I, S.row j (z j))
      rw [Finset.sum_add_sum_compl, hsame, Finset.sum_add_sum_compl]
      exact (hsum hzc).trans (hsum hp).symm
  · filter_upwards [hstable] with z hz hzb
    intro j
    have hmem : (e j).val ∈ imaginaryIndices z := by rw [hz hzb]; exact (e j).property
    exact (Finset.mem_filter.mp hmem).2

set_option maxHeartbeats 600000 in
/-- The contacting coordinates of a stable boundary point of a minimal
system cannot all have homogeneous affine relations. -/
theorem ProjectedDefects.stable_contact_shift {s m : ℕ} {M : PosMarkov s} {d : ℝ}
    (S : ProjectedDefects M d m) {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    (hdumas : DumasContinuationInput D) (hD : LocalAnalyticEquations D)
    (hJ : JansonScalarRenewalInput) (hs : s ≤ 5) (hd : M.IsLattice d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {b : Fin s → ℂ} {C : Set (Fin m → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow m) C)
    (hclosed : IsClosed {z : RightHalfPlanePow m | z.val ∈ C})
    (hbal : ∀ z ∈ C, S.total z = b)
    {p : Fin m → ℂ} (hp : p ∈ closure C) (hI : (imaginaryIndices p).Nonempty)
    (hpos : ∀ i ∉ imaginaryIndices p, 0 < (p i).re)
    (hstable : ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow m →
        imaginaryIndices z = imaginaryIndices p) :
    ∃ i ∈ imaginaryIndices p, ∃ l ∈ imaginaryIndices p, ∃ (u : ℝ), 0 < u ∧
      ∃ h : ℝ, h ≠ 0 ∧ ∀ x ∈ C, x i = (u : ℂ) * x l + (h : ℂ) * I := by
  by_contra hnone
  let I₀ := imaginaryIndices p
  let k := Fintype.card ↥I₀
  have hk : 0 < k := Fintype.card_pos_iff.mpr (by
    obtain ⟨i,hi⟩ := hI
    exact ⟨⟨i,hi⟩⟩)
  let e : Fin k ≃ ↥I₀ := (Fintype.equivFin ↥I₀).symm
  let j : Fin k := ⟨0,hk⟩
  have hhom (i l : Fin k) (u h : ℝ) (hu : 0 < u)
      (hunc : ¬ {x ∈ C | x (e i) = (u : ℂ) * x (e l) + (h : ℂ) * I}.Countable) :
      h = 0 ∧ ∀ x ∈ C, x (e i) = (u : ℂ) * x (e l) := by
    let g := fun x : Fin m → ℂ => x (e i) - ((u : ℂ) * x (e l) + (h : ℂ) * I)
    have hg : ScalarHolomorphicOn g (RightHalfPlanePow m) := by
      unfold ScalarHolomorphicOn g
      fun_prop
    have hall (x) (hx : x ∈ C) : x (e i) = (u : ℂ) * x (e l) + (h : ℂ) * I := by
      apply sub_eq_zero.mp
      refine D.irredCurve_identity (isOpen_rightHalfPlanePow m) hC hg ?_ x hx
      intro hc
      apply hunc
      refine hc.mono ?_
      intro y hy
      exact ⟨hy.1,sub_eq_zero.mpr hy.2⟩
    have hh : h = 0 := by
      by_contra hn
      exact hnone ⟨_,(e i).property,_,(e l).property,u,hu,h,hn,hall⟩
    exact ⟨hh,fun x hx => by simpa [hh] using hall x hx⟩
  obtain ⟨c,hc⟩ := Set.nonempty_iff_ne_empty.mpr
    (show C ≠ ∅ from fun h => D.irredCurve_uncountable hC (by rw [h]; exact countable_empty))
  let a (i) := (c i).re
  have ha : ∀ i, 0 < a i := D.irredCurve_subset hC hc
  let F := S.tangentGraph I₀ a (e j)
  obtain ⟨W,hW,hcompact,hrel⟩ := exists_local_graph_relation hD F
    (S.tangentGraph_differentiable hd.1 I₀ a (e j) hpos)
    (S.tangentGraph_isolated hs hmin hI a ha (e j) hpos)
  obtain ⟨q,B,hB⟩ := S.occupied L hdim hdumas hs hd.1 hmin hC hclosed hbal hp hpos hstable hk e hW
  let U := Metric.ball B.ζ0 B.r
  let u (i : Fin k) := S.e (e i)
  let A := fun i => ((c (e i)).re : ℂ)
  let H := tangentProjection M d u S.T A j
  let X := fun w => (b,(0:ℂ)) + tangentProjection M d u S.T A j (boundaryData M d u (B.f w))
  have hu : IsOpen U := Metric.isOpen_ball
  have hz : B.ζ0 ∈ U := Metric.mem_ball_self B.hr
  obtain ⟨hcont,hdiff⟩ := boundaryData_halfDisc M hd.1 B u
  have hcX : ContinuousOn X (U ∩ {w | 0 ≤ w.re}) :=
    continuousOn_const.add (H.continuous.comp_continuousOn hcont)
  have hdX : DifferentiableOn ℂ X (U ∩ {w | 0 < w.re}) :=
    (differentiableOn_const _).add (H.differentiable.comp_differentiableOn hdiff)
  have him : ∀ w ∈ U, 0 ≤ w.re → X w ∈ F '' W := by
    apply closed_halfDisc_image hu hcX hcompact.isClosed
    intro w hw hw'
    obtain ⟨z,⟨hzc,hzw⟩,heq⟩ := hB _ hw hw'
    refine ⟨z,hzw,(S.tangentGraph_eq hJ hd I₀ e a ha j (hbal z hzc)).trans ?_⟩
    rw [funext heq]
  obtain ⟨P,hP,hvan,hn⟩ := hrel _ (him _ hz B.hζ0_re.ge)
  apply hn
  refine boundary_relation_persists hu hz B.hζ0_re X (0,1) hcX hdX ?_ hP ?_
  · have hl (w) (hw : w ∈ U) (hp' : 0 < w.re) : ∃ z ∈ C, ∀ i, z (e i) = B.f w i := by
      obtain ⟨z,hz',heq⟩ := hB _ hw hp'
      exact ⟨z,hz'.1,heq⟩
    intro V hv hvu w hw h0 Q hQ heq
    obtain ⟨han,hne⟩ := hQ w hw h0
    have h := no_regular_tangent_relation M hd.1 u S.T j b B
      (fun i => (e i).val) hhom hl hc ha hv hvu hw h0 Q
    change AnalyticAt ℂ Q (X w) → fderiv ℂ Q (X w) (0,1) ≠ 0 →
      (∀ y ∈ V, 0 < y.re → Q (X y) = 0) → False at h
    exact h han hne heq
  · have ht := eventually_nhdsWithin_iff.mp
      ((hcX _ ⟨hz,B.hζ0_re.ge⟩).tendsto.eventually hvan)
    filter_upwards [hu.eventually_mem hz,ht] with w hw h
    exact fun hp => h ⟨hw,hp⟩ (him w hw hp)

theorem exists_stable_below {m : ℕ} {C : Set (Fin m → ℂ)}
    (hC : C ⊆ RightHalfPlanePow m) {p : Fin m → ℂ}
    (hp : p ∈ closure C \ RightHalfPlanePow m) :
    ∃ q ∈ closure C \ RightHalfPlanePow m, imaginaryIndices q ⊆ imaginaryIndices p ∧
      (imaginaryIndices q).Nonempty ∧ (∀ i ∉ imaginaryIndices q, 0 < (q i).re) ∧
      ∀ᶠ z in 𝓝 q, z ∈ closure C \ RightHalfPlanePow m →
        imaginaryIndices z = imaginaryIndices q := by
  classical
  let B := closure C \ RightHalfPlanePow m
  have hex : ∃ n : ℕ, ∃ q ∈ B, imaginaryIndices q ⊆ imaginaryIndices p ∧
      (imaginaryIndices q).card = n := ⟨_,p,hp,Finset.Subset.refl _,rfl⟩
  obtain ⟨q,hq,hsub,heq⟩ := Nat.find_spec hex
  have hpos (i : Fin m) (hi : i ∉ imaginaryIndices q) : 0 < (q i).re := by
    have hc : IsClosed {z : Fin m → ℂ | 0 ≤ (z i).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))
    have hn : 0 ≤ (q i).re := closure_minimal (fun z hz => (hC hz i).le) hc hq.1
    exact lt_of_le_of_ne hn (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩))
  refine ⟨q,hq,hsub,?_,hpos,?_⟩
  · by_contra hn
    exact hq.2 (fun i => hpos i (fun hi => hn ⟨i,hi⟩))
  have hnear : ∀ᶠ z in 𝓝 q, ∀ i ∉ imaginaryIndices q, 0 < (z i).re := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ imaginaryIndices q
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have ht := (Complex.continuous_re.comp (continuous_apply i)).tendsto q
    exact (ht.eventually (Ioi_mem_nhds (hpos i hi))).mono fun _ h _ => h
  filter_upwards [hnear] with z hz hzB
  have hs : imaginaryIndices z ⊆ imaginaryIndices q := by
    intro i hi
    by_contra hn
    exact (hz i hn).ne' (Finset.mem_filter.mp hi).2
  exact Finset.eq_of_subset_of_card_le hs (heq ▸ Nat.find_min' hex ⟨z,hzB,hs.trans hsub,rfl⟩)

theorem ProjectedDefects.shifted_contact {s m : ℕ} {M : PosMarkov s} {d : ℝ}
    (S : ProjectedDefects M d m) {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    (hdumas : DumasContinuationInput D) (hD : LocalAnalyticEquations D)
    (hJ : JansonScalarRenewalInput) (hs : s ≤ 5) (hd : M.IsLattice d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {b : Fin s → ℂ} {C : Set (Fin m → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow m) C)
    (hclosed : IsClosed {z : RightHalfPlanePow m | z.val ∈ C})
    (hbal : ∀ z ∈ C, S.total z = b)
    (p : Fin m → ℂ) (hp : p ∈ closure C \ RightHalfPlanePow m) :
    ∃ A : Finset (Fin m), IsShiftedClass C A ∧ ∀ i ∈ A, (p i).re = 0 := by
  classical
  obtain ⟨q,hq,hsub,hI,hpos,hst⟩ := exists_stable_below (D.irredCurve_subset hC) hp
  obtain ⟨i,hi,l,hl,u,hu,b',hb,heq⟩ :=
    S.stable_contact_shift L hdim hdumas hD hJ hs hd hmin hC hclosed hbal hq.1 hI hpos hst
  let A := Finset.univ.filter fun j => SameAffineClass C j l
  have he (j) : j ∈ A ↔ SameAffineClass C j l := by simp [A]
  have hrel (z) (hz : z ∈ C) : z i = (u : ℂ) * z l + I * (b' : ℂ) := by
    rw [heq z hz,mul_comm (b' : ℂ)]
  refine ⟨A,⟨?_,?_,i,(he _).mpr ⟨u,hu,b',hrel⟩,l,(he _).mpr (sameAffineClass_refl _ _),
    u,hu,b',hb,hrel⟩,?_⟩
  · exact fun j hj k hk => sameAffineClass_trans ((he _).mp hj)
      (sameAffineClass_symm ((he _).mp hk))
  · exact fun j hj k h => (he _).mpr
      (sameAffineClass_trans (sameAffineClass_symm h) ((he _).mp hj))
  · intro j hj
    obtain ⟨r,_,c,h⟩ := (he _).mp hj
    have hc : IsClosed {z : Fin m → ℂ | z j = (r : ℂ) * z l + I * (c : ℂ)} :=
      isClosed_eq (continuous_apply _) (by fun_prop)
    have h' : p j = (r : ℂ) * p l + I * (c : ℂ) := closure_minimal (fun _ hz => h _ hz) hc hp.1
    simp [h',(Finset.mem_filter.mp (hsub hl)).2]

theorem canonicalDefect_isolation_le_three {s : ℕ}
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hs : s ≤ 3) : IsolatedCanonicalDefectFibers M d := by
  by_contra hf
  have hs' : s ≤ 5 := by omega
  obtain ⟨m,S,b,C,hmin,hC,hcl,hbal⟩ := exists_minimal_projected_curve E M hJ hd hs' hf
  have hunc := D.irredCurve_uncountable hC
  have hsub := D.irredCurve_subset hC
  have hne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun h => hunc (by rw [h]; exact countable_empty))
  have hm : 1 ≤ m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    exact hunc (Set.to_countable C)
  obtain ⟨p,hp⟩ := irredCurve_has_finite_boundary_point D hm hC hcl
  obtain ⟨A,hA,_⟩ := S.shifted_contact L hdim hdumas hD hJ hs' hd hmin hC hcl hbal p hp
  have ha := two_le_card_of_isShiftedClass_rhp hne hsub hA
  have hall : A = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin]
    have := S.proper
    omega
  rw [hall] at hA
  let l : Fin m := ⟨0,hm⟩
  exact S.no_affine_curve hJ hd hsub hunc hbal l
    (fun i => hA.1 i (Finset.mem_univ _) l (Finset.mem_univ _))

/-- Full stationary operational dichotomy through three states. -/
theorem theorem_markov_lz78_le_three {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (hMc : McDiarmidFiniteTwoSidedInput) :
    let B := M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ l : ℝ, Tendsto (fun n => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ))
        atTop (𝓝 l)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 l) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) :=
  theorem_markov_lz78_of_isolation hs (by omega) E L hdim hdumas hD M hJ hMc
    (fun _ hd => canonicalDefect_isolation_le_three E L hdim hdumas hD M hJ hd hs')

/-- Apply finite-image dimension to the identity, then take a local
normalization chart through the designated center. -/
theorem LocalCurveInput.discs {m : ℕ} {D : DemaillyAnalyticSetInput}
    (L : LocalCurveInput D) (hdim : FiniteCurveImageDimensionInput D)
    {U C : Set (Fin m → ℂ)} (hU : IsOpen U) (hC : D.IsIrredCurve U C)
    (hclosed : IsClosed {z : U | z.val ∈ C}) :
    HasLocalDiscs C ∧ ∀ y ∈ closure C, y ∈ U → y ∈ C := by
  have hc : D.IsAnalyticCurve U C := by
    have hrel : IsClosed ((Subtype.val : U → (Fin m → ℂ)) ⁻¹' C) := hclosed
    rw [isClosed_induced_iff] at hrel
    obtain ⟨F,hF,heq⟩ := hrel
    have he (z : Fin m → ℂ) (hz : z ∈ U) : z ∈ F ↔ z ∈ C := by
      change (⟨z,hz⟩ : U) ∈ Subtype.val ⁻¹' F ↔ (⟨z,hz⟩ : U) ∈ Subtype.val ⁻¹' C
      rw [heq]
    have hImage : id '' (C ∩ Set.univ) ∩ U = C := by
      rw [inter_univ,image_id,inter_eq_self_of_subset_left (D.irredCurve_subset hC)]
    rw [← hImage]
    refine hdim hU isOpen_univ hU hC differentiableOn_id ?_ ?_ ?_ ?_
    · intro K hK hk
      have he' : C ∩ Set.univ ∩ id ⁻¹' K = F ∩ K := by
        rw [inter_univ]
        ext z
        exact ⟨fun h => ⟨(he z (hK h.2)).mpr h.1,h.2⟩,fun h => ⟨(he z (hK h.2)).mp h.1,h.2⟩⟩
      rw [he']
      exact hk.inter_left hF
    · intro y _
      exact (Set.finite_singleton y).subset (fun _ h => h.2)
    · rw [hImage]
      exact Set.nonempty_iff_ne_empty.mpr
        (fun h => D.irredCurve_uncountable hC (by rw [h];exact countable_empty))
    · rw [hImage]
      exact D.irredCurve_isAnalytic hC
  refine ⟨?_,L.relatively_closed hU hc⟩
  intro x hx
  obtain ⟨o,ho,hopen,hxo⟩ := mem_nhds_iff.mp
    (L.power_charts hU hc (D.irredCurve_subset hC hx) (subset_closure hx))
  obtain ⟨y,hyo,hy,hne⟩ := mem_closure_iff.mp (L.no_isolated hU hC x hx) o hopen hxo
  obtain ⟨i,k,r,γ,_,hr,hγ,hd,hmem,_⟩ := ho hyo hy hne
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) hr
  refine ⟨γ,hγ,?_,?_,?_⟩
  · apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball 0 hz
    exact differentiableOn_pi.mpr hd
  · exact (Metric.isOpen_ball.eventually_mem hz).mono fun t ht => (hmem t ht).1.2
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds hz)] with t ht ht' he
    have hh := (hmem t ht').2.1
    rw [he] at hh
    exact pow_ne_zero k (show t ≠ 0 from ht) (add_eq_left.mp hh.symm)

open ProjectedDefects in
theorem exists_two_class_curve {s : ℕ} {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hs : s ≤ 5) (hf : ¬ IsolatedCanonicalDefectFibers M d) :
    ∃ (m : ℕ) (S : ProjectedDefects M d m) (C : Set (Fin m → ℂ)),
      (∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete) ∧ C ∈ S.fiberCurves D ∧
      (closure C \ RightHalfPlanePow m).Nonempty ∧
      (∀ p ∈ closure C \ RightHalfPlanePow m, ∃ A, IsShiftedClass C A ∧
        ∀ i ∈ A, (p i).re = 0) ∧
      ∀ A, IsShiftedClass C A → ∃ p ∈ closure C \ RightHalfPlanePow m,
        ∃ i ∈ A, (p i).re ≠ 0 := by
  classical
  obtain ⟨m,S,b,C,hmin,hC,hcl,hbal⟩ := exists_minimal_projected_curve E M hJ hd hs hf
  have hne : (S.fiberCurves D).Nonempty := ⟨C,hC,hcl,b,hbal⟩
  obtain ⟨Y,hmax⟩ := Set.Finite.exists_maximalFor' homogeneousPairs (S.fiberCurves D)
    (Set.toFinite _) hne
  obtain ⟨hY,hclosed,v,hv⟩ := hmax.1
  have hm : 1 ≤ m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    exact D.irredCurve_uncountable hC (Set.to_countable C)
  refine ⟨m,S,Y,hmin,hmax.1,irredCurve_has_finite_boundary_point D hm hY hclosed,
    S.shifted_contact L hdim hdumas hD hJ hs hd hmin hY hclosed hv,?_⟩
  intro A hA
  by_contra! hn
  obtain ⟨hdisc,hr⟩ := L.discs hdim (isOpen_rightHalfPlanePow m) hY hclosed
  exact S.no_common_shift E hs hd.1 hmin hdisc hmax hA fun y hy hy' =>
    hn y ⟨hy,fun hyU => hy' (hr y hy hyU)⟩

theorem canonicalDefect_isolation_le_four {s : ℕ}
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hs : s ≤ 4) : IsolatedCanonicalDefectFibers M d := by
  by_contra hf
  have hs' : s ≤ 5 := by omega
  obtain ⟨m,S,C,_,hC,hne,he,hnot⟩ := exists_two_class_curve E L hdim hdumas hD M hJ hd hs' hf
  exact no_two_shifted_classes_le_four hs S.proper
    (Set.nonempty_iff_ne_empty.mpr (fun h => D.irredCurve_uncountable hC.1
      (by rw [h]; exact countable_empty))) (D.irredCurve_subset hC.1) hne he hnot

/-- Full stationary operational dichotomy through four states. -/
theorem theorem_markov_lz78_le_four {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 4)
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (hMc : McDiarmidFiniteTwoSidedInput) :
    let B := M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ l : ℝ, Tendsto (fun n => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ))
        atTop (𝓝 l)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 l) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) :=
  theorem_markov_lz78_of_isolation hs (by omega) E L hdim hdumas hD M hJ hMc
    (fun _ hd => canonicalDefect_isolation_le_four E L hdim hdumas hD M hJ hd hs')

/-- The only remaining obstruction is a pair of actual canonical sums
with entire second derivatives (high-rate cancellation and unit slope
in each pair). Each image meets the other near an opposite contact. -/
theorem exists_aligned_configuration {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov 5) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hf : ¬ IsolatedCanonicalDefectFibers M d) :
    ∃ (S : ProjectedDefects M d 4) (A B : DefectPair 4)
      (R : A.BaseData S) (T : B.BaseData S) (b : Fin 5 → ℂ) (z p w q : ℂ),
      (∀ n < 4, ∀ R : ProjectedDefects M d n, R.Discrete) ∧
      Disjoint A.indices B.indices ∧ A.indices ∪ B.indices = Finset.univ ∧
      PairContact (A.value S) (fun t => b - B.value S t) z p ∧
      PairContact (B.value S) (fun t => b - A.value S t) w q ∧
      DefectPair.Aligned R ∧ DefectPair.Aligned T := by
  obtain ⟨m,S,C,hmin,⟨hC,hcl,b,hbal⟩,hne,he,hnot⟩ :=
    exists_two_class_curve E L hdim hdumas hD M hJ hd le_rfl hf
  have hsub := D.irredCurve_subset hC
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun h => D.irredCurve_uncountable hC (by rw [h]; exact countable_empty))
  obtain ⟨rfl,J,K,hJ',hK,hdis,hj,hk,hcover,⟨x,hx,hxj,hxk⟩,⟨y,hy,hyk,hyj⟩⟩ :=
    five_state_exactly_two_pairs S.proper hCne hsub hne (fun _ hp => hp.1) he hnot
  obtain ⟨A,rfl,hA⟩ := DefectPair.of_shifted hCne hsub hJ' hj
  obtain ⟨B,rfl,hB⟩ := DefectPair.of_shifted hCne hsub hK hk
  have hp (p) (hp : p ∈ closure C) (i) : 0 ≤ (p i).re :=
    closure_minimal (fun u hu => (hsub hu i).le)
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))) hp
  obtain ⟨hdc,_⟩ := L.discs hdim (isOpen_rightHalfPlanePow 4) hC hcl
  have ha : A.i ∈ A.indices := by simp [DefectPair.indices]
  have hb : B.i ∈ B.indices := by simp [DefectPair.indices]
  have h₁ := A.pair_contact S B hdis hcover le_rfl hJ hd hmin hdc hsub hA hB
    hbal hx.1 (hxj _ ha) ((hp x hx.1 _).lt_of_ne (hxk _ hb).symm)
  have h₂ := B.pair_contact S A hdis.symm ((Finset.union_comm _ _).trans hcover)
    le_rfl hJ hd hmin hdc hsub hB hA hbal hy.1 (hyk _ hb) ((hp y hy.1 _).lt_of_ne (hyj _ ha).symm)
  obtain ⟨R⟩ := A.has_bases S hd.1
  obtain ⟨T⟩ := B.has_bases S hd.1
  exact ⟨S,A,B,R,T,b,_,_,_,_,hmin,hdis,hcover,h₁,h₂,
    A.aligned_of_pair S hD le_rfl hd h₁ h₂ R,B.aligned_of_pair S hD le_rfl hd h₂ h₁ T⟩

/-- Return to the original four rows along an unshifted diagonal.
A shift across the two diagonal blocks would make the whole curve affine. -/
theorem canonicalDefect_isolation_five
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov 5) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) : IsolatedCanonicalDefectFibers M d := by
  by_contra hf
  obtain ⟨S,A,B,R,T,b,z,p,w,q,hmin,hdis,hcover,h₁,h₂,hA,hB⟩ :=
    exists_aligned_configuration E L hdim hdumas hD M hJ hd hf
  obtain ⟨G,hG,hg,a,μ,v,⟨hExp⟩⟩ := B.entire S le_rfl hd.1 hB h₁
  obtain ⟨C,hC,hcl,hbal⟩ := A.extended_component B S E hd.1 hG hg h₁
  obtain ⟨hdisc,hrel⟩ := L.discs hdim DefectPair.tube_open hC hcl
  have hne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun e => D.irredCurve_uncountable hC (by rw [e];exact countable_empty))
  have hz (x) (hx : x ∈ C) : 0 < (x 0).re := D.irredCurve_subset hC hx
  have hb (x) (hx : x ∈ closure C) (hn : x ∉ C) : (x 0).re = 0 := by
    apply le_antisymm (not_lt.mp (fun h => hn (hrel x hx h)))
    exact closure_minimal (fun y hy => (hz y hy).le)
      (isClosed_le continuous_const (continuous_re.comp (continuous_apply 0))) hx
  have hu := A.many_unshifted B S le_rfl hd.1 hg hExp hdisc hne hz hb hbal hA h₂
  obtain ⟨Y,hY,hcl',hbal',hdiag⟩ :=
    A.diagonal_curve B S E le_rfl hd.1 hmin hA.unit hB.unit hdis hcover hu
  obtain ⟨x,hx⟩ := irredCurve_has_finite_boundary_point D (by decide : 1 ≤ 4) hY hcl'
  obtain ⟨J,hJ',_⟩ := S.shifted_contact L hdim hdumas hD hJ le_rfl hd hmin hY hcl' hbal' x hx
  exact S.no_diagonal_shift hJ hd (D.irredCurve_subset hY) (D.irredCurve_uncountable hY)
    hbal' hdiag hJ'

/-- Full stationary operational dichotomy through five states. -/
theorem theorem_markov_lz78 {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 5)
    {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D) (L : LocalCurveInput D)
    (hdim : FiniteCurveImageDimensionInput D) (hdumas : DumasContinuationInput D)
    (hD : LocalAnalyticEquations D) (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (hMc : McDiarmidFiniteTwoSidedInput) :
    let B := M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ l : ℝ, Tendsto (fun n => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ))
        atTop (𝓝 l)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 l) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) :=
  theorem_markov_lz78_of_isolation hs hs' E L hdim hdumas hD M hJ hMc
    (fun _ hd => by
      rcases lt_or_eq_of_le hs' with hlt|rfl
      · exact canonicalDefect_isolation_le_four E L hdim hdumas hD M hJ hd (by omega)
      exact canonicalDefect_isolation_five E L hdim hdumas hD M hJ hd)

end

open Lean Elab Command in
run_cmd do
  for result in [
      -- Section II: Markov setup, lattice dichotomy, stationary & fundamental vectors
      ``PosMarkov.existsUnique_stationary,
      ``PosMarkov.existsUnique_fundCol,
      ``PosMarkov.isNonlattice_or_isLattice,
      ``PosMarkov.exists_int_cost_eq_potential_diff,
      ``PosMarkov.tendsto_ySeq_atTop,
      ``PosMarkov.tendsto_ySeq_diff_zero,
      -- Section II–III: Balance contraction & profile
      ``PosMarkov.balanceMap_contraction,
      ``PosMarkov.existsUnique_balanceFixedPoint,
      ``PosMarkov.balanceFixedPoint_stability,
      ``PosMarkov.continuous_balanceFixedPoint,
      ``PosMarkov.balanceFixedPoint_periodic,
      ``PosMarkov.balanceFixedPoint_const,
      ``PosMarkov.continuous_profileB,
      ``PosMarkov.profileB_periodic,
      ``PosMarkov.profileB_nonlattice,
      ``PosMarkov.clusterSet_periodic_eq_range,
      ``PosMarkov.range_periodic_eq_Icc,
      -- Appendices A–B & Theorem 1 (th:profile)
      ``log_factorial_sandwich,
      ``idealLZ78Cost_sandwich,
      ``dstInsert_preserves_one_missing,
      ``dstInsertDepth_empty,
      ``dstInsertDepth_rooted,
      ``dstInsertDepth_forest,
      ``dstInsert_forest,
      ``dstInsert_rooted,
      ``dstInsertMark_rooted,
      ``markovSuffixPMF_cons,
      ``markovWordPMF_eq_zero_of_head_ne,
      ``adaptive_start_mark_l1_bound,
      ``adaptive_balance_of_stack_mark_errors,
      ``adaptive_depth_weighted_identity,
      ``adaptive_elapsed_error_of_stack_depth_errors,
      ``uniform_stack_error_of_tendsto,
      ``dstStack_stat_replace,
      ``dstStack_cappedDepth_replace,
      ``dstStack_transitionStat_replace,
      ``adaptiveStackStep_dictionary,
      ``adaptiveStackRun_count,
      ``adaptiveStackRun_count_sum,
      ``adaptiveStackRun_time_mono,
      ``adaptiveStackRun_mark_is_next,
      ``adaptiveStackText_length,
      ``adaptiveStackPhrase_shortest_new,
      ``adaptiveStackRun_dictionary_eq_phrases,
      ``adaptiveStreamRun_within_phrase,
      ``adaptiveStreamStep_letter,
      ``dstStackObservations_eq_of_window,
      ``markovStackWeight_sum_one,
      ``markovStackMeanDepth_le_square,
      ``adaptive_depth_weight_uniform,
      ``adaptive_elapsed_uniform_on_good_events,
      ``rooted_stack_observables_split,
      ``markovStackNodeStat_tails,
      ``markovSuffixPMF_real_eq_pathProduct,
      ``markovSuffixPMF_select_child,
      ``markovSuffixPMF_prefix,
      ``renewalOp_iterate_eq_markovWordSum,
      ``existsUnique_returnBlocks,
      ``joinReturnBlocks_products,
      ``returnSurvivor_mass_bound,
      ``returnOccupation_eq_stationary,
      ``returnOccupation_cost_mean,
      ``returnWordMass_eq_survivor,
      ``firstReturnAtMass_eq_incoming,
      ``firstReturnAtMass_total,
      ``dst_poissonAffineCoeff_of_countRecurrence,
      ``poissonMean_eq_canonical_of_countRecurrence,
      ``dstInsertion_long_matches_earlier,
      ``dstFullWordsInChild_eq_map,
      ``dst_nonempty_score_recurrence,
      ``binomialSampleMean_congr_upTo,
      ``stackWindowMean_succ,
      ``weightedListMean_const,
      ``weightedListMean_add,
      ``weightedListMean_sum,
      ``weightedListMean_congr_length,
      ``weightedListMean_congr_support,
      ``weightedListMean_map_pmf,
      ``stackWindowMean_reduce,
      ``cycleCostGroup_le_of_short_returns,
      ``adaptiveStackStep_eq_of_stop_prefix,
      ``adaptiveStackRun_eq_of_consumed_prefixes,
      ``adaptiveStackAddress_injective,
      ``adaptiveStreamRun_offset_lt,
      ``adaptiveStreamStep_eq_of_seen,
      ``adaptiveStackRun_existsUnique_time_interval,
      ``adaptiveStreamRun_of_time_interval,
      ``adaptiveStreamCoordinate_injective,
      ``adaptiveStreamRun_eq_of_observed_coordinates,
      ``adaptive_output_cylinder_iff,
      ``independentMarkovTapeLaw,
      ``markovTapeFeed_head,
      ``independentMarkovTape_head_ae,
      ``independentMarkovTape_prefix_cylinder,
      ``dstLastDepth_tail,
      ``stackWindowMean_depth_increment_le,
      ``stackWindowMean_mark_increment,
      ``stackWindowMean_depth_log_increments,
      ``stackWindowMean_depth_count_modulus,
      ``renewalOp_iterate_eq_streamIntegral,
      ``markovRenewal_abs_series_bound,
      ``renewalSeries_eq_path_tsum,
      ``adaptiveStackRun_children_eq_fold,
      ``adaptiveSelectedDepth_eq_stack,
      ``adaptiveStackRun_score_eq,
      ``adaptiveStackRun_elapsed_eq_stack_depth,
      ``adaptiveStackRun_boundary_mark_bound,
      ``measurable_phraseCount,
      ``operationalParser_of_uniform_elapsed,
      ``adaptiveTapeExposedLength_realized,
      ``adaptiveObservationsAgree_iff_tapePrefixes,
      ``adaptiveTapeExposedLength_current,
      ``adaptiveTapeExposedLength_succ,
      ``markovTapeStackWindow_mass,
      ``markovTapeStackWindow_event,
      ``markovTapeStackWindow_integral,
      ``independentMarkovTape_suffix_pair_map,
      ``independentMarkovTape_suffix_match_le,
      ``adaptiveTape_extend_one,
      ``exists_adaptiveTape_realizing_prefix,
      ``firstReturnCostGroup_eq_lattice,
      ``firstReturnCostGroup_dense,
      ``returnCost_step_balance,
      ``firstReturnCost_mean,
      ``positiveHitAtMass_hasSum,
      ``positiveHitInteriorPMF_apply_real,
      ``positiveHitInteriorPMF_return_cost_map,
      ``adaptiveStackRun_depth_le,
      ``adaptiveStackRun_time_le_square,
      ``measurable_markovTapeElapsed,
      ``dstInsertionMarkError_mean_zero,
      ``dstInsertionMarkError_subgaussian,
      ``weightedListMean_accumulated_exp_le,
      ``weightedListMean_accumulated_mean_zero,
      ``dstInsertionMarkError_finite_mean,
      ``dstInsertionMarkError_finite_exp_le,
      ``dstStackMarkError_eq_observed_sub_nodeStat,
      ``fixedCount_poissonMean_sub_le,
      ``markovStackMeanDepth_depoisson,
      ``markovStackMeanMark_depoisson,
      ``dstDePoissonError_div_tendsto_zero,
      ``markovStackMeanDepth_depoisson_tendsto,
      ``markovStackMeanMark_depoisson_tendsto,
      ``renewalSeries_eq_endpoint_sums,
      ``renewalSeries_eq_hitReturn_sums,
      ``adaptiveTape_output_prefix_probability,
      ``adaptiveStreamTransitionProbability,
      ``adaptiveTape_output_next_probability,
      ``independentMarkovTape_long_depth_le,
      ``independentMarkovTape_log_cutoff_tail,
      ``dstLogCutoff_exp_tail_eventually,
      ``dstLogCutoff_boundedDiff_tail_eventually,
      ``markovTapeStack_observe_eq_raw,
      ``markovTapeStack_observe_eq_feed,
      ``markovTapeStack_observe_take,
      ``markovTapeBadDepth,
      ``measurableSet_markovTapeBadDepth,
      ``markovTapeBadDepth_prob_le,
      ``markovTapeStack_observe_capped_eq,
      ``markovTapeStackMarkError,
      ``markovTapeStackMarkError_mean_zero,
      ``markovTapeStackMarkError_exp_le,
      ``markovTapeStackMarkError_tail,
      ``markovStackMeanDepth_profile_tendsto,
      ``markovStackMeanMark_profile_tendsto,
      ``uniform_markovStackMeanDepth_error,
      ``uniform_markovStackMeanMark_error,
      ``markovTapeElapsed_uniform_profile,
      ``renewalBlockListPMF,
      ``renewalBlockListPMF_apply,
      ``renewalBlockListPMF_map_sum,
      ``scalarRenewalCost_integral_eq_blocks,
      ``renewalSeries_eq_firstHit_scalar,
      ``endpointReward,
      ``scalarReturnRenewal_eq_markov_endpoint,
      ``scalarReturnRenewal_uniform_bound,
      ``adaptiveStreamPrefix,
      ``adaptiveTape_reference_word_probability,
      ``adaptiveTape_emitted_word_probability,
      ``markovTapeOutput,
      ``measurable_markovTapeOutput,
      ``markovTapeOutput_map_eq,
      ``stationaryMarkovTapeLaw,
      ``stationaryMarkovTapeOutput_map_eq,
      ``lz78SourceElapsed,
      ``markovTapeElapsed_eq_lz78Source,
      ``measurable_lz78SourceElapsed,
      ``renewal_hit_average_tendsto,
      ``positiveHitInteriorWeight_hasSum,
      ``markovRenewal_nonlattice_nonneg_of_scalar,
      ``latticeRenewalLimit_continuous_of_decay,
      ``markovRenewal_lattice_nonneg_of_scalar,
      ``markovRenewalInput_of_scalar,
      ``markovTapeDepth,
      ``markovTapeCappedDepth,
      ``markovTapeMarkCount,
      ``markovTapePredictedMark,
      ``markovTapeDepth_expectation,
      ``markovTapeMarkCount_expectation,
      ``markovTapePredictedMark_expectation,
      ``markovTapeCappedDepth_expectation_error,
      ``McDiarmidFiniteTwoSidedInput,
      ``markovTapeNodeStat_abs_tail,
      ``markovTapeCappedDepth_abs_tail,
      ``markovTapePredictedMark_abs_tail,
      ``adaptiveTapeGood,
      ``measurableSet_adaptiveTapeGood,
      ``adaptiveTapeGood_prob,
      ``adaptiveTapeGood_depth_error,
      ``adaptiveTapeGood_mark_error,
      ``stationaryMarkovTapeRho,
      ``stationaryMarkovSourceRho,
      ``stationaryMarkovSourceRho_eq_tape,
      ``stationaryMarkovOperationalParser,
      ``theorem_markov_lz78_profile,
      -- Appendix B: exact finite and infinite graded path weights
      ``fourierCoeffOn_deriv_periodic,
      ``dstAffine_second_derivative_ode,
      ``dstTiltedBlockWeight_hasSum,
      ``dstLevelWords_hasSum,
      ``dstWordLevel_support_subset_cutoff,
      ``dstLevelPrefixEquiv,
      ``dstPathWeightAt_eq,
      ``dstPathWeight_hasSum_cutoff,
      ``dstLevelInverseProduct_norm_le,
      ``dstPathWeight_summable,
      ``dstPathWeight_hasSum_of_cutoff_limit,
      ``dstLabelledFeedPath_end,
      ``dstPathRate_pos_le_one,
      ``dstPathWeight_shift,
      ``summable_weightRate_pow,
      ``tsum_weight_exp_eq_moment_series,
      ``analytic_eq_tsum_weight_exp,
      ``dstLevelInverseProduct_natShift,
      ``dstPathWeight_hasSum_natShift,
      -- Appendix B and Section IV: differentiated renewal and strip estimates
      ``latticeRenewalLimit_mean,
      ``renewalProfileA_mean_lattice,
      ``PosMarkov.uniform_fourier_coordinate_weights,
      ``theorem_small_span_of_eventual_strip_bound,
      ``renewalBalance_small_span_of_eventual_strip_bound,
      ``summable_dstPathAtomWeight_shift,
      ``tsum_dstPathAtomWeight_pow,
      ``dstAffine_second_deriv_eq_path_exp,
      ``dstDerivativeReward_eq_path_series,
      ``dstDerivativeReward_exp_decay,
      ``dstLogSecondDeriv_tendsto_lattice,
      ``fourierCoeffOn_second_add_first_of_uniform,
      ``integral_fourier_dstDerivativeReward,
      ``norm_fourierKernel_sandwich,
      ``norm_fourierKernel_abs,
      ``norm_fourierCoeffOn_le_of_strip_shift,
      ``norm_complexLog_sub_le,
      ``abs_im_complexLog_le,
      ``norm_mul_complexLog_taylor_error_le,
      ``complexBalanceStep_displacement,
      ``complexBalanceStep_lipschitz_bound,
      ``complexBalanceStep_sum,
      ``abs_difference_of_log_increments,
      ``finite_nat_mean_eq_tail_sum,
      ``finite_nat_mean_le_of_geometric_tail,
      ``separatedWalk_exp_envelope,
      ``separatedWalk_exp_tsum,
      ``scalarRenewalCostPMF_lower_bound,
      ``scalarRenewalCostPMF_mem_subgroup,
      ``firstReturnWordWeight_total,
      ``firstReturnCostPMF_apply_eq_zero_of_lt_step,
      ``firstReturnCostPMF_apply_eq_zero_of_nonpos,
      ``stackScore_append_one,
      ``weightedListMean_succ_append,
      ``weightedListMean_mono,
      ``stackWindowMean_increment,
      ``tiltedEdgeMat_pow_paths,
      ``tiltedEdgeMat_norm_le,
      ``tiltedNeumannInv_paths,
      ``gradedPathWeight_shift,
      ``firstHitBlocks_products,
      ``positivePathReward_tsum_eq_hitReturn,
      ``markovSuffix_pairMeasure_match_le,
      ``markovWordStreamLaw_initial,
      ``markovWordStreamLaw_next_event,
      ``stationaryMarkovSourceLaw_next,
      ``stackWindowMean_depth_eq,
      ``stackWindowMean_mark_eq,
      ``markovStackMeanDepth_succ,
      ``markovStackMeanMark_succ,
      ``markovStackMeanDepth_poisson,
      ``markovStackMeanMark_poisson,
      ``markovWordPMF_snoc,
      ``markovWordStream_prefix_mass,
      ``markovWordStream_prefix_map,
      ``measurable_observedSuffix,
      ``markovWordStream_suffix_map,
      ``measurableSet_dstInsertion_terminalAt,
      ``dstInsertion_stopped_mark_probability,
      ``dstInsertion_stopped_mark_probability_real,
      ``dstInsertDepth_eq_of_stop_prefix,
      ``dstInsertion_eq_of_stop_and_mark,
      ``dstLogCutoff_match_bound,
      ``dstLogCutoff_all_pairs,
      ``dstStackFold_sum_score,
      ``dstStack_cappedDepth_eq_nodeStat,
      ``markovSuffixPMF_real_le_pMax_pow,
      ``markovSuffix_pairMatch_le,
      ``dstStackObservations_prepend,
      ``weightedListMean_filterMap,
      ``weightedListMean_eq_product_sum,
      ``branchStackWord_some,
      ``branchStackWord_none_real,
      ``taylorRecurrence_eq_prodUInvPartial,
      ``dstAffine_initial_derivatives,
      ``dstDepth_second_deriv_zero,
      ``dstMark_second_deriv_zero,
      ``dstAffine_signedTaylor_recurrence,
      ``dstAffine_signedTaylor_product,
      ``stochastic_rescaling_preserves_lower_bound,
      ``dstMark_deriv_ge_column_lower_bound,
      ``dstMark_log_scaled_increment_ge,
      ``eq_renewalSeries_of_left_limit,
      ``dstAffine_derivative_ode,
      ``stochastic_rescaling_preserves_lower_bound_of_le,
      ``renewalProfileT_lattice_ge_of_poisson_floor,
      ``renewalMarkMean_lattice_ge_column_lower_bound,
      ``binaryCounterexample_markMean_floor,
      ``dstMark_sum_eq_mean,
      ``poissonDSTData_of_equations,
      ``continuous_and_exp_decay_reward_series,
      ``dstDepth_deriv_bounds,
      ``normalized_dst_residual_left_bound,
      ``baselineF_residual_above_ramp,
      ``dstDepth_reward_above_ramp,
      ``dstMark_reward_above_ramp,
      ``isExpDecayReward_of_dst_tails,
      ``dstDepth_reward_decay_of_equation,
      ``dstMark_reward_decay_of_equations,
      ``poissonDSTData_of_affine_equations,
      ``tendsto_shiftedProdUPartial,
      ``taylorRecurrence_tendsto_shifted_product,
      ``dstAffine_tendsto_shifted_product,
      ``poissonAffineCoeff_bound,
      ``summable_poissonAffineCoeff_egf,
      ``poissonAffineSeries_analytic,
      ``poissonAffineSeries_zero,
      ``poissonAffineSeries_derivative,
      ``poissonAffineSeries_equation,
      ``canonicalPoissonDepth,
      ``canonicalPoissonMark,
      ``canonicalPoissonDSTData,
      ``canonicalBinary_markMean_ge,
      ``exists_holomorphic_fixedPoint_of_iterates,
      ``redundancy_expansion_of_bracketing,
      ``theorem_profile,
      ``renewal_profiles_from_janson,
      ``azuma_hoeffding_tail,
      ``adaptiveParserAsymptotics_of_operational,
      ``balance_error_to_phrase_proportions,
      ``theorem_profile_from_janson,
      -- Section III.A–B: Fourier weights Eq. (6) & binary counterexample to JS Thm. 2
      ``PosMarkov.prodU_mul_prodUInv,
      ``PosMarkov.prodUInv_mul_prodU,
      ``PosMarkov.sum_alphaWeight,
      ``PosMarkov.sum_betaWeight,
      ``PosMarkov.sum_betaWeight_row,
      ``PosMarkov.norm_sq_fourierKernel,
      ``PosMarkov.fourierKernel_ne_zero,
      ``existsUnique_binaryParam,
      ``binaryCounterexample_isLattice,
      ``binary_discrepancy_first_harmonic_ne_zero,
      ``binary_discrepancy_phase_sum_ne_zero,
      ``fourierCoeffOn_latticeRenewalLimit,
      ``renewalProfileT_mean_lattice,
      ``fourier_transitionPathProduct,
      ``integral_tsum_tiltedRewardAtom,
      ``fourierCoeffOn_second_add_first,
      ``fourierCoeffOn_sub_const,
      ``dstLogProfile_fourier_multiplier,
      ``fourierCoeffOn_lattice_dstDerivativeReward,
      ``dstLogProfile_fourier_weights,
      ``fourierCoeffOn_canonicalDSTDepth,
      ``fourierCoeffOn_canonicalDSTMark,
      ``norm_kernel_fourier_term_bounds,
      ``summable_kernelStripSeries_majorant,
      ``kernelStripSeries_properties,
      ``hasSum_fourierCoeffOn_periodic,
      ``kernelStripSeries_eq_on_real,
      ``kernelStripSeries_periodic,
      ``kernelStripSeries_sum_zero,
      ``complexBalanceArgument_mem_kernelOpenStrip,
      ``exists_complexBalanceStrip_fixedPoint,
      ``norm_complexBalance_taylor_error_le,
      ``exists_complexBalanceStrip_threshold,
      ``fourierCoeffOn_periodic_translate,
      ``fourierCoeffOn_sub_on_Icc,
      ``norm_div_fourierKernel_le_of_strip_error,
      ``fourierCoeffOn_finsetSum,
      ``fourierCoeffOn_add_on_Icc,
      ``canonicalMarkMean_isProbVec_and_ge_eps,
      ``canonicalDSTAmplitude_bounds,
      ``canonicalDepthStrip_eq_real,
      ``canonicalMarkStrip_eq_real,
      ``dstStripSeriesBound_nonneg,
      ``canonicalDSTStrip_bounds,
      ``canonicalMarkStrip_sum_zero,
      ``exists_canonicalDSTBalanceStrip,
      ``exists_canonicalBalanceRemainder,
      ``leadingBalanceHarmonic_eq_sum,
      ``canonicalBalanceLinear_fourier,
      ``canonicalMarkMean_prob_floor,
      ``canonicalBalance_eventual_relative_strip,
      ``theorem_markov_lz78_small_span,
      ``norm_kernel_fourier_term_le_full_boundary,
      ``kernelStripSeries_full_boundary_bounds,
      ``kernelStripSeries_eq_on_real_of_pos,
      ``summable_geometricRate_pow_mul_exp,
      ``norm_geometricLaplace_term_le,
      ``norm_kernel_fourier_term_le_with_margin,
      ``kernelDerivativeSeries_zero,
      ``summable_kernelDerivativeTerm_of_interior,
      ``hasDerivAt_kernelDerivativeSeries,
      ``log_mem_fullFourierClosedStrip,
      ``log_mem_fullFourierOpenStrip,
      ``continuousAt_mul_clog_zero,
      ``continuousOn_mul_clog_closedRightHalfPlane,
      ``continuousOn_scaledLogProfile,
      ``scaledLogProfile_scale,
      ``hasDerivAt_scaledLogProfile,
      ``hasDerivAt_deriv_scaledLogProfile,
      ``periodizedLaplaceRates_eq_geometric,
      ``periodizedLaplaceRates_periodic,
      ``continuous_periodizedLaplaceRates,
      ``fourierCoeffOn_periodizedLaplaceRates,
      ``exists_unit_phase_subsequence,
      ``tendsto_geometricLaplace_weighted,
      -- Section IV & Theorem 2 (th:small)
      ``simultaneous_phase_alignment,
      ``exists_aligned_harmonic_ge,
      ``theorem_small_span,
      ``theorem_compact_local_finiteness,
      ``renewalBalanceProfile_not_constant_of_fourierCoeff_ne_zero,
      ``markProfile_mean_prob_and_ge_eps,
      ``renewalBalance_small_span_of_strip_bound,
      ``PosMarkov.exists_uniform_fourier_weight_bound,
      ``PosMarkov.exists_uniform_eps_of_isCompact,
      -- Section V: Complexified fibers & isolated-fiber contradiction
      ``re_cpow_half_ge,
      ``irredCurve_has_finite_boundary_point,
      ``laplace_geometric_uniqueness,
      ``canonicalDepthStrip_eq_real_of_lattice,
      ``canonicalMarkStrip_eq_real_of_lattice,
      ``canonicalHalfPlaneDefect_scale,
      ``canonicalBalanceArc_identities,
      ``deriv2_canonicalHalfPlaneDepth,
      ``deriv2_canonicalHalfPlaneMark,
      ``canonicalHalfPlaneRateSum_le_inv_re,
      ``canonicalHalfPlaneDepth_deriv_log_bound,
      ``canonicalHalfPlaneMark_deriv_log_bound,
      ``summable_attenuated_geometricLaplace,
      ``exists_equiv_canonicalBalanceJacobian,
      ``hasFDerivAt_canonicalBalanceWithMass,
      ``canonicalBalance_isolated_mass,
      ``exists_canonicalBalanceCurve_of_constant,
      ``exists_stable_boundary_contact,
      ``homogeneous_of_uncountable_lifts,
      ``exists_proper_projection_off_plane,
      ``canonicalDefect_balance_closure,
      ``exists_proper_canonical_projection,
      ``analytic_projection_finite_fibers,
      ``projected_curve_continuation,
      ``exists_regular_subdisc,
      ``exists_boundaryHalfDisc_of_chart,
      ``exists_occupied_diameter_of_power_chart,
      ``projection_nonisolated,
      ``exists_halfDisc_of_continuation,
      ``exists_markov_projected_halfDisc,
      ``exists_matching_phase_point,
      ``no_regular_boundary_relation,
      ``no_lifted_graph,
      ``HasLocalDiscs.reaches_level,
      ``HasLocalDiscs.limit_at_one,
      ``DilationLimit.nearby,
      ``ProjectedDefects.limit_many,
      ``ProjectedDefects.no_common_shift,
      ``LocalCurveInput.discs,
      ``exists_two_class_curve,
      ``canonicalDefect_isolation_le_four,
      ``theorem_markov_lz78_le_four,
      ``exists_minimal_projected_curve,
      ``weighted_firstMoment_zero,
      ``no_regular_tangent_relation,
      ``ProjectedDefects.occupied,
      ``ProjectedDefects.stable_contact_shift,
      ``ProjectedDefects.shifted_contact,
      ``theorem_markov_lz78_le_three,
      ``exists_matching_rate_germs,
      ``canonical_profile_nonconstant_of_isolation,
      ``theorem_markov_lz78_of_isolation,
      ``theorem_markov_lz78_binary,
      ``boundary_relation_persists,
      ``exists_local_graph_relation,
      ``scaledJet_boundaryData,
      ``kills_depth_of_tiltedFlux,
      ``tendsto_delta_mul_firstMomentSum,
      ``exists_coherent_boundary_phases,
      ``tendsto_scaled_firstMoment,
      ``sum_eq_zero_of_coherent_laplace,
      ``boundaryPhase_unit,
      ``differential_kills_scaled_second_derivative,
      ``tendsto_sqrt_mul_of_log_growth,
      ``monic_poly_min_vanishing_deriv,
      ``isolated_fibers_rate_sum_contradiction,
      -- Section VI & Appendix D: Harmonic barriers, shifted classes, 2 ≤ s ≤ 4
      ``proper_subset_means_linearIndependent,
      ``quotient_preserves_linearIndependent,
      ``harmonicBarrier_nonneg,
      ``one_le_harmonicBarrier_iff,
      ``tendsto_mul_harmonicBarrier,
      ``two_shifted_classes_card_ge_four,
      ``no_two_shifted_classes_le_four,
      ``five_state_exactly_two_pairs,
      -- Section VII.A–B: Five-state arithmetic
      ``differential_kills_scaled_higher_derivative,
      ``kills_geometric_jet,
      ``GeometricJet.extraction,
      ``GeometricJet.kills_coefficient,
      ``PairContact.transverse,
      ``PairExpansion.little_of_bound,
      ``PairRecurrence.exists_optimal_rate,
      ``PairRecurrence.approximate_coefficients,
      ``PairExpansion.exact_tail,
      ``PairOrbits.orbit_period,
      ``PairRecurrence.positive_integral_ray,
      ``DefectPair.pair_contact,
      ``DefectPair.canonical_exact_tail,
      ``DefectPair.aligned_of_pair,
      ``exists_aligned_configuration,
      ``pairCoeff_tendsto_zero_forces_norm_eq,
      ``pairCoeff_residue_translation_forces_u_eq_one,
      ``pairCoeff_tendsto_zero_forces_phase_sign,
      ``algebraic_Q_inv_of_lattice_matrix,
      ``shift_recurrence_eventually_zero,
      ``exact_cancellation_implies_Q_nat,
      ``five_state_Q_mem_two_three_five,
      ``phase_alignment_of_prime_Q,
      ``Q_eq_two_impossible_of_odd_parity,
      -- Section VII.C & Theorem 3 (th:main)
      ``EntireGrowth.extend,
      ``EntireGrowth.Expansion.control,
      ``Rectification.many_limits,
      ``DefectPair.entire,
      ``DefectPair.survives,
      ``DefectPair.extended_component,
      ``DefectPair.limit_balance,
      ``DefectPair.many_unshifted,
      ``DefectPair.diagonal_curve,
      ``ProjectedDefects.no_diagonal_shift,
      ``canonicalDefect_isolation_five,
      ``theorem_markov_lz78,
      ``exists_functional_killing_top_nonconst,
      ``left_half_plane_exp_bound,
      ``expanding_circle_lower_bound,
      ``uncountable_interior_lifts_of_null_trace,
      ``theorem_main,
      ``theorem_main_from_janson,
      -- Non-vacuity witnesses for CitedInputs
      ``janson_nonvacuity_zero,
      ``trivialBoundaryHalfDisc] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MarkovLz78Oscillations
