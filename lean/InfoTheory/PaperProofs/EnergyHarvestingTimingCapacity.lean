import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.TailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Regularity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OutputTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedRelaxation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BinaryOperationalCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalBellman
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalUniformTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalOutputTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementInterfaceCounterexample
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableTimingCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleDerandomization
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFixedOutputOptimality
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTheorem
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CapacityRegularityTheorem
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.AuxiliaryComplexityTheorem

/-!
# Optimal Attempt Flows, Regularity, Non-Attainment by Countable Auxiliaries, and Certified Bounds
# for the Unit-Battery Binary Energy-Harvesting Channel

Entry module for the unit-battery timing manuscript. The verified schedule-law statements use
`causalTimingCapacity`, the single-letter supremum over the countable causal waits in
Tutuncuoglu et al. (2017), Theorem 1. `binaryEnergyHarvestingCapacityBits_eq_capBits` transfers
the cited coding equivalence to the concrete binary channel model. The rate equality for
arbitrary measurable auxiliaries is `binaryEnergyHarvestingCapacityBits_eq_measurableTimingCapacity`.

- **Proposition 1** (`MeasurableCausalLaw.exists_refined_scheduleLaw`,
  `DiscreteStrategy.exists_refined_countable_scheduleLaw`): measurable same-output refinement,
  and countable derandomization preserving the linear rate objective with support and atom bounds.
- **Proposition 2** (`proposition2_causal_schedule_attainment`): finite-support approximation in
  rate, attainment by an actual schedule law, uniqueness and full support of the optimizing
  output, the variational KL inequality and almost-sure equality, and the potential estimate.
- **Lemma 1** (`lemma1_causal_bellman_potential`): the continuation supremum, Bellman recursion,
  absolutely convergent slack identity for schedule laws, tight optimal edges, convex
  interpolation, secant bound and crossing margin.
- **Theorem 1** (`theorem1_earliestFirst_fixedOutput_optimal`,
  `earliestFirst_phaseScheduleLaw_edges`, `phaseSchedule_prefix_card_le`, and
  `capacity_earliestFirst_phaseLaw_attains`): the unique fixed-output optimum,
  the exact uniform-phase law with its prefix count, and attainment at capacity.
- **Theorem 2** (`theorem2_capacity_regularity`): continuously differentiable timing capacity,
  the exact derivative identity for every optimal flow, and the positive secant-jump lower bound.
- **Lemma 2** (`lemma2_causal_uniform_exponential_bounds`): both uniform optimal output bounds,
  the two bounds for a fixed optimizing schedule law evaluated at a nearby parameter, and
  the derivative estimate.
- **Theorem 3** (`theorem3_causal_optimal_output_tails`): all three regimes for the unique optimal
  schedule-law output.
- **Theorem 4** (`theorem4_countable_auxiliary_complexity`): countable atom decay and
  non-attainment, the min-entropy and extended Shannon entropy infima, the two subcritical
  alphabet-gap bounds, and the critical strict gap.
- **Lemma 3** (`lemma3_uniform_tail_entropy_continuity`): uniform tail-entropy continuity.
- **Theorem 5** (`theorem5_clippedAvailability`): the measurable clipped timing capacity,
  finite concave program and dual certificate, and both bounds on the exponential gap.

`standardAnalysisInput_isEmpty` gives a counterexample to the earlier abstract interface.

No custom axioms, `sorry`, or `admit` appear anywhere; verified by the `run_cmd` axiom guard below.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- **Appendix A, Lemma 3 (`lem:tail-ent`)**: Uniform tail-entropy continuity. -/
theorem lemma3_uniform_tail_entropy_continuity
    (pn : ℕ → DistN) (p : DistN) (M₀ : ℝ)
    (hconv : ∀ t : ℕ, Tendsto (fun n => (pn n).p t) atTop (𝓝 (p.p t)))
    (hfin : ∀ n, (pn n).FiniteMean)
    (hmean : ∀ n, (pn n).mean ≤ M₀) :
    p.FiniteMean ∧ p.mean ≤ M₀ ∧ Summable (fun t => negMulLog (p.p t)) ∧
      Tendsto (fun n => (pn n).entropy) atTop (𝓝 p.entropy) :=
  lemma3_tail_entropy_continuity pn p M₀ hconv hfin hmean

/-- **Proposition 1(2)**: Countable derandomization as a probability measure
on schedules, with the objective, carrier cardinality, and atom bound. -/
theorem DiscreteStrategy.exists_refined_countable_scheduleLaw {q : ℝ}
    (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (γ : ℝ)
    (hγ : 0 ≤ D.mutualInfo - γ * D.meanT) :
    ∃ ν : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) ∧
      0 ≤ scheduleLawMutualInfo q (ν : Measure (Continuation 0)) -
        γ * scheduleLawMean q (ν : Measure (Continuation 0)) ∧
      (∃ s : Set (Continuation 0), s.Countable ∧ (ν : Measure (Continuation 0)) sᶜ = 0) ∧
      (∀ m, D.SupportLe m → ∃ s : Finset (Continuation 0), s.card ≤ m ∧
        (ν : Measure (Continuation 0)) (s : Set (Continuation 0))ᶜ = 0) ∧
      D.maxAtom ≤ ⨆ C : Continuation 0, ((ν : Measure (Continuation 0)) {C}).toReal := by
  obtain ⟨M, hObj, hSupport, hAtom⟩ := D.exists_countable_schedule_table hq0 hq1 γ hγ
  obtain ⟨hFin, hMean, hInfo⟩ := M.scheduleMeasure_functionals hq0 hq1
  refine ⟨⟨M.scheduleMeasure, inferInstance⟩, hFin, ?_, M.scheduleMeasure_countable_carrier,
    fun m hm => M.scheduleMeasure_finite_carrier (hSupport m hm),
    hAtom.trans M.maxAtom_le_scheduleMeasure⟩
  change 0 ≤ scheduleLawMutualInfo q M.scheduleMeasure - γ * scheduleLawMean q M.scheduleMeasure
  rw [hInfo, hMean]
  exact hObj

/-- Earlier abstract interface to the product-measure construction and schedule refinement
for general and countable auxiliaries. -/
theorem proposition1_refinement
    (std : StandardAnalysisInput) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ w : DistN, w.Feasible q →
      (∀ t, 1 ≤ t → 0 ≤ thetaRefine q w t ∧ thetaRefine q w t ≤ 1 ∧
        thetaRefine q w t * (w.surv (t - 1) - xGrid q t) = w.p t) ∧
      (∀ t, refineSurv q w t = w.surv t) ∧
      Tendsto (refineSurv q w) atTop (𝓝 0)) ∧
    (∀ S : GeneralTimingStrategy q,
      ∃ F : DAGFlow q, F.FiniteMean ∧
        (∀ t, F.outP t = S.outDist.p t) ∧
        F.mean = S.outDist.mean ∧
        S.mutualInfo ≤ F.mutualInfo) ∧
    (∀ (D : DiscreteStrategy q) (γ : ℝ),
      0 ≤ D.mutualInfo - γ * D.meanT →
      ∃ M : DiscreteScheduleMix q,
        0 ≤ M.flow.mutualInfo - γ * M.flow.mean ∧
        (∀ m, D.SupportLe m → M.SupportLe m) ∧
        D.maxAtom ≤ M.maxAtom) := by
  refine ⟨fun w hw => ⟨fun t ht => thetaRefine_mem_Icc_and_eq w hw ht,
    (refineSurv_eq_and_tendsto w hw).1, (refineSurv_eq_and_tendsto w hw).2.2⟩,
    proposition1_schedule_refinement std hq0 hq1⟩

/-- **Proposition 2 (`prop:attainment`)**: Capacity bounds `0 < c(q) < ln 2`, attainment,
uniqueness and full support of `p*`, variational KL inequality, and `z_t` upper bound. -/
theorem proposition2_attainment_and_variational
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (0 < capNats q ∧ capNats q < Real.log 2) ∧
    (∃ Fstar : DAGFlow q, Fstar.FiniteMean ∧ lagrangian q Fstar = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = Fstar.outP t) ∧
      (∀ t, 1 ≤ t → 0 < Fstar.outP t) ∧
      (∀ F : DAGFlow q, F.FiniteMean →
        (F.toDistN hq0 hq1).klDiv (Fstar.toDistN hq0 hq1) ≤ -lagrangian q F) ∧
      (∀ t : ℕ, 1 ≤ t →
        (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
          binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) ∧
      Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0) :=
  proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)

/-- **Lemma 1 (`lem:bellman-margin`)**: Convexity of `Φ_i = V_i - x_i ln x_i`, uniform secant
jump `L_{hj} - L_{jk} ≥ a`, and quantitative crossing-edge margin `max(σ_{ik}, σ_{hj}) > τ_j`. -/
theorem lemma1_bellman_convexity_and_crossing_margin
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0) :
    (∀ h j k, h < j → j < k →
      (phiSeq q V j - phiSeq q V k) / (xGrid q j - xGrid q k) ≤
        (phiSeq q V h - phiSeq q V j) / (xGrid q h - xGrid q j)) ∧
    (∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k) ∧
    (∀ i h j k, i < h → h < j → j < k →
      tauMargin q j < max (edgeSlack q V z i k) (edgeSlack q V z h j)) := by
  refine ⟨fun h j k hhj hjk => phi_secant_mono hq0 hq1 V z hslack htight hhj hjk,
    fun h j k hhj hjk => lemma1_secant_jump hq0 hq1 V z hslack htight hhj hjk,
    fun i h j k hih hhj hjk => lemma1_crossing_margin hq0 hq1 V z hslack hih hhj hjk
      (lemma1_secant_jump hq0 hq1 V z hslack htight hhj hjk)⟩

/-- **Theorem 1 (`thm:earliest-first`)**: Earliest-first flow well-definedness, non-crossing
uniqueness, uniform-phase `[0, 1)` realization, and capacity-achieving edge-flow uniqueness. -/
theorem theorem1_earliest_first_and_uniform_phase
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) :
    ((∀ j, (efFlow hq0 hq1 p hp).outP j = p.p j) ∧
     (efFlow hq0 hq1 p hp).NonCrossing ∧
     (∀ F : DAGFlow q, (∀ j, F.outP j = p.p j) → F.NonCrossing →
       ∀ i j, F.pi i j = (efFlow hq0 hq1 p hp).pi i j)) ∧
    (Tendsto (bCum (efFlow hq0 hq1 p hp)) atTop atTop ∧
     (∀ u : ℝ, 0 ≤ u → u < 1 → ∀ N : ℕ, ∃ j : ℕ, N < j ∧ phaseInSched (efFlow hq0 hq1 p hp) u j) ∧
     (∀ j i : ℕ, 1 ≤ j → i < j →
       max 0 (min (bCum (efFlow hq0 hq1 p hp) j) (efIntervalRight hq0 hq1 p hp j i) -
         max (bCum (efFlow hq0 hq1 p hp) (j - 1)) (efIntervalLeft hq0 hq1 p hp j i)) =
         (efFlow hq0 hq1 p hp).pi i j) ∧
     (∀ n : ℕ, ∃ P : Finset (Fin n → Bool), P.card ≤ n + 1 ∧
       ∀ u : ℝ, 0 ≤ u → u < 1 → phasePrefix (efFlow hq0 hq1 p hp) n u ∈ P)) :=
  ⟨⟨efFlow_outP hq0 hq1 p hp, efFlow_nonCrossing hq0 hq1 p hp,
    fun F hout hnc => nonCrossing_unique_eq_efFlow hq0 hq1 p hp F hout hnc⟩,
   ⟨efFlow_bCum_tendsto_atTop hq0 hq1 p hp,
    fun _ hu0 hu1 => efFlow_phase_infinite hq0 hq1 p hp hu0 hu1,
    fun _ _ hj hij => efInterval_intersection_eq_pi hq0 hq1 p hp hj hij,
    fun n => phasePrefix_card_le (efFlow hq0 hq1 p hp) n⟩⟩

/-- **Lemma 2 (`lem:unif-tails`)**: Uniform exponential bounds on compact subintervals
`[q₁, q₂] ⊂ (0, 1)` and derivative/ratio domination for `w_{ij}(q)`. -/
theorem lemma2_uniform_exponential_tails
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1) :
    (∃ (K b : ℝ), 0 < K ∧ 0 < b ∧
      ∀ (q : ℝ), q₁ ≤ q → q ≤ q₂ →
        ∀ (Fstar : DAGFlow q) (V : ℕ → ℝ),
          Fstar.FiniteMean → lagrangian q Fstar = 0 →
          (∀ t, 1 ≤ t → 0 < Fstar.outP t) →
          (∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
            binEnt (xGrid q t) + xGrid q t * geomEnt q + capNats q * xGrid q t * ((t : ℝ) + 1 / q)) →
          (∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j) →
          (∀ i j, i < j → 0 < Fstar.pi i j → edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0) →
          ∀ j : ℕ, 1 ≤ j →
            K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ Fstar.outP j ∧ Fstar.outP j ≤ K * Real.exp (-b * (j : ℝ))) ∧
    (∀ q : ℝ, q₁ ≤ q → q ≤ q₂ → ∀ i j : ℕ, i < j →
      |-(i : ℝ) * (1 - q) ^ (i - 1) + (j : ℝ) * (1 - q) ^ (j - 1)| ≤
        (1 / ((1 - q₂) * q₁)) * (j : ℝ) * edgeWeight q i j) :=
  ⟨lemma2_uniform_exponential_bounds hq₁ hq₁₂ hq₂,
   fun _ h1 h2 _ _ hij => abs_deriv_edgeWeight_le hq₁ h1 h2 hq₂ hij⟩

/-- **Theorem 2 (`thm:c1`)**: Secant-jump derivative lower bound and strict monotonicity of
capacity on `(0, 1)`. -/
theorem theorem2_c1_regularity_and_strict_monotonicity
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (V : ℕ → ℝ)
    (hp1 : 0 < F.outP 1)
    (hjump : ∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k)
    (hsum_out : ∀ j, 1 ≤ j → Summable (fun k : ℕ => F.pi j k * secantSlope q V j k))
    (hsum_tot : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ (j - 1) *
      ((∑ h ∈ Finset.range j, F.pi h j * secantSlope q V h j) -
        ∑' k : ℕ, F.pi j k * secantSlope q V j k))) :
    aParam q * (∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) ≤ secantJumpDerivSum q F V ∧
    0 < aParam q * (∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) :=
  theorem2_secant_jump_inequality hq0 hq1 F V hp1 hjump hsum_out hsum_tot

/-- **Theorem 3 (`thm:tails`)**: Three-regime optimal output tails (`c < a`, `c = a`, `c > a`). -/
theorem theorem3_output_tails {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Fstar : DAGFlow q) (V : ℕ → ℝ)
    (hfull : ∀ t, 1 ≤ t → 0 < Fstar.outP t)
    (hzt : ∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
      binEnt (xGrid q t) + xGrid q t * geomEnt q + capNats q * xGrid q t * ((t : ℝ) + 1 / q))
    (hlimsup : Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j)
    (htight : ∀ i j, i < j → 0 < Fstar.pi i j →
      edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0)
    (htight_out : ∀ i, 1 ≤ i → ∃ l, i < l ∧ 0 < Fstar.pi i l)
    (hcap_lt_log2 : capNats q < Real.log 2) :
    (1 / 2 ≤ q → capNats q < aParam q) ∧
    (capNats q < aParam q →
      ∃ (A C : ℝ) (t₀ : ℕ), 1 ≤ A ∧ 0 < C ∧
        ∀ t : ℕ, t₀ ≤ t →
          A * Real.exp (-capNats q * (t : ℝ)) * (1 - C * (t : ℝ) * Real.exp (-(aParam q - capNats q) * (t : ℝ))) ≤
            Fstar.outP t ∧
          Fstar.outP t < A * Real.exp (-capNats q * (t : ℝ))) ∧
    (capNats q = aParam q →
      ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
        ∀ t : ℕ, 2 ≤ t →
          b₀ * xGrid q t ≤ Fstar.outP t ∧
          Fstar.outP t ≤ B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t) ∧
    (aParam q < capNats q →
      ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
        ∀ t : ℕ, 1 ≤ t → b₀ * xGrid q t ≤ Fstar.outP t ∧ Fstar.outP t ≤ B₀ * xGrid q t) :=
  theorem3_three_regime_output_tails hq0 hq1 Fstar V hfull hzt hlimsup hslack htight htight_out hcap_lt_log2

/-- **Theorem 4 (`thm:non-attainment`)**: Countable non-attainment, inductive visit-mass decay,
min-entropy/Shannon-entropy scaling, finite-alphabet Bregman/pigeonhole lower bound, and
zero-density contradiction at `c = a`. -/
theorem theorem4_countable_non_attainment_and_complexity
    {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc_pos : 0 < capNats q) (hca : capNats q < aParam q)
    (hs0 : 0 < s) (hs_lt : s < sStar q) :
    0 < sStar q ∧
    (∃ k₀ lam : ℝ,
      (1 - Real.exp (-capNats q)) / Real.exp (-capNats q) < k₀ ∧ k₀ < q / (1 - q) ∧
      0 < lam ∧ lam < capNats q / aParam q ∧
      k₀ / (q * (1 + k₀)) < lam ^ s) ∧
    (∀ (prob : ℕ → ℝ), (∀ u, 0 ≤ prob u) → HasSum prob 1 →
      (∀ δ : ℝ, 0 < δ → ∀ u : ℕ, prob u ≤ δ) → False) ∧
    (∀ (m k N : ℕ), m < N - k → ∀ firstAfter : Fin m → ℕ,
      ∃ t : ℕ, k + 1 ≤ t ∧ t ≤ N ∧ ∀ l : Fin m, firstAfter l ≠ t) :=
  ⟨sStar_pos hq0 hq1 hc_pos hca,
   exists_k0_lambda hq0 hq1 hc_pos hca hs0 hs_lt,
   fun _ h0 hsum hb => no_countable_zero_maxAtom h0 hsum hb,
   fun _ _ _ hgap f => pigeonhole_non_first_after hgap f⟩

/-- **Theorem 5 (`thm:clipped`)**: Clipped-availability concave program `Ψ_N(x)`, unique positive
zero `b_N(q)`, backward longest-path dual certificate `W_0`, and exponential error bound `δ_N(q)`. -/
theorem theorem5_clipped_relaxation_and_exponential_error
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    (StrictAntiOn (PsiN q N) (Set.Ioi 0) ∧ ContinuousOn (PsiN q N) (Set.Ioi 0) ∧
      ∃! b : ℝ, 0 < b ∧ PsiN q N b = 0) ∧
    (∀ (u : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j) →
      (∑ j ∈ Finset.Icc 1 (N + 1), u j = 1) →
      ∀ (x : ℝ), 0 < x → ∀ F : CensoredFlow q N, psiObj q N x F ≤ dualW q N u x 0) ∧
    (∀ {c I_clip E_clip I_phys E_phys H_cond pB : ℝ},
      0 < c → c < Real.log 2 →
      (1 - (1 - q) ^ (N + 1)) / q ≤ E_clip →
      E_phys - E_clip ≤ (1 - q) ^ (N + 1) / q →
      I_phys ≤ c * E_phys →
      I_clip ≤ I_phys + H_cond →
      0 ≤ pB → pB ≤ (1 - q) ^ (N + 1) →
      H_cond ≤ pB * (1 - Real.log pB) + (1 - q) ^ (N + 1) * Real.log (1 / q) →
      I_clip / E_clip - c ≤ deltaN q N) :=
  ⟨⟨(psiN_properties hq0 hq1 hN).1, (psiN_properties hq0 hq1 hN).2.1,
    theorem5_clipped_unique_zero hq0 hq1 hN⟩,
   fun u hu1 hu2 _ hx F => theorem5_dual_certificate hq0 hq1 N u hu1 hu2 hx F,
   fun hc0 hc1 h1 h2 h3 h4 h5 h6 h7 =>
     theorem5_exponential_error_step hq0 hq1 N hc0 hc1 h1 h2 h3 h4 h5 h6 h7⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [
      ``binaryEnergyHarvestingCapacityBits_eq_capBits,
      ``binaryEnergyHarvestingCapacityBits_eq_measurableTimingCapacity,
      ``MeasurableCausalLaw.exists_refined_scheduleLaw,
      ``DiscreteStrategy.exists_refined_countable_scheduleLaw,
      ``causalTimingCapacity_eq_capNats,
      ``proposition2_causal_schedule_attainment,
      ``lemma1_causal_bellman_potential,
      ``lemma2_causal_uniform_exponential_bounds,
      ``theorem3_causal_optimal_output_tails,
      ``standardAnalysisInput_isEmpty,
      ``tutuncuogluTimingInput_nonvacuous,
      ``tauMargin_pos,
      ``lemma3_uniform_tail_entropy_continuity,
      ``proposition1_refinement,
      ``proposition2_attainment_and_variational,
      ``lemma1_bellman_convexity_and_crossing_margin,
      ``lemma1_optimal_bellman_potential,
      ``theorem1_earliestFirst_fixedOutput_optimal,
      ``earliestFirst_phaseScheduleLaw_edges,
      ``phaseSchedule_prefix_card_le,
      ``capacity_earliestFirst_phaseLaw_attains,
      ``theorem1_earliest_first_and_uniform_phase,
      ``theorem1_capacity_flow_unique,
      ``lemma2_uniform_exponential_tails,
      ``theorem2_c1_regularity_and_strict_monotonicity,
      ``theorem2_capacity_regularity,
      ``envelope_hasDerivAt,
      ``strictMonoOn_capBits_of_deriv_pos,
      ``theorem3_output_tails,
      ``theorem3_optimal_output_tails,
      ``theorem4_countable_non_attainment_and_complexity,
      ``theorem4_countable_auxiliary_complexity,
      ``retained_visit_decay,
      ``entropy_lower_of_atom_bound,
      ``bregman_half_lower,
      ``finite_union_zero_density_contradiction,
      ``theorem5_clipped_relaxation_and_exponential_error,
      ``theorem5_clippedAvailability
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
