import InfoTheory.PaperProofs.FifoExponentialDelaySupport.Reduction
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ContinuousCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.Threshold
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.AsymptoticCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.GenericServiceDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Achievability for exponential service at every packet rate

For unit exponential service and every packet rate `ℓ` in `(0,1)`, every number of nats
per packet below `log (1/ℓ)` is achievable without feedback. The codewords are drawn from
a Poisson process of rate slightly above `ℓ`, and the decoder is a likelihood threshold.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.FifoExponentialDelay

open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Solutions.TimingChannelGeneralQueueSupport

noncomputable section

theorem messageCount_pos (u : ℝ) (n : ℕ) : 0 < messageCount u n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-! ## Finite block length -/

private theorem unitDensity_prod {n : ℕ} (s : Fin n → ℝ) :
    exponentialVectorDensity 1 s = ENNReal.ofReal (∏ i, unitExponentialService.pdf (s i)) := by
  unfold exponentialVectorDensity
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => unitExponentialService.nonneg (s i))]
  simp [exponentialDensity, unitExponentialService]

/-- Expected last departure for the arrival gaps `x` and unit exponential service. -/
def meanDuration (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i) ∂expVectorMeasure 1 n

theorem meanDuration_eq (n : ℕ) (x : Fin n → ℝ) :
    meanDuration n x = ∫⁻ s, ENNReal.ofReal
      (lastDeparture n (gapEpochs x) s * ∏ i, unitExponentialService.pdf (s i)) := by
  have hm : Measurable (fun s : Fin n → ℝ => ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i)) :=
    (by fun_prop : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (∑ i, y i)).comp
      ((fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id))
  rw [meanDuration, exponentialVectorDensity_lintegral 1 zero_lt_one n _ hm]
  exact lintegral_congr fun s => by
    rw [unitDensity_prod, ← lastDeparture_fifoGapRun_zero, mul_comm,
      ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => unitExponentialService.nonneg (s i))]

/-- The error probability of message `m`, as an integral against the service density. -/
theorem gapError_eq {n M : ℕ} (x : Fin n → ℝ) (decode : (Fin n → ℝ) → Fin M)
    (hdecode : Measurable decode) (m : Fin M) :
    expVectorMeasure 1 n {s | decode (fifoGapRun n 0 x s).1 ≠ m} =
      ∫⁻ s : Fin n → ℝ,
        if decode (epochGaps (lindleyDepartures n (gapEpochs x) s)) ≠ m
        then ENNReal.ofReal (∏ i : Fin n, unitExponentialService.pdf (s i)) else 0 := by
  let E := {s | decode (fifoGapRun n 0 x s).1 ≠ m}
  have hr : Measurable (fun s : Fin n → ℝ => (fifoGapRun n 0 x s).1) :=
    (fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := (measurableSet_eq_fun (hdecode.comp hr) measurable_const).compl
  let F : (Fin n → ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hE
  calc
    _ = ∫⁻ s, F s ∂expVectorMeasure 1 n := (lintegral_indicator_one hE).symm
    _ = ∫⁻ s, exponentialVectorDensity 1 s * F s :=
      exponentialVectorDensity_lintegral 1 zero_lt_one n F hF
    _ = _ := by
      refine lintegral_congr fun s => ?_
      rw [← gapEpochs_fifoGapRun_zero, epochGaps_gapEpochs, unitDensity_prod]
      by_cases h : decode (fifoGapRun n 0 x s).1 ≠ m <;> simp [F, E, h]

/-- A code with a prescribed number of messages exists as soon as the normalized expected
duration and the normalized error bound of the random code add up to less than one. -/
theorem unitCode_of_slack {n M : ℕ} (hM : 0 < M) {a b γ δ ε t : ℝ} (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 1) (hε : 0 < ε)
    (hγ : γ ≤ -Real.log a - 2 * δ)
    (hSlack :
      ENNReal.ofReal ((n : ℝ) / a + 1 / b) / ENNReal.ofReal t +
        ((expVectorMeasure a n (fifoArrivalBad a δ n) +
          expVectorMeasure 1 n (fifoServiceBad δ n)) +
          ((M - 1 : ℕ) : ℝ≥0∞) *
            ((ENNReal.ofReal b)⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) /
          ENNReal.ofReal ε < 1) :
    HasFifoCode unitExponentialService n M t ε := by
  let hA := expVectorMeasure_isProbabilityMeasure a ha n
  let hS := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  have hd : Measurable (meanDuration n) := by
    have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (∑ i, fifoGapOutput p i)) :=
      (by fun_prop : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (∑ i, y i)).comp
        (fifoGapOutput_measurable n)
    exact hm.lintegral_prod_right'
  have hCost := fifoGapRun_empty_duration_lintegral_le ha hb hsum n
  have hSlack' := (add_le_add (ENNReal.div_le_div_right hCost (ENNReal.ofReal t))
    le_rfl).trans_lt hSlack
  obtain ⟨code, decode, hdec, hcode, hcost, herr⟩ :=
    exists_continuous_codebook hM (fifoThresholdSet_measurable ha b γ n)
      (fifoGapOutput_measurable n) (meanDuration n) hd (expVectorMeasure_ae_pos a ha n)
      ((ENNReal.ofReal_pos.mpr ht).ne') ENNReal.ofReal_ne_top
      ((ENNReal.ofReal_pos.mpr hε).ne') ENNReal.ofReal_ne_top
      (fifoThresholdSet_miss_le ha hb hsum hγ n)
      (Eventually.of_forall fun z => fifoThresholdSet_false_le a b γ n (fifoGapOutput z))
      hSlack'
  refine ⟨fun m => gapEpochs (code m), decode ∘ epochGaps, hdec.comp continuous_epochGaps.measurable,
    fun m => gapEpochs_nonneg fun i => (hcode m i).le,
    fun m => gapEpochs_monotone fun i => (hcode m i).le, ?_, ?_⟩
  · simp_rw [← meanDuration_eq]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    exact hcost
  · simp only [Function.comp_apply]
    simp_rw [← gapError_eq _ decode hdec]
    exact fifoCodingAverageError_le hM hε.le _ herr

/-! ## Large block length -/

theorem codingParameters_exist {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 0 ≤ u) (hu' : u < -Real.log ℓ) :
    ∃ a γ δ : ℝ, ℓ < a ∧ a < 1 ∧ u < γ ∧ 0 < δ ∧ δ < 1 ∧ γ ≤ -Real.log a - 2 * δ := by
  have hLow : ℓ < Real.exp (-u) := by
    rw [← Real.log_lt_iff_lt_exp hℓ]; linarith
  have hHigh : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨a, ha₀, ha₁⟩ := exists_between hLow
  have ha : 0 < a := hℓ.trans ha₀
  have hGap : u < -Real.log a := by
    have := (Real.log_lt_iff_lt_exp ha).mpr ha₁
    linarith
  let γ := (u - Real.log a) / 2
  let δ := min (1 / 2 : ℝ) ((-Real.log a - γ) / 2)
  have hγ₁ : γ < -Real.log a := by dsimp [γ]; linarith
  refine ⟨a, γ, δ, ha₀, ha₁.trans_le hHigh, by dsimp [γ]; linarith,
    lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have h : δ ≤ _ := min_le_right (1 / 2 : ℝ) ((-Real.log a - γ) / 2)
  linarith

theorem messageCount_sub_one_le (u : ℝ) (n : ℕ) :
    ((messageCount u n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * u) := by
  have hN : messageCount u n - 1 ≤ Nat.floor (Real.exp ((n : ℝ) * u)) := by
    change max 1 _ - 1 ≤ _
    omega
  exact (Nat.cast_le.mpr hN).trans (Nat.floor_le (Real.exp_nonneg _))

private theorem falseHit_tendsto {a u γ : ℝ} (ha₁ : a < 1) (hγ : u < γ) :
    Tendsto (fun n : ℕ => ((messageCount u n - 1 : ℕ) : ℝ≥0∞) *
      ((ENNReal.ofReal (1 - a))⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) atTop (𝓝 0) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha₁
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (u - γ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hN.atTop_mul_const_of_neg (sub_neg.mpr hγ))
  have hUpper : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 - a)⁻¹ * Real.exp ((n : ℝ) * (u - γ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hExp.const_mul (1 - a)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  have hBound : ((messageCount u n - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * u)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (messageCount_sub_one_le u n)
  refine (mul_le_mul' hBound le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [mul_sub, Real.exp_sub]
  ring

private theorem deadline_tendsto {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha₀ : ℓ < a) (ha₁ : a < 1) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) / a + 1 / (1 - a)) /
      ENNReal.ofReal ((n : ℝ) / ℓ)) atTop (𝓝 (ENNReal.ofReal (ℓ / a))) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have h := ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := ℓ / a) |>.add (hInv.const_mul (ℓ / (1 - a))))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← ENNReal.ofReal_div_of_pos (div_pos hn' hℓ)]
  congr 1
  have ha : a ≠ 0 := (hℓ.trans ha₀).ne'
  have hb : 1 - a ≠ 0 := (sub_pos.mpr ha₁).ne'
  have := hn'.ne'
  have := hℓ.ne'
  field_simp

private theorem slack_eventually {ℓ a u γ ε : ℝ} (hℓ : 0 < ℓ) (ha₀ : ℓ < a) (ha₁ : a < 1)
    (hγ : u < γ) (hε : 0 < ε) (η : ℕ → ℝ≥0∞) (hη : Tendsto η atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) / a + 1 / (1 - a)) / ENNReal.ofReal ((n : ℝ) / ℓ) +
        (η n + ((messageCount u n - 1 : ℕ) : ℝ≥0∞) *
          ((ENNReal.ofReal (1 - a))⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) /
            ENNReal.ofReal ε < 1 := by
  have hErr := hη.add (falseHit_tendsto ha₁ hγ)
  have hProb := ENNReal.Tendsto.div_const hErr
    (b := ENNReal.ofReal ε) (Or.inr (ENNReal.ofReal_pos.mpr hε).ne')
  have hAll := (deadline_tendsto hℓ ha₀ ha₁).add hProb
  simp only [add_zero, ENNReal.zero_div] at hAll
  have hlt : ENNReal.ofReal (ℓ / a) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact (div_lt_one (hℓ.trans ha₀)).mpr ha₀
  exact hAll.eventually_lt_const hlt

/-- Every number of nats per packet below `log (1/ℓ)` is achievable for unit exponential
service at packet rate `ℓ`. -/
theorem mem_packetRates_unit {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 0 ≤ u) (hu' : u < -Real.log ℓ) :
    u ∈ packetRates unitExponentialService ℓ := by
  refine ⟨hu, fun ε hε => ?_⟩
  obtain ⟨a, γ, δ, ha₀, ha₁, hγ₀, hδ₀, hδ₁, hγ₁⟩ := codingParameters_exist hℓ hu hu'
  have ha : 0 < a := hℓ.trans ha₀
  let η (n : ℕ) := expVectorMeasure a n (fifoArrivalBad a δ n) +
    expVectorMeasure 1 n (fifoServiceBad δ n)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, fifoArrivalBad, fifoServiceBad, one_mul, add_zero] using
      (expVectorMeasure_sum_lower_tendsto ha hδ₀ hδ₁).add
        (expVectorMeasure_sum_upper_tendsto (a := 1) zero_lt_one hδ₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slack_eventually hℓ ha₀ ha₁ hγ₀ hε η hη)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn₀ : 0 < n := Nat.zero_lt_one.trans_le ((le_max_left 1 N).trans hn)
  exact unitCode_of_slack (messageCount_pos u n) (div_pos (Nat.cast_pos.mpr hn₀) hℓ) ha
    (sub_pos.mpr ha₁) (by ring) hε hγ₁ (hN n ((le_max_right 1 N).trans hn))

end

end InfoTheory.PaperProofs.FifoExponentialDelay
