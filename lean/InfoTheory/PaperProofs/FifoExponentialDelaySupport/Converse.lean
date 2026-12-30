import InfoTheory.PaperProofs.FifoExponentialDelaySupport.Achievability
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.RateBound

/-!
# Converse for exponential service at every packet rate

A weak converse for every finite code: with unit exponential service, `M` messages, mean
last departure `n/ℓ` and average error probability `ε`,
`(1-ε) log M ≤ n log (1/ℓ) + log 2`.
The output gaps are compared with independent exponential gaps of rate `ℓ`, and the
inequality `x + 1 ≤ exp (x - log 2) + log 2` is integrated for each message. The operational
capacity follows together with the achievability part.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.FifoExponentialDelay

open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Solutions.TimingChannelGeneralQueueSupport

noncomputable section

/-- Test function: the reference density over the output density, with weight `1 + M` on the
decoding region `A` and `1` elsewhere. -/
private def testRatio (ℓ : ℝ) (M : ℕ) {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (y : Fin n → ℝ) : ℝ≥0∞ :=
  (fifoGapDensity 0 x y)⁻¹ *
    (exponentialVectorDensity ℓ y * (1 + (M : ℝ≥0∞) * A.indicator (fun _ => 1) y))

private theorem gapDensity_measurable {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ => fifoGapDensity 0 x y) := by
  change Measurable ((fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => fifoGapDensity p.1 p.2.1 p.2.2) ∘
    fun y => (0, x, y))
  exact (fifoGapDensity_measurable n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem weight_measurable (M : ℕ) {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    Measurable (fun y : Fin n → ℝ => 1 + (M : ℝ≥0∞) * A.indicator (fun _ => (1 : ℝ≥0∞)) y) := by
  have h : Measurable (A.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA
  fun_prop

private theorem testRatio_measurable (ℓ : ℝ) (M : ℕ) {n : ℕ} (x : Fin n → ℝ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) : Measurable (testRatio ℓ M x A) :=
  (gapDensity_measurable x).inv.mul
    ((exponentialVectorDensity_measurable ℓ n).mul (weight_measurable M hA))

/-- The expectation of the test function under the output law is bounded by the total
weight under the reference law. -/
private theorem testRatio_lintegral_le {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) {n : ℕ} (x : Fin n → ℝ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (∫⁻ s, testRatio ℓ M x A (fifoGapRun n 0 x s).1 ∂expVectorMeasure 1 n) ≤
      1 + (M : ℝ≥0∞) * expVectorMeasure ℓ n A := by
  let hQ := expVectorMeasure_isProbabilityMeasure ℓ hℓ n
  rw [fifoGapDensity_lintegral n 0 x _ (testRatio_measurable ℓ M x hA)]
  calc
    _ ≤ ∫⁻ y, exponentialVectorDensity ℓ y *
        (1 + (M : ℝ≥0∞) * A.indicator (fun _ => 1) y) := by
      refine lintegral_mono fun y => ?_
      change fifoGapDensity 0 x y * ((fifoGapDensity 0 x y)⁻¹ * _) ≤ _
      rw [← mul_assoc]
      exact (mul_le_mul' (ENNReal.mul_inv_le_one _) le_rfl).trans_eq (one_mul _)
    _ = ∫⁻ y, 1 + (M : ℝ≥0∞) * A.indicator (fun _ => 1) y ∂expVectorMeasure ℓ n :=
      (exponentialVectorDensity_lintegral ℓ hℓ n _ (weight_measurable M hA)).symm
    _ = _ := by
      have hI : (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂expVectorMeasure ℓ n) =
          expVectorMeasure ℓ n A := lintegral_indicator_one hA
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (measurable_const.indicator hA), hI]

private theorem add_one_le_half_exp (X : ℝ) : X + 1 ≤ Real.log 2 + 1 / 2 * Real.exp X := by
  have h := Real.add_one_le_exp (X - Real.log 2)
  rw [Real.exp_sub, Real.exp_log two_pos] at h
  linarith

/-- Pointwise bound behind the converse, for positive service times. -/
private theorem pointwise_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) {M : ℕ} (hM : 0 < M) {n : ℕ}
    (x : Fin n → ℝ) (A : Set (Fin n → ℝ)) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ENNReal.ofReal (Real.log M) * A.indicator (fun _ => 1) (fifoGapRun n 0 x s).1 +
        (ENNReal.ofReal (∑ i, s i) + 1) ≤
      ENNReal.ofReal ((n : ℝ) * -Real.log ℓ + Real.log 2) +
        (ENNReal.ofReal ℓ * ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i) +
          ENNReal.ofReal (1 / 2) * testRatio ℓ M x A (fifoGapRun n 0 x s).1) := by
  let y := (fifoGapRun n 0 x s).1
  have hy : ∀ i, 0 < y i := fifoGapRun_pos n 0 x s hs
  let σ := ∑ i, s i
  let τ := ∑ i, y i
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun i _ => (hs i).le
  have hτ : 0 ≤ τ := Finset.sum_nonneg fun i _ => (hy i).le
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hL : 0 ≤ (n : ℝ) * -Real.log ℓ + Real.log 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (neg_nonneg.mpr (Real.log_nonpos hℓ.le hℓ')))
      (Real.log_nonneg one_le_two)
  let χ : ℝ := A.indicator (fun _ => (1 : ℝ)) y
  have hχ0 : 0 ≤ χ := indicator_nonneg (fun _ _ => zero_le_one) _
  have hχ : A.indicator (fun _ => (1 : ℝ≥0∞)) y = ENNReal.ofReal χ := by
    by_cases h : y ∈ A <;> simp [χ, h]
  have hE : Real.exp (Real.log M * χ) ≤ 1 + M * χ := by
    by_cases h : y ∈ A
    · simp only [χ, indicator_of_mem h, mul_one]
      rw [Real.exp_log (by linarith)]
      linarith
    · simp [χ, h]
  let e := Real.exp ((n : ℝ) * Real.log ℓ - ℓ * τ + σ)
  have hT : testRatio ℓ M x A y = ENNReal.ofReal (e * (1 + M * χ)) := by
    have h1 : fifoGapDensity 0 x y = ENNReal.ofReal (Real.exp (-σ)) := by
      rw [show fifoGapDensity 0 x y = exponentialVectorDensity 1 s from fifoGapDensity_run n 0 x s,
        exponentialVectorDensity_eq_of_pos zero_lt_one hs, Real.log_one, mul_zero, one_mul, zero_sub]
    rw [testRatio, h1, exponentialVectorDensity_eq_of_pos hℓ hy, hχ,
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg M) hχ0),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_pos.mpr (Real.exp_pos _)).le,
      ← mul_assoc, ← Real.exp_neg, ← Real.exp_add]
    congr 3
    ring
  have hreal : Real.log M * χ + (σ + 1) ≤
      ((n : ℝ) * -Real.log ℓ + Real.log 2) + (ℓ * τ + 1 / 2 * (e * (1 + M * χ))) := by
    have h := add_one_le_half_exp (Real.log M * χ + ((n : ℝ) * Real.log ℓ - ℓ * τ + σ))
    rw [Real.exp_add] at h
    have h2 := mul_le_mul_of_nonneg_right hE (Real.exp_pos ((n : ℝ) * Real.log ℓ - ℓ * τ + σ)).le
    change _ ≤ (1 + M * χ) * e at h2
    linarith
  change ENNReal.ofReal (Real.log M) * A.indicator (fun _ => 1) y + (ENNReal.ofReal σ + 1) ≤
    _ + (ENNReal.ofReal ℓ * ENNReal.ofReal τ + ENNReal.ofReal (1 / 2) * testRatio ℓ M x A y)
  have he : 0 ≤ e * (1 + M * χ) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg M) hχ0))
  rw [hT, hχ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hlogM, ← ENNReal.ofReal_add hσ zero_le_one,
    ← ENNReal.ofReal_add (mul_nonneg hlogM hχ0) (by linarith), ← ENNReal.ofReal_mul hℓ.le,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg hℓ.le hτ) (by linarith),
    ← ENNReal.ofReal_add hL (add_nonneg (mul_nonneg hℓ.le hτ) (by linarith))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The converse bound for one message, before summing over the messages. -/
private theorem message_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) {M : ℕ} (hM : 0 < M) {n : ℕ}
    (x : Fin n → ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    ENNReal.ofReal (Real.log M) * expVectorMeasure 1 n {s | (fifoGapRun n 0 x s).1 ∈ A} +
        (ENNReal.ofReal n + 1) ≤
      ENNReal.ofReal ((n : ℝ) * -Real.log ℓ + Real.log 2) +
        (ENNReal.ofReal ℓ * meanDuration n x +
          ENNReal.ofReal (1 / 2) * (1 + (M : ℝ≥0∞) * expVectorMeasure ℓ n A)) := by
  let hP := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  have hrun : Measurable (fun s : Fin n → ℝ => (fifoGapRun n 0 x s).1) :=
    (fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id)
  have hC : MeasurableSet {s | (fifoGapRun n 0 x s).1 ∈ A} := hrun hA
  have hsum : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (∑ i, y i)) := by fun_prop
  have hind : Measurable (fun s : Fin n → ℝ => A.indicator (fun _ => (1 : ℝ≥0∞))
      (fifoGapRun n 0 x s).1) := (measurable_const.indicator hA).comp hrun
  have hind' : Measurable (fun s : Fin n → ℝ => ENNReal.ofReal (Real.log M) *
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fifoGapRun n 0 x s).1) := hind.const_mul _
  have htime : Measurable (fun s : Fin n → ℝ =>
      ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i)) := hsum.comp hrun
  have hdur : Measurable (fun s : Fin n → ℝ => ENNReal.ofReal ℓ *
      ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i)) := htime.const_mul _
  have h := lintegral_mono_ae ((expVectorMeasure_ae_pos 1 zero_lt_one n).mono
    fun s hs => pointwise_bound hℓ hℓ' hM x A s hs)
  rw [lintegral_add_left hind', lintegral_const_mul _ hind,
    lintegral_add_left hsum, lintegral_add_left measurable_const, lintegral_add_left hdur,
    lintegral_const_mul _ htime, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    expVectorMeasure_lintegral_sum 1 zero_lt_one] at h
  simp only [lintegral_const, measure_univ, mul_one, div_one] at h
  have hCe : (∫⁻ s, A.indicator (fun _ => (1 : ℝ≥0∞)) (fifoGapRun n 0 x s).1
      ∂expVectorMeasure 1 n) = expVectorMeasure 1 n {s | (fifoGapRun n 0 x s).1 ∈ A} :=
    lintegral_indicator_one hC
  rw [hCe] at h
  exact h.trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul' le_rfl (testRatio_lintegral_le hℓ M x hA))))

/-- **Finite-length converse.** For unit exponential service, every code without feedback
with `M` messages, `n` packets, mean last departure at most `n/ℓ` and average error
probability at most `ε` satisfies `(1-ε) log M ≤ n log (1/ℓ) + log 2`. -/
theorem unitCode_log_le {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) {n M : ℕ} (hM : 0 < M) {ε : ℝ}
    (h : HasFifoCode unitExponentialService n M ((n : ℝ) / ℓ) ε) :
    (1 - ε) * Real.log M ≤ (n : ℝ) * -Real.log ℓ + Real.log 2 := by
  obtain ⟨enc, dec, hdec, -, -, hdur, herr⟩ := h
  let hP := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  let hQ := expVectorMeasure_isProbabilityMeasure ℓ hℓ n
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let x (m : Fin M) := epochGaps (enc m)
  have hx (m : Fin M) : gapEpochs (x m) = enc m := gapEpochs_epochGaps (enc m)
  let D (y : Fin n → ℝ) := dec (gapEpochs y)
  have hD : Measurable D := hdec.comp continuous_gapEpochs.measurable
  let A (m : Fin M) : Set (Fin n → ℝ) := {y | D y = m}
  have hA (m : Fin M) : MeasurableSet (A m) := hD (measurableSet_singleton m)
  let C (m : Fin M) : Set (Fin n → ℝ) := {s | (fifoGapRun n 0 (x m) s).1 ∈ A m}
  have hC (m : Fin M) : MeasurableSet (C m) :=
    ((fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id)) (hA m)
  -- the deadline
  have hdur' : ENNReal.ofReal ℓ * ∑ m, meanDuration n (x m) ≤ ENNReal.ofReal ((M : ℝ) * n) := by
    simp_rw [meanDuration_eq, hx]
    refine (mul_le_mul' le_rfl hdur).trans_eq ?_
    rw [← ENNReal.ofReal_mul hℓ.le]
    congr 1
    have := hℓ.ne'
    field_simp
  -- the decoding regions are disjoint
  have hregions : ∑ m, expVectorMeasure ℓ n (A m) ≤ 1 := by
    have hd : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
      Set.disjoint_left.mpr fun y hi hj => hij (hi.symm.trans hj)
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hd hA]
    exact prob_le_one
  -- the error probability
  have herr' : (M : ℝ) * (1 - ε) ≤ ∑ m, (expVectorMeasure 1 n (C m)).toReal := by
    have he (m : Fin M) : (∫⁻ s : Fin n → ℝ, if dec (lindleyDepartures n (enc m) s) ≠ m
        then ENNReal.ofReal (∏ i, unitExponentialService.pdf (s i)) else 0) =
        expVectorMeasure 1 n (C m)ᶜ := by
      have hg := gapError_eq (x m) D hD m
      simp only [D, gapEpochs_epochGaps, hx] at hg
      exact hg.symm
    simp_rw [he] at herr
    have hc (m : Fin M) : (expVectorMeasure 1 n (C m)ᶜ).toReal =
        1 - (expVectorMeasure 1 n (C m)).toReal := by
      rw [prob_compl_eq_one_sub (hC m), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    simp_rw [hc] at herr
    rw [one_div_mul_eq_div, div_le_iff₀ hM', Finset.sum_sub_distrib] at herr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at herr
    linarith
  -- sum over the messages
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin M) _ =>
    message_bound hℓ hℓ' hM (x m) (hA m)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hL : 0 ≤ (n : ℝ) * -Real.log ℓ + Real.log 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (neg_nonneg.mpr (Real.log_nonpos hℓ.le hℓ')))
      (Real.log_nonneg one_le_two)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hlast : ENNReal.ofReal (1 / 2) * ((M : ℝ≥0∞) + M * ∑ m, expVectorMeasure ℓ n (A m)) ≤
      ENNReal.ofReal M := by
    calc
      _ ≤ ENNReal.ofReal (1 / 2) * ((M : ℝ≥0∞) + M * 1) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hregions))
      _ = _ := by
        rw [mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hM'.le hM'.le,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hfin : (∑ m, expVectorMeasure 1 n (C m)) =
      ENNReal.ofReal (∑ m, (expVectorMeasure 1 n (C m)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hsum' := hsum.trans (add_le_add le_rfl (add_le_add hdur' hlast))
  change ENNReal.ofReal (Real.log M) * (∑ m, expVectorMeasure 1 n (C m)) + _ ≤ _ at hsum'
  have hK : 0 ≤ ∑ m, (expVectorMeasure 1 n (C m)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hfin, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hlogM, ← ENNReal.ofReal_mul hM'.le,
    ← ENNReal.ofReal_mul hM'.le, ← ENNReal.ofReal_add (by positivity) hM'.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hM'.le hL) (by positivity))] at hsum'
  have hfinal := mul_le_mul_of_nonneg_left herr' hlogM
  refine le_of_mul_le_mul_left ?_ hM'
  linarith

/-- **Converse.** No number of nats per packet above `log (1/ℓ)` is achievable. -/
theorem le_of_mem_packetRates_unit {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1)
    (hu : u ∈ packetRates unitExponentialService ℓ) : u ≤ -Real.log ℓ := by
  by_contra! hlt
  have hL : 0 ≤ -Real.log ℓ := neg_nonneg.mpr (Real.log_nonpos hℓ.le hℓ')
  have hu0 : 0 < u := hL.trans_lt hlt
  let ε := (u + Real.log ℓ) / (2 * u)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hεu : ε * u = (u + Real.log ℓ) / 2 := by
    dsimp only [ε]; field_simp
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨N, hN⟩ := hu.2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.log 2 / ((u + Real.log ℓ) / 2))
  let n := max N k
  have hcode := unitCode_log_le hℓ hℓ' (messageCount_pos u n) (hN n (le_max_left _ _))
  have hcount : (n : ℝ) * u ≤ Real.log 2 + Real.log (messageCount u n) := by
    have hM : (1 : ℝ) ≤ messageCount u n := by exact_mod_cast messageCount_pos u n
    have hfloor : Real.exp ((n : ℝ) * u) < messageCount u n + 1 :=
      (Nat.lt_floor_add_one _).trans_le
        (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
    rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hcount (sub_nonneg.mpr hε1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : (1 - ε) * Real.log 2 ≤ Real.log 2 :=
    mul_le_of_le_one_left hlog2.le (by linarith)
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _)
  rw [div_lt_iff₀ (by linarith)] at hk
  have h3 := mul_le_mul_of_nonneg_right hkn (show 0 ≤ (u + Real.log ℓ) / 2 by linarith)
  have h4 : (1 - ε) * ((n : ℝ) * u) = n * u - n * ((u + Real.log ℓ) / 2) := by
    rw [← hεu]; ring
  linarith

/-- For unit exponential service at packet rate `ℓ` in `(0,1)`, the largest number of nats
per packet without feedback is `log (1/ℓ)`. -/
theorem sSup_packetRates_unit {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 1) :
    sSup (packetRates unitExponentialService ℓ) = Real.log (1 / ℓ) := by
  have hL : 0 < -Real.log ℓ := neg_pos.mpr (Real.log_neg hℓ hℓ')
  rw [one_div, Real.log_inv]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, mem_packetRates_unit hℓ le_rfl hL⟩
    (fun u hu => le_of_mem_packetRates_unit hℓ hℓ'.le hu) fun w hw => ?_
  obtain ⟨u, hu₁, hu₂⟩ := exists_between (max_lt hw hL)
  exact ⟨u, mem_packetRates_unit hℓ ((le_max_right _ _).trans hu₁.le) hu₂,
    (le_max_left _ _).trans_lt hu₁⟩

end

end InfoTheory.PaperProofs.FifoExponentialDelay
