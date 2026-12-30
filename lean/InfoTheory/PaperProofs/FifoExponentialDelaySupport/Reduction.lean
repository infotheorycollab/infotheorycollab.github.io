import InfoTheory.PaperProofs.FifoServiceShift
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialBlock

/-!
# Exponential service with a fixed delay: reduction to unit service

The exponential service densities, their delayed versions and Borel laws, and the
two changes of the time axis that reduce the operational capacity without feedback of
the delayed exponential queue to the exponential queue of unit service rate.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.FifoExponentialDelay

open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Solutions.TimingChannelGeneralQueueSupport
open InfoTheory.Known.Certificates.TimingChannelGeneralQueue

noncomputable section

/-! ## The service laws -/

/-- The exponential density of rate `μ`. -/
def expPdf (μ x : ℝ) : ℝ := if 0 < x then μ * Real.exp (-μ * x) else 0

theorem expPdf_eq_unit {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    expPdf μ x = μ * unitExponentialPdf (μ * x) := by
  by_cases hx : 0 < x
  · rw [expPdf, ite_eq_left hx, unitExponentialPdf,
      indicator_of_mem (show μ * x ∈ Ioi 0 from mul_pos hμ hx), neg_mul]
  · rw [expPdf, ite_eq_right hx, unitExponentialPdf, indicator_of_notMem
      (show μ * x ∉ Ioi 0 from not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hμ.le (not_lt.mp hx))),
      mul_zero]

private theorem unit_moment_integrable :
    Integrable (fun x : ℝ => x * unitExponentialPdf x) volume := by
  by_contra h
  have hm : ∫ x : ℝ, x * unitExponentialPdf x = 1 := unitExponentialService.mean_eq
  rw [integral_undef h] at hm
  norm_num at hm

private theorem expPdf_entropyTerm {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    (if expPdf μ x ≤ 0 then 0 else -expPdf μ x * Real.log (expPdf μ x)) =
      μ * ((μ * x) * unitExponentialPdf (μ * x)) -
        (μ * Real.log μ) * unitExponentialPdf (μ * x) := by
  by_cases hx : 0 < x
  · have hp : 0 < expPdf μ x := by
      rw [expPdf, ite_eq_left hx]; exact mul_pos hμ (Real.exp_pos _)
    rw [ite_eq_right hp.not_ge, expPdf, ite_eq_left hx, Real.log_mul hμ.ne' (Real.exp_ne_zero _),
      Real.log_exp, unitExponentialPdf, indicator_of_mem (show μ * x ∈ Ioi 0 from mul_pos hμ hx)]
    ring_nf
  · have h := expPdf_eq_unit hμ x
    rw [expPdf, ite_eq_right hx] at h
    have hz : unitExponentialPdf (μ * x) = 0 := (mul_eq_zero.mp h.symm).resolve_left hμ.ne'
    simp [expPdf, hx, hz]

/-- Exponential service of rate `μ` in the queue model with service densities. -/
def exponentialService (μ : ℝ) (hμ : 0 < μ) : ServiceDensity where
  pdf := expPdf μ
  nonneg x := by
    unfold expPdf
    split_ifs
    · exact (mul_pos hμ (Real.exp_pos _)).le
    · exact le_rfl
  pos_support x hx := by simp [expPdf, not_lt.mpr hx]
  integrable := by
    simp only [funext (expPdf_eq_unit hμ)]
    exact (unitExponentialService.integrable.comp_mul_left' hμ.ne').const_mul μ
  integral_one := by
    have h1 : ∫ x : ℝ, unitExponentialPdf x = 1 := unitExponentialService.integral_one
    simp only [expPdf_eq_unit hμ, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun x => unitExponentialPdf x), h1, abs_of_pos (inv_pos.mpr hμ),
      smul_eq_mul, mul_one, mul_inv_cancel₀ hμ.ne']
  finite_entropy := by
    simp only [expPdf_entropyTerm hμ]
    exact ((unit_moment_integrable.comp_mul_left' hμ.ne').const_mul μ).sub
      ((unitExponentialService.integrable.comp_mul_left' hμ.ne').const_mul _)
  mean := 1 / μ
  mean_pos := one_div_pos.mpr hμ
  mean_eq := by
    have hm : ∫ x : ℝ, x * unitExponentialPdf x = 1 := unitExponentialService.mean_eq
    have h (x : ℝ) : x * expPdf μ x = (μ * x) * unitExponentialPdf (μ * x) := by
      rw [expPdf_eq_unit hμ]; ring
    simp only [h]
    rw [Measure.integral_comp_mul_left (fun x => x * unitExponentialPdf x), hm,
      abs_of_pos (inv_pos.mpr hμ), smul_eq_mul, mul_one, one_div]

/-- Exponential service of rate `μ` preceded by the fixed delay `c`. -/
def delayedExponentialService (μ c : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c) : ServiceDensity :=
  shiftedServiceDensity (exponentialService μ hμ) c hc

theorem delayedExponentialService_pdf (μ c : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c) (x : ℝ) :
    (delayedExponentialService μ c hμ hc).pdf x =
      if c < x then μ * Real.exp (-μ * (x - c)) else 0 := by
  change expPdf μ (x - c) = _
  simp only [expPdf, sub_pos]

theorem delayedExponentialService_mean (μ c : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c) :
    (delayedExponentialService μ c hμ hc).mean = 1 / μ + c := rfl

/-- The Borel law with a given service density. -/
def serviceLaw (S : ServiceDensity) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (S.pdf x)

instance serviceLaw_isProbabilityMeasure (S : ServiceDensity) :
    IsProbabilityMeasure (serviceLaw S) := by
  constructor
  rw [serviceLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal S.integrable (Filter.Eventually.of_forall S.nonneg),
    S.integral_one, ENNReal.ofReal_one]

theorem serviceLaw_exponentialService (μ : ℝ) (hμ : 0 < μ) :
    serviceLaw (exponentialService μ hμ) = expMeasure μ := by
  unfold serviceLaw expMeasure
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (expPdf_eq_unit hμ x)

/-- The law of the delayed service time is the translate of the exponential law. -/
theorem serviceLaw_delayed (μ c : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c) :
    serviceLaw (delayedExponentialService μ c hμ hc) = (expMeasure μ).map (fun s => s + c) := by
  rw [← serviceLaw_exponentialService μ hμ]
  have hm : Measurable (fun x => ENNReal.ofReal ((exponentialService μ hμ).pdf x)) := by
    simp only [exponentialService, funext (expPdf_eq_unit hμ)]
    exact (measurable_const.mul
      (unitExponentialPdf_measurable.comp (measurable_const_mul μ))).ennreal_ofReal
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, serviceLaw, serviceLaw, withDensity_apply _ hA,
    withDensity_apply _ (hA.preimage (by fun_prop)), ← lintegral_indicator hA,
    ← lintegral_indicator (hA.preimage (by fun_prop)),
    ← lintegral_add_right_eq_self _ c]
  refine lintegral_congr fun x => ?_
  by_cases hx : x + c ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (fun s => s + c) ⁻¹' A from hx)]
    change ENNReal.ofReal (expPdf μ (x + c - c)) = ENNReal.ofReal (expPdf μ x)
    rw [add_sub_cancel_right]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ (fun s => s + c) ⁻¹' A from hx)]

/-! ## Codes and rates per packet -/

/-- An `(n, M, t, ε)` code without feedback for the queue with service density `S`,
in the form used by `queueNoFeedbackCapacity`. -/
def HasFifoCode (S : ServiceDensity) (n M : ℕ) (t ε : ℝ) : Prop :=
  ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M),
    Measurable dec ∧
    (∀ m : Fin M, ∀ i : Fin n, 0 ≤ enc m i) ∧
    (∀ m : Fin M, ∀ i j : Fin n, i ≤ j → enc m i ≤ enc m j) ∧
    (∑ m : Fin M, ∫⁻ s : Fin n → ℝ,
        ENNReal.ofReal (lastDeparture n (enc m) s * ∏ i : Fin n, S.pdf (s i))) ≤
      ENNReal.ofReal ((M : ℝ) * t) ∧
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, (∫⁻ s : Fin n → ℝ,
        if dec (lindleyDepartures n (enc m) s) ≠ m
        then ENNReal.ofReal (∏ i : Fin n, S.pdf (s i)) else 0).toReal ≤ ε

/-- The number of messages at `u` nats per packet. -/
def messageCount (u : ℝ) (n : ℕ) : ℕ := Nat.max 1 (Nat.floor (Real.exp ((n : ℝ) * u)))

/-- Achievable numbers of nats per packet at output rate `lam`. -/
def packetRates (S : ServiceDensity) (lam : ℝ) : Set ℝ :=
  {u | 0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    HasFifoCode S n (messageCount u n) ((n : ℝ) / lam) ε}

/-- The operational capacity per unit time is the packet rate times the supremum of the
achievable numbers of nats per packet. -/
theorem queueNoFeedbackCapacity_eq_packetRates (S : ServiceDensity) {lam : ℝ} (hlam : 0 < lam) :
    queueNoFeedbackCapacity S lam = lam * sSup (packetRates S lam) := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hlam.le]
  change sSup _ = _
  congr 1
  ext R
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne', smul_eq_mul]
  have hR (n : ℕ) : ((n : ℝ) / lam) * R = (n : ℝ) * (lam⁻¹ * R) := by ring
  have h0 : 0 ≤ lam⁻¹ * R ↔ 0 ≤ R := mul_nonneg_iff_of_pos_left (inv_pos.mpr hlam)
  change (0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasFifoCode S n
    (Nat.max 1 (Nat.floor (Real.exp (((n : ℝ) / lam) * R)))) ((n : ℝ) / lam) ε) ↔ _
  simp only [packetRates, messageCount, Set.mem_ofPred_eq, hR, h0]

/-! ## Rescaling time -/

theorem lindleyDepartures_smul {n : ℕ} (a s : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    lindleyDepartures n (c • a) (c • s) i = c * lindleyDepartures n a s i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add, mul_max_of_nonneg _ _ hc, mul_zero]
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk, ih (by omega)]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add, mul_max_of_nonneg _ _ hc]

theorem lastDeparture_smul {n : ℕ} (a s : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    lastDeparture n (c • a) (c • s) = c * lastDeparture n a s := by
  unfold lastDeparture
  split_ifs with hn
  · exact lindleyDepartures_smul a s hc _
  · exact (mul_zero c).symm

theorem lintegral_smul_vector {n : ℕ} {c : ℝ} (hc : 0 < c) (F : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ s, F s) = ENNReal.ofReal (c ^ n) * ∫⁻ s, F (c • s) := by
  have h : (∫⁻ s, F (c • s)) = ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ s, F s := by
    have he : (∫⁻ s, F (c • s)) =
        ∫⁻ s, F s ∂(Measure.map (MeasurableEquiv.smul₀ c hc.ne') (volume : Measure (Fin n → ℝ))) :=
      (lintegral_map_equiv F (MeasurableEquiv.smul₀ c hc.ne')).symm
    rw [he]
    change (∫⁻ s, F s ∂(Measure.map (c • ·) (volume : Measure (Fin n → ℝ)))) = _
    rw [Measure.map_addHaar_smul _ hc.ne', lintegral_smul_measure, smul_eq_mul,
      Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hc n))]
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hc n).le, mul_inv_cancel₀ (pow_pos hc n).ne',
    ENNReal.ofReal_one, one_mul]

private theorem prod_pdf_scale {S T : ServiceDensity} {c : ℝ} (hc : 0 < c)
    (hpdf : ∀ x, S.pdf x = c * T.pdf (c * x)) {n : ℕ} (s : Fin n → ℝ) :
    ENNReal.ofReal (c ^ n) * ENNReal.ofReal (∏ i, T.pdf ((c • s) i)) =
      ENNReal.ofReal (∏ i, S.pdf (s i)) := by
  rw [← ENNReal.ofReal_mul (pow_pos hc n).le]
  simp only [hpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Pi.smul_apply, smul_eq_mul]

theorem hasFifoCode_scale {S T : ServiceDensity} {c : ℝ} (hc : 0 < c)
    (hpdf : ∀ x, S.pdf x = c * T.pdf (c * x)) {n M : ℕ} {t ε : ℝ}
    (h : HasFifoCode S n M t ε) : HasFifoCode T n M (c * t) ε := by
  obtain ⟨enc, dec, hdec, hnn, hmono, hdur, herr⟩ := h
  refine ⟨fun m => c • enc m, fun y => dec (c⁻¹ • y), hdec.comp (measurable_const_smul c⁻¹),
    fun m i => mul_nonneg hc.le (hnn m i),
    fun m i j hij => mul_le_mul_of_nonneg_left (hmono m i j hij) hc.le, ?_, ?_⟩
  · have hd (m : Fin M) : (∫⁻ s : Fin n → ℝ,
        ENNReal.ofReal (lastDeparture n (c • enc m) s * ∏ i, T.pdf (s i))) =
        ENNReal.ofReal c * ∫⁻ s : Fin n → ℝ,
          ENNReal.ofReal (lastDeparture n (enc m) s * ∏ i, S.pdf (s i)) := by
      rw [lintegral_smul_vector hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      rw [lastDeparture_smul _ _ hc.le,
        ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => T.nonneg _),
        ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => S.nonneg _),
        ENNReal.ofReal_mul hc.le, ← prod_pdf_scale hc hpdf]
      ring
    simp_rw [hd]
    rw [← Finset.mul_sum, show (M : ℝ) * (c * t) = c * (M * t) by ring, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' le_rfl hdur
  · have he (m : Fin M) : (∫⁻ s : Fin n → ℝ,
        if dec (c⁻¹ • lindleyDepartures n (c • enc m) s) ≠ m
        then ENNReal.ofReal (∏ i, T.pdf (s i)) else 0) =
        ∫⁻ s : Fin n → ℝ, if dec (lindleyDepartures n (enc m) s) ≠ m
          then ENNReal.ofReal (∏ i, S.pdf (s i)) else 0 := by
      rw [lintegral_smul_vector hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      have hl : c⁻¹ • lindleyDepartures n (c • enc m) (c • s) = lindleyDepartures n (enc m) s := by
        funext i
        rw [Pi.smul_apply, lindleyDepartures_smul _ _ hc.le, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']
      rw [hl, ← prod_pdf_scale hc hpdf, mul_ite, mul_zero]
    simp_rw [he]
    exact herr

/-- Measuring time in units of the mean service time does not change the rates per packet. -/
theorem packetRates_exponentialService (μ : ℝ) (hμ : 0 < μ) (lam : ℝ) :
    packetRates (exponentialService μ hμ) lam =
      packetRates unitExponentialService (lam / μ) := by
  have ht (n : ℕ) : (n : ℝ) / (lam / μ) = μ * ((n : ℝ) / lam) := by
    rw [div_div_eq_mul_div]; ring
  have hcode (n M : ℕ) (ε : ℝ) : HasFifoCode (exponentialService μ hμ) n M ((n : ℝ) / lam) ε ↔
      HasFifoCode unitExponentialService n M ((n : ℝ) / (lam / μ)) ε := by
    rw [ht]
    refine ⟨hasFifoCode_scale hμ (expPdf_eq_unit hμ), fun h => ?_⟩
    have h' := hasFifoCode_scale (S := unitExponentialService) (T := exponentialService μ hμ)
      (inv_pos.mpr hμ) (fun x => ?_) h
    · rwa [inv_mul_cancel_left₀ hμ.ne'] at h'
    · change unitExponentialPdf x = μ⁻¹ * expPdf μ (μ⁻¹ * x)
      rw [expPdf_eq_unit hμ, inv_mul_cancel_left₀ hμ.ne', mul_inv_cancel_left₀ hμ.ne']
  simp only [packetRates, hcode]

/-- The operational capacity without feedback of the delayed exponential queue, at packet
rate `r`, in terms of the exponential queue of unit service rate and no delay. -/
theorem queueNoFeedbackCapacity_delayed (μ c r lam : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hr : 0 < r) (hlam : 0 < lam) (hrate : 1 / r = 1 / lam + c) :
    queueNoFeedbackCapacity (delayedExponentialService μ c hμ hc) r =
      r * sSup (packetRates unitExponentialService (lam / μ)) := by
  have h := queueNoFeedbackCapacity_perPacket_shift (delayedExponentialService μ c hμ hc)
    (exponentialService μ hμ) c r lam hc hr hlam
    (fun x => by change expPdf μ (x + c - c) = expPdf μ x; rw [add_sub_cancel_right]) hrate
  rw [queueNoFeedbackCapacity_eq_packetRates (exponentialService μ hμ) hlam,
    mul_div_cancel_left₀ _ hlam.ne', packetRates_exponentialService, div_eq_iff hr.ne'] at h
  rw [h, mul_comm]

end

end InfoTheory.PaperProofs.FifoExponentialDelay
