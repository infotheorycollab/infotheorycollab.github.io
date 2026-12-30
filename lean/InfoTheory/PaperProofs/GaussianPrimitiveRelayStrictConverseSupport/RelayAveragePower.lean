import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Model

/-! Average-power achievability and same-blocklength expurgation with strict power slack. -/

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Error of a deterministic code on one message at the symmetric, unit-noise benchmark. -/
noncomputable def relayMessageError {n M K : ℕ} (x : Fin M → V n) (f : V n → Fin K)
    (dec : V n × Fin K → Fin M) (i : Fin M) : ℝ :=
  ((gam n 1).prod (gam n 1)).real {z | dec (x i + z.2, f (x i + z.1)) ≠ i}

/-- A deterministic code with an average energy bound over uniformly chosen
messages. The channel law has two independent unit Gaussian noises. -/
structure AveragePowerRelayCode (n M K : ℕ) (P : ℝ) where
  x : Fin M → V n
  f : V n → Fin K
  hf : Measurable f
  dec : V n × Fin K → Fin M
  hdec : Measurable dec
  hEnergy : ∑ i, nsq (x i) ≤ (M : ℝ) * (n : ℝ) * P

/-- The usual average-power achievable-rate predicate at the symmetric benchmark. -/
def AveragePowerRelayAchievable (P R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ (M K : ℕ) (_ : NeZero M) (_ : NeZero K) (c : AveragePowerRelayCode n M K P),
      (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) ∧
      (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 2 : ℝ)) ∧
      (∑ i, relayMessageError c.x c.f c.dec i) / (M : ℝ) ≤ δ

private theorem RelayCode.perr_eq_average_messageError {n M K : ℕ} [NeZero M]
    (c : RelayCode n M K) :
    c.perr 1 1 = (∑ i, relayMessageError c.x c.f c.dec i) / (M : ℝ) := by
  have hErr : MeasurableSet {ω : Fin M × V n × V n | c.dec (c.Y 1 ω, c.J 1 ω) ≠ ω.1} :=
    (measurableSet_eq_fun (c.hdec.comp ((c.measurable_Y 1).prodMk (c.measurable_J 1)))
      measurable_fst).compl
  unfold RelayCode.perr Measure.real codeLaw
  rw [Measure.prod_apply hErr]
  simp only [unif, lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.card_fin,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), div_eq_inv_mul]
  simp [relayMessageError, Measure.real, RelayCode.Y, RelayCode.J, RelayCode.Z]

private theorem retain_power_fraction {n M K : ℕ} {P : ℝ} (c : AveragePowerRelayCode n M K P)
    (hn : 0 < n) :
    (1 - P) * (M : ℝ) ≤ ((univ.filter fun i => nsq (c.x i) ≤ (n : ℝ)).card : ℝ) := by
  let good := univ.filter fun i => nsq (c.x i) ≤ (n : ℝ)
  let bad := univ.filter fun i => ¬ nsq (c.x i) ≤ (n : ℝ)
  have hCards : (good.card : ℝ) + (bad.card : ℝ) = M := by
    exact_mod_cast (show good.card + bad.card = M by
      simpa [good, bad] using card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
        (p := fun i => nsq (c.x i) ≤ (n : ℝ)))
  have hBad : (bad.card : ℝ) * (n : ℝ) ≤ (M : ℝ) * (n : ℝ) * P := calc
    (bad.card : ℝ) * (n : ℝ) = ∑ _ ∈ bad, (n : ℝ) := by simp
    _ ≤ ∑ i ∈ bad, nsq (c.x i) := sum_le_sum fun i hi =>
      (lt_of_not_ge ((mem_filter.mp hi).2)).le
    _ ≤ ∑ i, nsq (c.x i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nsq_nonneg _)
    _ ≤ (M : ℝ) * (n : ℝ) * P := c.hEnergy
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBad' : (bad.card : ℝ) ≤ (M : ℝ) * P :=
    le_of_mul_le_mul_right (hBad.trans_eq (by ring)) hn'
  change (1 - P) * (M : ℝ) ≤ good.card
  nlinarith

/-- Retain the messages whose energy meets the per-codeword constraint.
The total error over the retained messages does not increase. -/
theorem AveragePowerRelayCode.expurgate {n M K : ℕ} [NeZero M] {P : ℝ}
    (c : AveragePowerRelayCode n M K P) (hn : 0 < n) (hP : P < 1) :
    ∃ (m : ℕ) (_ : NeZero m) (d : RelayCode n m K),
      (1 - P) * (M : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) * d.perr 1 1 ≤ ∑ i, relayMessageError c.x c.f c.dec i := by
  classical
  let good := univ.filter fun i => nsq (c.x i) ≤ (n : ℝ)
  have hKeep : (1 - P) * (M : ℝ) ≤ (good.card : ℝ) := retain_power_fraction c hn
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hmpos : 0 < (good.card : ℝ) := (mul_pos (sub_pos.mpr hP) hMpos).trans_le hKeep
  have hm : 0 < good.card := by exact_mod_cast hmpos
  letI : NeZero good.card := ⟨hm.ne'⟩
  let e : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (Fintype.card_coe good)).symm
  let recover (i : Fin M) : Fin good.card := if hi : i ∈ good then e.symm ⟨i, hi⟩ else 0
  let d : RelayCode n good.card K :=
    ⟨fun i => c.x (e i), fun i => (mem_filter.mp (e i).prop).2,
      c.f, c.hf, recover ∘ c.dec, (measurable_of_finite recover).comp c.hdec⟩
  have hRecover (i : Fin good.card) : recover (e i) = i := by
    simp [recover, (e i).prop]
  have hPoint (i : Fin good.card) :
      relayMessageError d.x d.f d.dec i ≤ relayMessageError c.x c.f c.dec (e i) := by
    unfold relayMessageError Measure.real
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro z hz
    by_contra hCorrect
    apply hz
    change recover (c.dec (c.x (e i) + z.2, c.f (c.x (e i) + z.1))) = i
    exact (congrArg recover (not_not.mp hCorrect)).trans (hRecover i)
  refine ⟨good.card, inferInstance, d, hKeep, ?_⟩
  rw [d.perr_eq_average_messageError, mul_div_cancel₀ _ hmpos.ne']
  calc
    ∑ i, relayMessageError d.x d.f d.dec i ≤ ∑ i, relayMessageError c.x c.f c.dec (e i) :=
      sum_le_sum fun i _ => hPoint i
    _ = ∑ i : good, relayMessageError c.x c.f c.dec i := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ i ∈ good, relayMessageError c.x c.f c.dec i := sum_coe_sort _ _
    _ ≤ ∑ i, relayMessageError c.x c.f c.dec i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => measureReal_nonneg

/-- A strict rate loss absorbs the constant retention fraction. The relay
alphabet and blocklength are unchanged. -/
theorem achievable_of_average_power_slack {P R S : ℝ} (hP : P < 1)
    (hR : 0 ≤ R) (hRS : R < S) (hAverage : AveragePowerRelayAchievable P S) :
    Achievable 1 1 (1 / 2) R := by
  let ρ := 1 - P
  have hρ : 0 < ρ := sub_pos.mpr hP
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hGap : 0 < (S - R) * Real.log 2 := mul_pos (sub_pos.mpr hRS) hLog2
  have hLarge : ∀ᶠ n : ℕ in atTop, -Real.log ρ / ((S - R) * Real.log 2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨hR, fun δ hδ => ?_⟩
  filter_upwards [hAverage.2 (ρ * δ) (mul_pos hρ hδ), eventually_gt_atTop 0, hLarge]
    with n hCode hn hLargeN
  obtain ⟨M, K, hM, hK, c, hSize, hRelay, hErr⟩ := hCode
  letI : NeZero M := hM
  obtain ⟨m, hm, d, hKeep, hSum⟩ := c.expurgate hn hP
  letI : NeZero m := hm
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hRate : (2 : ℝ) ^ ((n : ℝ) * R) ≤ ρ * (M : ℝ) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hρ hMpos)).1
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul hρ.ne' hMpos.ne']
    have hOld := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hSize
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hOld
    have hExpand := (div_le_iff₀ hGap).1 hLargeN
    rw [show (n : ℝ) * ((S - R) * Real.log 2) =
      (n : ℝ) * S * Real.log 2 - (n : ℝ) * R * Real.log 2 by ring] at hExpand
    linarith only [hOld, hExpand]
  refine ⟨m, K, hm, hK, d, hRate.trans hKeep, hRelay, ?_⟩
  have hErr' := (div_le_iff₀ hMpos).1 hErr
  have hKept := mul_le_mul_of_nonneg_right hKeep hδ.le
  have hErrFinal : (m : ℝ) * d.perr 1 1 ≤ (m : ℝ) * δ := by
    calc
      (m : ℝ) * d.perr 1 1 ≤ ∑ i, relayMessageError c.x c.f c.dec i := hSum
      _ ≤ ρ * δ * (M : ℝ) := hErr'
      _ = (1 - P) * (M : ℝ) * δ := by dsimp [ρ]; ring
      _ ≤ (m : ℝ) * δ := hKept
  exact le_of_mul_le_mul_left hErrFinal hmpos

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
