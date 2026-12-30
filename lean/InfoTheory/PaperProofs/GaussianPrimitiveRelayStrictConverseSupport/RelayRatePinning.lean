import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayInformation

/-! Operational entropy and rate bounds for Gaussian relay pinning. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem condEnt_pullback {Ω Γ O ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Γ} {W : Γ → ι} {Y : Γ → O}
    (hT : Measurable T) (hW : Measurable W) (hY : Measurable Y) :
    condEnt μ (W ∘ T) (Y ∘ T) = condEnt (μ.map T) W Y := by
  let P := post (μ.map T) W Y
  have hP := isPost_post (μ := μ.map T) hW hY
  have hPull : IsPost μ (W ∘ T) (Y ∘ T) P := by
    refine ⟨hP.meas, hP.nonneg, hP.sum_one, ?_⟩
    intro F hF
    have hL : Measurable (fun x : Γ => F (W x) (Y x)) :=
      (measurable_from_prod_countable_right (f := fun p : ι × O => F p.1 p.2) hF).comp (hW.prodMk hY)
    have hR : Measurable (fun x : Γ => ∑ u, ENNReal.ofReal (P u (Y x)) * F u (Y x)) :=
      Finset.measurable_sum _ fun u _ =>
        ((hP.meas u).comp hY).ennreal_ofReal.mul ((hF u).comp hY)
    simp only [Function.comp_apply]
    rw [← lintegral_map hL hT, ← lintegral_map hR hT]
    exact hP.disint F hF
  rw [condEnt_eq_log_of_isPost (hW.comp hT) (hY.comp hT) hPull]
  have hLog : Measurable (fun x : Γ => Real.log (P (W x) (Y x))) := (measurable_eval_finite hP.meas hW hY).log
  simp only [Function.comp_apply]
  rw [← integral_map hT.aemeasurable hLog.aestronglyMeasurable]
  rfl

/-- Finite-label mutual information is preserved by passage to the joint law. -/
theorem mi_pullback {Ω Γ O ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Γ} {W : Γ → ι} {Y : Γ → O}
    (hT : Measurable T) (hW : Measurable W) (hY : Measurable Y) :
    mi μ (W ∘ T) (Y ∘ T) = mi (μ.map T) W Y := by
  unfold mi
  change condEnt μ (W ∘ T) ((fun _ : Γ => ()) ∘ T) - condEnt μ (W ∘ T) (Y ∘ T) = _
  rw [condEnt_pullback hT hW measurable_const, condEnt_pullback hT hW hY]

/-- Swapping the components of an observation preserves finite-label information. -/
theorem mi_swap_observations {Ω O P ι : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [MeasurableSpace P] [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Y : Ω → O} {J : Ω → P}
    (hW : Measurable W) (hY : Measurable Y) (hJ : Measurable J) :
    mi μ W (fun p => (Y p, J p)) = mi μ W (fun p => (J p, Y p)) := by
  have h₁ := condEnt_le_comp (μ := μ) hW (hY.prodMk hJ) (g := Prod.swap) measurable_swap
  have h₂ := condEnt_le_comp (μ := μ) hW (hJ.prodMk hY) (g := Prod.swap) measurable_swap
  have h : condEnt μ W (fun p => (Y p, J p)) = condEnt μ W (fun p => (J p, Y p)) := le_antisymm h₁ h₂
  rw [mi, mi, h]

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private theorem mi_awgn_projection_le [NeZero M] (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S)
    {N : V n × V n → V n} (hN : Measurable N)
    (hLaw : ((gam n 1).prod (gam n 1)).map N = gam n 1) :
    (1 / (n : ℝ)) * mi (codeLaw n M) (fun p => p.1)
      (fun p => Real.sqrt S • c.x p.1 + N p.2) ≤ (1 / 2 : ℝ) * Real.log (1 + S) := by
  let T (p : Fin M × V n × V n) := (p.1, N p.2)
  let Y (p : Fin M × V n) := Real.sqrt S • c.x p.1 + p.2
  have hT : Measurable T := measurable_fst.prodMk (hN.comp measurable_snd)
  have hY : Measurable Y := ((measurable_const (a := Real.sqrt S)).smul
    ((measurable_of_finite c.x).comp measurable_fst)).add measurable_snd
  have hMap : (codeLaw n M).map T = (unif (Fin M)).prod (gam n 1) := by
    change (((unif (Fin M)).prod ((gam n 1).prod (gam n 1))).map (Prod.map id N)) = _
    rw [← Measure.map_prod_map _ _ measurable_id hN, Measure.map_id, hLaw]
  have hMi : mi ((codeLaw n M).map T) Prod.fst Y = mi ((unif (Fin M)).prod (gam n 1)) Prod.fst Y := by
    let FiniteLaw := {ν : Measure (Fin M × V n) // IsFiniteMeasure ν}
    let P : FiniteLaw := ⟨(codeLaw n M).map T, inferInstance⟩
    let Q : FiniteLaw := ⟨(unif (Fin M)).prod (gam n 1), inferInstance⟩
    let F (ν : FiniteLaw) : ℝ :=
      let _ : IsFiniteMeasure (ν : Measure (Fin M × V n)) := ν.property
      mi ν.val Prod.fst Y
    have hPQ : P = Q := Subtype.ext hMap
    have h := congrArg F hPQ
    exact h
  change (1 / (n : ℝ)) * mi (codeLaw n M) (Prod.fst ∘ T) (Y ∘ T) ≤ _
  rw [mi_pullback hT measurable_fst hY, hMi]
  exact awgn_mi_le_capacity hn hS c.x c.hpow

/-- The operational destination observation obeys the vector AWGN capacity bound. -/
theorem destination_mi_le_awgn [NeZero M] (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) :
    (1 / (n : ℝ)) * mi (codeLaw n M) (fun p => p.1) (c.Y S) ≤ (1 / 2 : ℝ) * Real.log (1 + S) :=
  c.mi_awgn_projection_le hn hS measurable_snd (by rw [Measure.map_snd_prod]; simp)

/-- The operational relay observation obeys the vector AWGN capacity bound. -/
theorem relay_mi_le_awgn [NeZero M] (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) :
    (1 / (n : ℝ)) * mi (codeLaw n M) (fun p => p.1) (c.Z S) ≤ (1 / 2 : ℝ) * Real.log (1 + S) :=
  c.mi_awgn_projection_le hn hS measurable_fst (by rw [Measure.map_fst_prod]; simp)

/-- The rate upper bound retaining the conditional entropy of the finite relay index. -/
theorem rateMI_le_relay_entropy [NeZero M] [NeZero K] (hn : 0 < n) (S12 : ℝ)
    {S13 : ℝ} (hS13 : 0 ≤ S13) :
    c.rateMI S12 S13 ≤ (1 / 2 : ℝ) * Real.log (1 + S13) +
      (Real.log (K : ℝ) - condEnt (codeLaw n M) (c.J S12) (fun p => p.1)) / (n : ℝ) := by
  let μ := codeLaw n M
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J S12
  let Y := c.Y S13
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J S12
  have hY : Measurable Y := c.measurable_Y S13
  have hRate : c.rateMI S12 S13 = (1 / (n : ℝ)) *
      (mi μ W Y + condEnt μ J Y - condEnt μ J W) := by
    change (1 / (n : ℝ)) * mi μ W (fun p => (Y p, J p)) = _
    rw [mi_swap_observations hW hY hJ, mi_chain_rule W J Y, cmi_finite_symmetric hW hJ hY]
    unfold cmi
    change (1 / (n : ℝ)) * (mi μ W Y + (condEnt μ J Y - condEnt μ J (fun p => (p.1, c.Y S13 p)))) = _
    rw [c.condEnt_relayIndex_given_destination S12 S13]
    ring
  have hJmax : condEnt μ J Y ≤ Real.log (K : ℝ) := by
    simpa only [Fintype.card_fin] using condEnt_le_log_card (μ := μ) hJ hY
  have hScale : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [hRate]
  have hYmax := c.destination_mi_le_awgn hn hS13
  change (1 / (n : ℝ)) * mi μ W Y ≤ _ at hYmax
  calc
    _ = (1 / (n : ℝ)) * mi μ W Y +
        ((1 / (n : ℝ)) * condEnt μ J Y - condEnt μ J W / (n : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.log (1 + S13) +
        ((1 / (n : ℝ)) * Real.log (K : ℝ) - condEnt μ J W / (n : ℝ)) :=
      add_le_add hYmax (sub_le_sub_right (mul_le_mul_of_nonneg_left hJmax hScale) _)
    _ = _ := by change _ = (1 / 2 : ℝ) * Real.log (1 + S13) +
        (Real.log (K : ℝ) - condEnt μ J W) / (n : ℝ); ring

/-- The operational relay entropy power is bounded below for every near-optimal code. -/
theorem relay_entropyPower_ge_dMin [NeZero M] [NeZero K] (p : RelayParams) (hn : 0 < n) {ε : ℝ}
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13) :
    p.dMin ε ≤ Real.exp (-2 * (condEnt (codeLaw n M) (c.J p.S12) (fun p => p.1) / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLogK : Real.log (K : ℝ) ≤ (n : ℝ) * p.c0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos K)) hK
  have hCap := c.rateMI_le_relay_entropy hn p.S12 p.h13.le
  rw [sub_div] at hCap
  have hb := p.b_eq_c0_add
  rw [Real.log_mul p.a_pos.ne' p.one_add_S13_pos.ne'] at hb
  have hLogRate := div_le_div_of_nonneg_right hLogK hn'.le
  rw [mul_div_cancel_left₀ _ hn'.ne'] at hLogRate
  unfold RelayParams.dMin
  rw [← Real.exp_log p.a_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

private theorem condEnt_attach_unit {Ω O ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ι} {Y : Ω → O}
    (hU : Measurable U) (hY : Measurable Y) :
    condEnt μ U (fun ω => (Y ω, ())) = condEnt μ U Y := by
  exact le_antisymm
    (condEnt_le_comp (g := Prod.fst) hU (hY.prodMk measurable_const) measurable_fst)
    (condEnt_le_comp (g := fun y => (y, ())) hU hY (measurable_id.prodMk measurable_const))

/-- Mutual information is symmetric when both variables have finite alphabets. -/
theorem mi_finite_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} (hW : Measurable W) (hJ : Measurable J) :
    mi μ W J = mi μ J W := by
  have h := cmi_finite_symmetric (μ := μ) hW hJ (measurable_const (a := ()))
  unfold cmi at h
  rw [condEnt_attach_unit hW hJ, condEnt_attach_unit hJ hW] at h
  exact h

/-- The destination mutual information conditional on the relay index is bounded by
the same AWGN capacity as the unconditional destination observation. -/
theorem destination_cmi_le_awgn [NeZero M] [NeZero K] (hn : 0 < n) (S12 : ℝ)
    {S13 : ℝ} (hS13 : 0 ≤ S13) :
    (1 / (n : ℝ)) * cmi (codeLaw n M) (fun p => p.1) (c.Y S13) (c.J S12) ≤
      (1 / 2 : ℝ) * Real.log (1 + S13) := by
  let μ := codeLaw n M
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J S12
  let Y := c.Y S13
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J S12
  have hY : Measurable Y := c.measurable_Y S13
  have hLeft : cmi μ W J Y ≤ mi μ W J := by
    rw [cmi_finite_symmetric hW hJ hY, mi_finite_symmetric hW hJ]
    unfold cmi mi
    change condEnt μ J Y - condEnt μ J (fun p => (p.1, c.Y S13 p)) ≤ _
    rw [c.condEnt_relayIndex_given_destination S12 S13]
    linarith [condEnt_le_comp (μ := μ) (g := fun _ : V n => ()) hJ hY measurable_const]
  have hUnscaled : cmi μ W Y J ≤ mi μ W Y := by
    linarith [mi_chain_rule (μ := μ) W J Y, mi_chain_rule (μ := μ) W Y J,
      mi_swap_observations (μ := μ) hW hY hJ, hLeft]
  exact (mul_le_mul_of_nonneg_left hUnscaled (by positivity)).trans (c.destination_mi_le_awgn hn hS13)

/-- The conditional relay mutual-information upper bound in Lemma 3 for a near-optimal
Gaussian relay code. -/
theorem relay_cmi_le_U0_add [NeZero M] [NeZero K] (p : RelayParams) (hn : 0 < n) {ε : ℝ}
    (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13) :
    (1 / (n : ℝ)) * cmi (codeLaw n M) (fun ω => ω.1) (c.Z p.S12) (c.J p.S12) ≤ p.U0 + ε := by
  let μ := codeLaw n M
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J p.S12
  let Z := c.Z p.S12
  let Y := c.Y p.S13
  have hW : Measurable W := measurable_fst
  have hZ : Measurable Z := c.measurable_Z p.S12
  have hJ : Measurable J := c.measurable_J p.S12
  have hObs : condEnt μ W (fun ω => (Z ω, J ω)) = condEnt μ W Z := by
    exact le_antisymm
      (condEnt_le_comp (g := Prod.fst) hW (hZ.prodMk hJ) measurable_fst)
      (condEnt_le_comp (g := fun z => (z, c.f z)) hW hZ (measurable_id.prodMk c.hf))
  have hMi : mi μ W (fun ω => (Z ω, J ω)) = mi μ W Z := by
    unfold mi
    rw [hObs]
  have hChain := mi_chain_rule (μ := μ) W Z J
  rw [hMi] at hChain
  have hCapZ : (1 / (n : ℝ)) * mi μ W J + (1 / (n : ℝ)) * cmi μ W Z J ≤
      (1 / 2 : ℝ) * Real.log (1 + p.S12) := by
    rw [← mul_add, ← hChain]
    exact c.relay_mi_le_awgn hn p.h12.le
  have hRate : c.rateMI p.S12 p.S13 = (1 / (n : ℝ)) * mi μ W J +
      (1 / (n : ℝ)) * cmi μ W Y J := by
    change (1 / (n : ℝ)) * mi μ W (fun ω => (Y ω, J ω)) = _
    rw [mi_chain_rule W Y J, mul_add]
  rw [hRate] at hNear
  have hCapY := c.destination_cmi_le_awgn hn p.S12 p.h13.le
  change (1 / (n : ℝ)) * cmi μ W Y J ≤ (1 / 2 : ℝ) * Real.log (1 + p.S13) at hCapY
  have hb := p.b_eq_c0_add
  rw [Real.log_mul p.a_pos.ne' p.one_add_S13_pos.ne'] at hb
  have hU0 : p.U0 = (1 / 2 : ℝ) * Real.log (1 + p.S12) - p.c0 - (1 / 2 : ℝ) * Real.log p.a := by
    unfold RelayParams.U0 RelayParams.c0
    rw [Real.log_div p.one_add_S12_pos.ne' (mul_pos p.a_pos p.one_add_S23_pos).ne',
      Real.log_mul p.a_pos.ne' p.one_add_S23_pos.ne']
    ring
  change (1 / (n : ℝ)) * cmi μ W Z J ≤ p.U0 + ε
  linarith

/-- The near-optimal rate lower bound yields a destination information bound in terms
of the actual conditional relay-index entropy. -/
theorem destination_cmi_ge_of_relay_entropy [NeZero M] [NeZero K] (p : RelayParams)
    (hn : 0 < n) {ε : ℝ} (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13) :
    p.b - ε - p.c0 + condEnt (codeLaw n M) (c.J p.S12) (fun ω => ω.1) / (n : ℝ) ≤
      (1 / (n : ℝ)) * cmi (codeLaw n M) (fun ω => ω.1) (c.Y p.S13) (c.J p.S12) := by
  let μ := codeLaw n M
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J p.S12
  let Y := c.Y p.S13
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J p.S12
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLogK : Real.log (K : ℝ) ≤ (n : ℝ) * p.c0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos K)) hK
  have hJmax : condEnt μ J (fun _ => ()) ≤ Real.log (K : ℝ) := by
    simpa only [Fintype.card_fin] using condEnt_le_log_card (μ := μ) hJ measurable_const
  have hJMI : mi μ W J ≤ (n : ℝ) * p.c0 - condEnt μ J W := by
    rw [mi_finite_symmetric hW hJ]
    unfold mi
    linarith
  have hScaled := mul_le_mul_of_nonneg_left hJMI (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hScale : (1 / (n : ℝ)) * ((n : ℝ) * p.c0 - condEnt μ J W) =
      p.c0 - condEnt μ J W / (n : ℝ) := by field_simp [hn'.ne'] <;> ring
  rw [hScale] at hScaled
  change p.b - ε ≤ (1 / (n : ℝ)) * mi μ W (fun ω => (Y ω, J ω)) at hNear
  rw [mi_chain_rule W Y J, mul_add] at hNear
  change p.b - ε - p.c0 + condEnt μ J W / (n : ℝ) ≤ (1 / (n : ℝ)) * cmi μ W Y J
  linarith

/-- The conditional destination information lower bound in Lemma 3, from the remaining
auxiliary-channel bound on the Gaussian coupling supremum. -/
theorem destination_cmi_ge_of_correlation_bound [NeZero M] [NeZero K] (p : RelayParams)
    (hCT : ConditionalGaussianT2) (hn : 0 < n) {ε : ℝ}
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13)
    (hk : c.relayGaussianCorrelationSq p.S12 ≤ p.kMax ε) :
    (1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤
      (1 / (n : ℝ)) * cmi (codeLaw n M) (fun ω => ω.1) (c.Y p.S13) (c.J p.S12) := by
  have hD := (c.relayGaussianCorrelationSq_ge hCT hn p.S12).trans hk
  have hLog := Real.log_le_log (Real.exp_pos _) hD
  have hkpos : 0 < p.kMax ε := (Real.exp_pos _).trans_le hD
  rw [Real.log_exp] at hLog
  rw [Real.log_div hkpos.ne' p.a_pos.ne']
  have hb := p.b_eq_c0_add
  rw [Real.log_mul p.a_pos.ne' p.one_add_S13_pos.ne'] at hb
  linarith [c.destination_cmi_ge_of_relay_entropy p hn hK hNear]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
