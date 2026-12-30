import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.WeightedGaussianCut
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalShift
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ForwardedNoise
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockFano
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ExactCapacityCore

/-! The direct finite-power converse uses no EGN converse hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

private theorem fano_scale {n : ℕ} (hn : 0 < n) {A B : ℝ} (hB : 0 ≤ B) {I : ℝ≥0∞}
    (hF : ENNReal.ofReal (A - Real.log 2) ≤ I)
    (hI : (n : ℝ≥0∞)⁻¹ * I ≤ ENNReal.ofReal (B * Real.log 2)) :
    A ≤ (n : ℝ) * (B * Real.log 2) + 1 := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h : ENNReal.ofReal (A - Real.log 2) ≤ ENNReal.ofReal ((n : ℝ) * (B * Real.log 2)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hi := mul_le_mul_right hI (n : ℝ≥0∞)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _),
      one_mul] at hi
    exact hF.trans hi
  have hh := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB hl))).mp h
  linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 1600000 in
/-- The block bound, in nats per use, for every code and admissible weight. -/
theorem direct_block_bound (hT : ScalarGaussianTransport)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (code : RelayCode n M)
    {a b P R w : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hP : 0 < P) (hR : 0 ≤ R)
    (hw : w ∈ Set.Icc (0 : ℝ) (1 - 1/a^2)) (hp : code.RespectsPowers a P R) :
    let ν := samplingLaw hn hM
    let msg : SamplingSpace n M → Fin M := fun p ↦ p.2.1
    let yn : SamplingSpace n M → (Fin n → ℝ) :=
      fun p ↦ code.destinationOutput a b (msg p) p.2.2.1 p.2.2.2
    let x (p : SamplingSpace n M) := code.source p.2.1 p.1
    let zr (p : SamplingSpace n M) := p.2.2.1 p.1
    let y (p : SamplingSpace n M) := yn p p.1
    let v := code.sampleAuxiliary a b
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    (ENNReal.ofReal w * conditionalMutualInformation ν x y v ≤
      ENNReal.ofReal w * conditionalMutualInformation ν x (fun p ↦ a*x p + zr p) v +
        ENNReal.ofReal (1-w) * conditionalMutualInformation ν v zr x) ∧
    (n : ℝ≥0∞)⁻¹ * mutualInformation ν msg yn ≤
      ENNReal.ofReal (weightedCutRate a (relayStrength b P R) P w * Real.log 2) := by
  intro ν msg yn x zr y v
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r (p : SamplingSpace n M) := code.relayInput a p.2.1 p.2.2.1 p.1
  let z (p : SamplingSpace n M) := p.2.2.2 p.1
  have hx : Measurable x := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦
      show Measurable (fun _ : RelayCode.OutputPair n ↦ code.source m i) from measurable_const))
  have hr : Measurable r := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦ (code.measurable_relayInput a m i).comp measurable_fst))
  have hv : Measurable v := code.measurable_sampleAuxiliary a b
  have hz : Measurable z := measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp
    (measurable_snd.comp measurable_snd)
  have hzr : Measurable zr := measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd)
  have hy : Measurable y := (hx.add (measurable_const.mul hr)).add hz
  have hw' : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (sub_le_self _ (by positivity))⟩
  obtain ⟨hxi,hxp,hri,hrp⟩ := code.sampled_power_bounds hn hM hP.le hR hp
  obtain ⟨hiN,hN⟩ := code.sampled_relay_noise hn hM a
  obtain ⟨hiZ,hZ⟩ := code.sampled_destination_noise hn hM a b
  obtain ⟨_,_,hvY,hiR⟩ := code.sampled_observation_noise_entropy (b := b) hn hM hp
  obtain ⟨hFin,hNoise,hBlock⟩ := direct_information_and_finite (b := b) hn hM code hp hw'
  have hSimple : IndepFun (fun p ↦ (x p,r p)) z ν :=
    hiZ.comp (show Measurable (fun p : ℝ × ℝ × ℝ × RelayAuxiliary n ↦ (p.1,p.2.1)) by fun_prop) measurable_id
  have hFull : IndepFun z (fun p ↦ (x p,zr p,v p)) ν :=
    (hiZ.comp (show Measurable (fun p : ℝ × ℝ × ℝ × RelayAuxiliary n ↦ (p.1,p.2.2)) by fun_prop)
      measurable_id).symm
  have hExt := forwarded_noise_inequality hT ν a ha x zr z v hx hzr hz hv hxi hN
    (hiN.comp measurable_fst measurable_id).symm hZ hFull
  have hx2 : MemLp x 2 ν := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hxi
  have hr2 : MemLp r 2 ν := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hri
  have hz2 : MemLp z 2 ν := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hz.aemeasurable).mp
      (by rw [hZ]; exact (memLp_id_gaussianReal 2).integrable_sq))
  let c (u : RelayAuxiliary n) := -(b * code.relayInputFromAuxiliary u)
  have hc : Measurable c := (measurable_const.mul code.measurable_relayInputFromAuxiliary).neg
  have he (p) : y p + c (v p) = x p + z p := by
    unfold c v
    rw [← code.relay_input_eq_of_auxiliary a b p]
    change x p + b*r p + z p + -(b*r p) = _
    ring
  have hs := information_shift_given ν x v y hx hv hy c hc hvY.1
    ((hx2.add (hr2.const_mul b)).add hz2).integrable_sq
    (by simp_rw [he]; exact (hx2.add hz2).integrable_sq)
  simp_rw [he] at hs
  rw [hs] at hExt
  refine ⟨forwarded_noise_weighted_of_extremal ha hw hExt, ?_⟩
  have hI := weighted_bound_of_nletter_and_extremal ha hw hFin hNoise hBlock hExt
  exact hI.trans (weighted_gaussian_information ν x r zr z hx hr hzr hz hiN hN hSimple hZ
    hb hP hR hw' hxi hxp hri hrp hiR)

/-- Theorem 1(a), without the EGN bound. -/
theorem operational_weighted_converse_direct (hT : ScalarGaussianTransport) :
    OperationalWeightedConverse := by
  intro a b P R w ha hb hP hR hw
  have hw' : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (sub_le_self _ (by positivity))⟩
  have hs : 0 ≤ relayStrength b P R := mul_nonneg hb (Real.sqrt_nonneg _)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hB : 0 ≤ weightedCutRate a (relayStrength b P R) P w :=
    (weighted_rate_nonnegative hs hP.le hw' h0).trans (weighted_gaussian_le_weighted_cut hs hP.le hw' h0)
  apply relay_capacity_le_of_block_converse hB
  intro n M hn hM code hp
  exact fano_scale hn hB (code.gaussian_relay_fano hn hM a b)
    (direct_block_bound hT hn hM code ha hb hP hR hw hp).2

/-- Theorem 1, combining the direct converse and the explicit Gaussian optimization. -/
theorem exact_df_capacity_direct (hDF : GaussianDecodeForwardAchievable)
    (hT : ScalarGaussianTransport) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    let s := relayStrength b P₁ P₂
    let ρ := crossingCorrelation a s
    (∀ μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2),
      relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (weightedCutRate a s P₁ μ) ∧
        egnRate a b P₁ P₂ ≤ weightedCutRate a s P₁ μ) ∧
    (b ^ 2 * P₂ / P₁ ≤ thresholdSq a → ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      relayCapacity a b P₁ P₂ = ENNReal.ofReal (decodeForwardRate a s P₁) ∧
      decodeForwardRate a s P₁ = gaussianRate (a ^ 2 * (1 - ρ ^ 2) * P₁)) := by
  intro s ρ
  have hConverse : OperationalWeightedConverse := operational_weighted_converse_direct hT
  refine ⟨fun μ hμ ↦ ⟨hConverse ha hb hP₁ hP₂ hμ, egn_le_weighted_cut ha hb hP₁ hP₂ hμ⟩, ?_⟩
  exact exact_df_capacity_of_operational_converse hDF hConverse ha hb hP₁ hP₂

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
