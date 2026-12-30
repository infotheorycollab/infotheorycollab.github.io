import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.OperationalModel
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The block variables and time-sharing auxiliary in the direct relay converse. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory

/-- Time index, source message, relay noise block, and destination noise block. -/
abbrev SamplingSpace (n M : ℕ) := Fin n × Fin M × (Fin n → ℝ) × (Fin n → ℝ)

/-- The uniform law on the nonempty block-index or message set. -/
def uniformFin {n : ℕ} (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ ↦ (n : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n))

/-- Uniform time and message with independent standard Gaussian noise blocks. -/
def samplingLaw {n M : ℕ} (hn : 0 < n) (hM : 0 < M) : Measure (SamplingSpace n M) :=
  (uniformFin hn).toMeasure.prod ((uniformFin hM).toMeasure.prod ((awgnNoise n 1).prod (awgnNoise n 1)))

instance {n M : ℕ} (hn : 0 < n) (hM : 0 < M) : IsProbabilityMeasure (samplingLaw hn hM) := by
  unfold samplingLaw
  infer_instance

/-- The sampled time is independent of the message and both complete noise blocks. -/
theorem sampled_time_indep_block {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    IndepFun Prod.fst Prod.snd (samplingLaw hn hM) := by
  unfold samplingLaw
  exact indepFun_prod measurable_id measurable_id

private theorem lintegral_uniformFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ≥0∞) :
    ∫⁻ i, f i ∂(uniformFin hn).toMeasure = (n : ℝ≥0∞)⁻¹ * ∑ i, f i := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp [uniformFin, mul_comm]

/-- Independence survives uniform time sampling when one marginal is common to all times. -/
theorem sampled_indep_of_common_marginal {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Y)
    (x : Fin n → Ω → X) (y : Fin n → Ω → Y) (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i)) (hInd : ∀ i, IndepFun (x i) (y i) μ)
    (hLaw : ∀ i, μ.map (y i) = ν) :
    let μ' := (uniformFin hn).toMeasure.prod μ
    let X' : Fin n × Ω → X := fun p ↦ x p.1 p.2
    let Y' : Fin n × Ω → Y := fun p ↦ y p.1 p.2
    IndepFun X' Y' μ' ∧ μ'.map Y' = ν := by
  intro μ' X' Y'
  have hx' : Measurable X' := measurable_from_prod_countable_right hx
  have hy' : Measurable Y' := measurable_from_prod_countable_right hy
  have hCommon (t : Set Y) (ht : MeasurableSet t) (i : Fin n) : μ ((y i) ⁻¹' t) = ν t := by
    rw [← Measure.map_apply (hy i) ht, hLaw i]
  have hMarg (t : Set Y) (ht : MeasurableSet t) : μ' (Y' ⁻¹' t) = ν t := by
    rw [show μ' = (uniformFin hn).toMeasure.prod μ from rfl, Measure.prod_apply (hy' ht)]
    calc
      _ = ∫⁻ _ : Fin n, ν t ∂(uniformFin hn).toMeasure := lintegral_congr (hCommon t ht)
      _ = _ := by simp
  refine ⟨?_, ?_⟩
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    rw [hMarg t ht, show μ' = (uniformFin hn).toMeasure.prod μ from rfl,
      Measure.prod_apply ((hx' hs).inter (hy' ht)), Measure.prod_apply (hx' hs),
      lintegral_uniformFin hn, lintegral_uniformFin hn]
    have hFiber (i : Fin n) :
        μ (Prod.mk i ⁻¹' (X' ⁻¹' s ∩ Y' ⁻¹' t)) = μ (Prod.mk i ⁻¹' (X' ⁻¹' s)) * ν t := by
      change μ (x i ⁻¹' s ∩ y i ⁻¹' t) = μ (x i ⁻¹' s) * ν t
      rw [(hInd i).measure_inter_preimage_eq_mul s t hs ht, hCommon t ht i]
    simp_rw [hFiber]
    rw [← Finset.sum_mul, mul_assoc]
  · ext t ht
    rw [Measure.map_apply hy' ht, hMarg t ht]

/-- A Gaussian noise coordinate is independent of every function of the remaining coordinates
and an independent sample. The extracted coordinate keeps its standard Gaussian law. -/
theorem awgn_coordinate_indep_of_remaining {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {n : ℕ} (i : Fin (n + 1)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω × (Fin n → ℝ) → X) (hf : Measurable f) :
    let η := μ.prod (awgnNoise (n + 1) 1)
    let x : Ω × (Fin (n + 1) → ℝ) → X := fun p ↦ f (p.1, fun j ↦ p.2 (i.succAbove j))
    let z : Ω × (Fin (n + 1) → ℝ) → ℝ := fun p ↦ p.2 i
    IndepFun x z η ∧ η.map z = gaussianReal 0 1 := by
  intro η x z
  let Q := gaussianReal 0 1
  let W := awgnNoise n 1
  let T : Ω × (Fin (n + 1) → ℝ) → (Ω × (Fin n → ℝ)) × ℝ :=
    fun p ↦ ((p.1, fun j ↦ p.2 (i.succAbove j)), p.2 i)
  have hSplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)
      (awgnNoise (n + 1) 1) (Q.prod W) := by
    simpa [awgnNoise, Q, W] using measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i
  have hT : MeasurePreserving T η ((μ.prod W).prod Q) :=
    (measurePreserving_prodAssoc μ W Q).symm.comp
      ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap.comp hSplit))
  have hInd : IndepFun (fun p : (Ω × (Fin n → ℝ)) × ℝ ↦ f p.1) Prod.snd ((μ.prod W).prod Q) :=
    indepFun_prod hf measurable_id
  refine ⟨?_, ?_⟩
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    have hs' : MeasurableSet ((fun p : (Ω × (Fin n → ℝ)) × ℝ ↦ f p.1) ⁻¹' s) :=
      (hf.comp measurable_fst) hs
    have ht' : MeasurableSet (Prod.snd ⁻¹' t : Set ((Ω × (Fin n → ℝ)) × ℝ)) :=
      measurable_snd ht
    have h := hInd.measure_inter_preimage_eq_mul s t hs ht
    rw [← hT.map_eq, Measure.map_apply hT.measurable (hs'.inter ht'),
      Measure.map_apply hT.measurable hs', Measure.map_apply hT.measurable ht'] at h
    exact h
  · change η.map (Prod.snd ∘ T) = Q
    rw [← Measure.map_map measurable_snd hT.measurable, hT.map_eq, Measure.map_snd_prod,
      measure_univ, one_smul]

/-- Averaging a function of time, message and relay noise under the sampled law. -/
theorem sampling_lintegral_without_destination_noise {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (f : Fin n → Fin M → (Fin n → ℝ) → ℝ≥0∞) (hf : ∀ i m, Measurable (f i m)) :
    (∫⁻ p : SamplingSpace n M, f p.1 p.2.1 p.2.2.1 ∂samplingLaw hn hM) =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, (M : ℝ≥0∞)⁻¹ *
        ∑ m : Fin M, ∫⁻ zr, f i m zr ∂awgnNoise n 1 := by
  let noise := (awgnNoise n 1).prod (awgnNoise n 1)
  have hMeas (i : Fin n) (m : Fin M) :
      Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ f i m p.1) :=
    (hf i m).comp measurable_fst
  have hMeas₂ (i : Fin n) :
      Measurable (fun p : Fin M × (Fin n → ℝ) × (Fin n → ℝ) ↦ f i p.1 p.2.1) :=
    measurable_from_prod_countable_right (hMeas i)
  have hMeas₃ : Measurable (fun p : SamplingSpace n M ↦ f p.1 p.2.1 p.2.2.1) :=
    measurable_from_prod_countable_right hMeas₂
  have hInner (i : Fin n) :
      (∫⁻ p : Fin M × (Fin n → ℝ) × (Fin n → ℝ), f i p.1 p.2.1 ∂(uniformFin hM).toMeasure.prod noise) =
        (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∫⁻ zr, f i m zr ∂awgnNoise n 1 := by
    rw [lintegral_prod _ (hMeas₂ i).aemeasurable, lintegral_uniformFin hM]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    unfold noise
    rw [lintegral_prod _ (hMeas i m).aemeasurable]
    simp
  unfold samplingLaw
  rw [lintegral_prod _ hMeas₃.aemeasurable, lintegral_uniformFin hn]
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ hInner i)

/-- The two noisy block histories of the auxiliary at each time index.
The first history is padded with zero at and after that index. The second
is padded with zero up to and including that index. The index recovers
exactly which coordinates are actual observations. -/
abbrev RelayAuxiliary (n : ℕ) := Fin n × (Fin n → ℝ) × (Fin n → ℝ)

namespace RelayCode

variable {n M : ℕ}

theorem measurable_relayOutput (code : RelayCode n M) (a : ℝ) (m : Fin M) (i : Fin n) :
    Measurable (fun zr : Fin n → ℝ ↦ code.relayOutput a m zr i) := by
  unfold relayOutput
  exact measurable_const.add (measurable_pi_apply i)

theorem measurable_relayInput (code : RelayCode n M) (a : ℝ) (m : Fin M) (i : Fin n) :
    Measurable (fun zr : Fin n → ℝ ↦ code.relayInput a m zr i) := by
  unfold relayInput
  exact (code.measurable_relay i).comp (measurable_pi_iff.mpr (fun j ↦
    code.measurable_relayOutput a m ⟨j.val, j.isLt.trans i.isLt⟩))

theorem measurable_destinationOutput (code : RelayCode n M) (a b : ℝ) (m : Fin M) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ code.destinationOutput a b m p.1 p.2 i) := by
  unfold destinationOutput
  exact (measurable_const.add (measurable_const.mul ((code.measurable_relayInput a m i).comp
    measurable_fst))).add ((measurable_pi_apply i).comp measurable_snd)

def sampleAuxiliary (code : RelayCode n M) (a b : ℝ)
    (p : SamplingSpace n M) : RelayAuxiliary n :=
  (p.1,
    fun j ↦ if j < p.1 then code.relayOutput a p.2.1 p.2.2.1 j else 0,
    fun j ↦ if p.1 < j then code.destinationOutput a b p.2.1 p.2.2.1 p.2.2.2 j else 0)

theorem measurable_sampleAuxiliary (code : RelayCode n M) (a b : ℝ) :
    Measurable (code.sampleAuxiliary a b) := by
  apply measurable_from_prod_countable_right
  intro i
  apply measurable_from_prod_countable_right
  intro m
  unfold sampleAuxiliary
  apply measurable_const.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    by_cases h : j < i
    · simp only [h, ite_true]
      exact (code.measurable_relayOutput a m j).comp measurable_fst
    · simp only [h, ite_false]
      exact measurable_const
  · apply measurable_pi_iff.mpr
    intro j
    by_cases h : i < j
    · simp only [h, ite_true]
      exact code.measurable_destinationOutput a b m j
    · simp only [h, ite_false]
      exact measurable_const

/-- Reading the relay's strictly causal input from the time-sharing auxiliary. -/
def relayInputFromAuxiliary (code : RelayCode n M) (v : RelayAuxiliary n) : ℝ :=
  code.relay v.1 (fun j ↦ v.2.1 ⟨j.val, j.isLt.trans v.1.isLt⟩)

theorem measurable_relayInputFromAuxiliary (code : RelayCode n M) :
    Measurable code.relayInputFromAuxiliary := by
  apply measurable_from_prod_countable_right
  intro i
  exact (code.measurable_relay i).comp (measurable_pi_iff.mpr (fun j ↦
    (measurable_pi_apply (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n)).comp measurable_fst))

theorem relay_input_eq_of_auxiliary (code : RelayCode n M) (a b : ℝ) (p : SamplingSpace n M) :
    code.relayInput a p.2.1 p.2.2.1 p.1 = code.relayInputFromAuxiliary (code.sampleAuxiliary a b p) := by
  unfold relayInput relayInputFromAuxiliary sampleAuxiliary
  congr 1
  funext j
  have hj : (⟨j.val, j.isLt.trans p.1.isLt⟩ : Fin n) < p.1 := j.isLt
  simp only [hj, ite_true]

theorem sampled_source_energy (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M) :
    (∫⁻ p : SamplingSpace n M, ENNReal.ofReal (code.source p.2.1 p.1 ^ 2) ∂samplingLaw hn hM) =
      (n : ℝ≥0∞)⁻¹ * code.sourceEnergy := by
  rw [sampling_lintegral_without_destination_noise hn hM
    (fun i m _ ↦ ENNReal.ofReal (code.source m i ^ 2)) (fun _ _ ↦ measurable_const)]
  simp only [lintegral_const, measure_univ, mul_one, sourceEnergy]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]

theorem sampled_relay_energy (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M) (a : ℝ) :
    (∫⁻ p : SamplingSpace n M,
        ENNReal.ofReal (code.relayInput a p.2.1 p.2.2.1 p.1 ^ 2) ∂samplingLaw hn hM) =
      (n : ℝ≥0∞)⁻¹ * code.relayEnergy a := by
  rw [sampling_lintegral_without_destination_noise hn hM
    (fun i m zr ↦ ENNReal.ofReal (code.relayInput a m zr i ^ 2))
    (fun i m ↦ ((code.measurable_relayInput a m i).pow_const 2).ennreal_ofReal)]
  unfold relayEnergy
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  rw [lintegral_finsetSum _ (fun i _ ↦ ((code.measurable_relayInput a m i).pow_const 2).ennreal_ofReal)]

/-- Both single-letter power bounds follow from the original average-power code constraints. -/
theorem sampled_power_bounds (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M)
    {a P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hPow : code.RespectsPowers a P₁ P₂) :
    let ν := samplingLaw hn hM
    let x : SamplingSpace n M → ℝ := fun p ↦ code.source p.2.1 p.1
    let xr : SamplingSpace n M → ℝ := fun p ↦ code.relayInput a p.2.1 p.2.2.1 p.1
    Integrable (fun p ↦ (x p) ^ 2) ν ∧ (∫ p, (x p) ^ 2 ∂ν) ≤ P₁ ∧
      Integrable (fun p ↦ (xr p) ^ 2) ν ∧ (∫ p, (xr p) ^ 2 ∂ν) ≤ P₂ := by
  intro ν x xr
  have hx : Measurable x := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦
      show Measurable (fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ code.source m i) from measurable_const))
  have hxr : Measurable xr := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦ (code.measurable_relayInput a m i).comp measurable_fst))
  have hScale (P : ℝ) : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((n : ℝ) * P) = ENNReal.ofReal P := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _), one_mul]
  have hSource : (∫⁻ p, ENNReal.ofReal ((x p) ^ 2) ∂ν) ≤ ENNReal.ofReal P₁ := by
    refine (code.sampled_source_energy hn hM).le.trans ?_
    exact (mul_le_mul_right hPow.1 _).trans_eq (hScale P₁)
  have hRelay : (∫⁻ p, ENNReal.ofReal ((xr p) ^ 2) ∂ν) ≤ ENNReal.ofReal P₂ := by
    refine (code.sampled_relay_energy hn hM a).le.trans ?_
    exact (mul_le_mul_right hPow.2 _).trans_eq (hScale P₂)
  have convertBound {f : SamplingSpace n M → ℝ} {P : ℝ} (hf : Measurable f) (hP : 0 ≤ P)
      (hBound : (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂ν) ≤ ENNReal.ofReal P) :
      Integrable (fun p ↦ f p ^ 2) ν ∧ (∫ p, f p ^ 2 ∂ν) ≤ P := by
    have hSq := (hf.pow_const 2).aestronglyMeasurable (μ := ν)
    have hNonneg : 0 ≤ᵐ[ν] fun p ↦ f p ^ 2 := ae_of_all _ (fun _ ↦ sq_nonneg _)
    refine ⟨⟨hSq, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal hNonneg]
      exact hBound.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hNonneg hSq]
      exact ENNReal.toReal_le_of_le_ofReal hP hBound
  obtain ⟨hXi, hXp⟩ := convertBound hx hP₁ hSource
  obtain ⟨hXri, hXrp⟩ := convertBound hxr hP₂ hRelay
  exact ⟨hXi, hXp, hXri, hXrp⟩

end RelayCode

/-- The information inequality in Proposition 1, in additive form. -/
def DirectNLetterInformationBound : Prop :=
  ∀ {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (code : RelayCode n M) {a b P₁ P₂ μ : ℝ},
    code.RespectsPowers a P₁ P₂ → μ ∈ Set.Icc (0 : ℝ) 1 →
      let ν := samplingLaw hn hM
      let msg : SamplingSpace n M → Fin M := fun p ↦ p.2.1
      let x : SamplingSpace n M → ℝ := fun p ↦ code.source (msg p) p.1
      let xr : SamplingSpace n M → ℝ := fun p ↦ code.relayInput a (msg p) p.2.2.1 p.1
      let zr : SamplingSpace n M → ℝ := fun p ↦ p.2.2.1 p.1
      let yr : SamplingSpace n M → ℝ := fun p ↦ code.relayOutput a (msg p) p.2.2.1 p.1
      let yn : SamplingSpace n M → (Fin n → ℝ) :=
        fun p ↦ code.destinationOutput a b (msg p) p.2.2.1 p.2.2.2
      let y : SamplingSpace n M → ℝ := fun p ↦ yn p p.1
      let v := code.sampleAuxiliary a b
      letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (n : ℝ≥0∞)⁻¹ * mutualInformation ν msg yn +
        ENNReal.ofReal μ * conditionalMutualInformation ν x yr v +
        ENNReal.ofReal (1 - μ) * conditionalMutualInformation ν v zr x ≤
      ENNReal.ofReal (1 - μ) * mutualInformation ν (fun p ↦ (x p, xr p)) y +
        ENNReal.ofReal μ * conditionalMutualInformation ν x yr xr +
        ENNReal.ofReal μ * conditionalMutualInformation ν x y v

/-- Telescoping the mixed past-relay and future-destination history. -/
theorem mixed_history_entropy_telescope {n : ℕ} (history destination relay : ℕ → ℝ)
    (hStep : ∀ i ∈ Finset.range n, history i - history (i + 1) = destination i - relay i) :
    history 0 - history n = ∑ i ∈ Finset.range n, (destination i - relay i) := by
  rw [← Finset.sum_range_sub' history n]
  exact Finset.sum_congr rfl hStep

/-- The chain-rule identities and time-sharing bounds give the printed weighted expression. -/
theorem lagrangian_from_entropy_decomposition {n : ℕ} (hn : 0 < n) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    {message destinationBlock relayBlock relayTail entropyZ entropyZr
      destination relayGivenInput destinationGivenAux relayGivenAux relayGivenSourceAux : ℝ}
    (hMessage : message = destinationBlock + relayTail - (n : ℝ) * (entropyZ + entropyZr))
    (hDestination : destinationBlock / n ≤ destination)
    (hRelay : relayBlock / n ≤ relayGivenInput)
    (hMixed : (destinationBlock - relayBlock) / n = destinationGivenAux - relayGivenAux)
    (hTail : relayTail / n ≤ relayGivenSourceAux) :
    message / n ≤ (1 - μ) * (destination - entropyZ) + μ * (relayGivenInput - entropyZr) +
      μ * ((destinationGivenAux - entropyZ) - (relayGivenAux - relayGivenSourceAux)) -
        (1 - μ) * (entropyZr - relayGivenSourceAux) := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hDivide : message / n = destinationBlock / n + relayTail / n - (entropyZ + entropyZr) := by
    rw [hMessage, sub_div, add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn₀]
  rw [sub_div] at hMixed
  nlinarith only [hDivide, hTail, mul_le_mul_of_nonneg_left hDestination (sub_nonneg.mpr hμ.2),
    mul_le_mul_of_nonneg_left hRelay hμ.1, congrArg (μ * ·) hMixed]

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
