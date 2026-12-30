import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalModel
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FanoConverse
import Lean.Util.CollectAxioms

/-! Converse facts stated for the operational helper code. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open InfoTheory (ProbDist log2)
open InfoTheory.Bridge (toMeasure toMeasure_singleton)
open DirtyPaperWiretapCapacity (blockError blockInformationBits blockMutualInformation
  blockMutualInformation_ne_top noisyMessageLaw messageInformation_le_of_noise_order
  blockInformationBits_ge_fano_of_uniform)
open RdpFisherWassersteinLaw (heatNoise)

private theorem messageLaw_eq_uniform (m : ℕ) :
    messageLaw m = toMeasure (ProbDist.uniform (α := Fin (m + 1))) := by
  apply Measure.ext_of_singleton
  intro x
  unfold messageLaw
  rw [uniformOn_univ, toMeasure_singleton]
  change Measure.count {x} / (Fintype.card (Fin (m + 1)) : ℝ≥0∞) =
    ENNReal.ofReal (1 / (Fintype.card (Fin (m + 1)) : ℝ))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  simp

/-- Scaling a standard noise block by `τ` gives coordinate variance `τ²`. -/
theorem map_standardNoise_scale (n : ℕ) (τ : ℝ) :
    (standardNoise n).map (fun z => τ • z) = heatNoise n (τ ^ 2) := by
  have hm : ∀ _ : Fin n, AEMeasurable (fun z : ℝ => τ * z) (gaussianReal 0 1) :=
    fun _ => (measurable_const.mul measurable_id).aemeasurable
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
    (fun z i => τ * z i) = heatNoise n (τ ^ 2)
  rw [Measure.pi_map_pi (X := fun _ : Fin n => ℝ) (Y := fun _ : Fin n => ℝ) hm]
  unfold heatNoise
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply Subtype.ext
  simp [Real.coe_toNNReal _ (sq_nonneg τ)]

namespace Code

variable {n : ℕ} (code : Code n)

/-- The law of the message and the clean channel sum at the given helper gain. -/
def signalLaw (helperGain : ℝ) : Measure (Fin (code.m + 1) × Block n) :=
  code.transmissionLaw.map (fun p => (p.1.1, p.1.2 + helperGain • p.2))

instance (helperGain : ℝ) : IsProbabilityMeasure (code.signalLaw helperGain) := by
  unfold signalLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem messageObservation_eq_noisy (helperGain τ : ℝ) :
    code.messageObservation helperGain τ =
      noisyMessageLaw (code.signalLaw helperGain) (τ ^ 2) := by
  unfold messageObservation noisyMessageLaw signalLaw
  rw [← map_standardNoise_scale, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Eve's zero-noise observation is exactly `Xⁿ + Jⁿ`. -/
theorem noiseless_observation_eq_signal : code.messageObservation 1 0 = code.signalLaw 1 := by
  unfold messageObservation signalLaw
  simp only [zero_smul, add_zero]
  change (code.transmissionLaw.prod (standardNoise n)).map
    ((fun p => (p.1.1, p.1.2 + (1 : ℝ) • p.2)) ∘ Prod.fst) = _
  rw [← Measure.map_map (by fun_prop) measurable_fst]
  change (code.transmissionLaw.prod (standardNoise n)).fst.map _ = _
  rw [Measure.fst_prod]

/-- At zero gain mismatch both receivers observe noisy copies of the same input sum. If
Eve's noise is no larger than Bob's, her message information dominates Bob's for every code. -/
theorem messageInformation_le_leakage_of_degraded {τ : ℝ} (hτ : τ ^ 2 ≤ 1) :
    blockMutualInformation (code.messageObservation 1 1) ≤ code.leakage τ := by
  rw [messageObservation_eq_noisy]
  change blockMutualInformation (noisyMessageLaw (code.signalLaw 1) (1 ^ 2)) ≤
    blockMutualInformation (code.messageObservation 1 τ)
  rw [messageObservation_eq_noisy, one_pow]
  exact messageInformation_le_of_noise_order (code.signalLaw 1) (sq_nonneg τ) hτ

/-- Additional eavesdropper noise can only reduce the leakage of the same code. -/
theorem leakage_le_of_noise_order {τ₁ τ₂ : ℝ} (hτ : τ₁ ^ 2 ≤ τ₂ ^ 2) :
    code.leakage τ₂ ≤ code.leakage τ₁ := by
  change blockMutualInformation (code.messageObservation 1 τ₂) ≤
    blockMutualInformation (code.messageObservation 1 τ₁)
  rw [messageObservation_eq_noisy, messageObservation_eq_noisy]
  exact messageInformation_le_of_noise_order (code.signalLaw 1) (sq_nonneg τ₁) hτ

/-- Fano's bound in nats with the actual finite, uniform message and receiver output. -/
theorem fano (d : ℝ) :
    (1 - (code.error d).toReal) * Real.log ((code.m + 1 : ℕ) : ℝ) ≤
      (blockMutualInformation (code.messageObservation (1 + d) 1)).toReal + Real.log 2 := by
  let bob := code.messageObservation (1 + d) 1
  have hu : bob.fst = toMeasure (ProbDist.uniform (α := Fin (code.m + 1))) := by
    exact (code.messageObservation_fst (1 + d) 1).trans (messageLaw_eq_uniform code.m)
  have hfano := blockInformationBits_ge_fano_of_uniform bob hu code.decode code.measurable_decode
  simp only [log2, blockInformationBits, Fintype.card_fin] at hfano
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := (le_div_iff₀ hlog2).mp hfano
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne', one_mul] at hmul
  change (1 - (code.error d).toReal) * Real.log ((code.m + 1 : ℕ) : ℝ) - Real.log 2 ≤
    (blockMutualInformation bob).toReal at hmul
  exact sub_le_iff_le_add.mp hmul

end Code

/-- The same reliability and power guarantees hold as Eve's noise increases. -/
theorem capacity_mono_eavesdropper_noise (secrecy : Secrecy) (mode : HelperMode)
    (P Q d : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ^ 2 ≤ τ₂ ^ 2) :
    capacity secrecy mode P Q τ₁ d ≤ capacity secrecy mode P Q τ₂ d := by
  apply iSup₂_le
  intro R hR
  apply rate_le_capacity
  refine ⟨hR.1, fun δ hδ => ?_⟩
  filter_upwards [hR.2 δ hδ] with n hcode
  obtain ⟨code, hsize, hpower, hmode, herr, hleak⟩ := hcode
  refine ⟨code, hsize, hpower, hmode, herr, ?_⟩
  have hmono := code.leakage_le_of_noise_order hτ
  cases secrecy
  · exact (show code.leakage τ₂ / (n : ℝ≥0∞) ≤ code.leakage τ₁ / (n : ℝ≥0∞) from by
      gcongr).trans hleak
  · exact hmono.trans hleak

private theorem log_message_count {n m : ℕ} {R : ℝ}
    (hsize : m + 1 = ⌊Real.exp ((n : ℝ) * R)⌋₊) :
    (n : ℝ) * R - Real.log 2 < Real.log ((m + 1 : ℕ) : ℝ) := by
  have h : Real.exp ((n : ℝ) * R) < ((m + 1 : ℕ) : ℝ) + 1 := by
    rw [hsize]
    exact Nat.lt_floor_add_one _
  have hcard : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hlt : Real.exp ((n : ℝ) * R) < 2 * ((m + 1 : ℕ) : ℝ) := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith

/-- A uniform per-letter bound on the message information gap upper-bounds any rate with
vanishing error and weak leakage. The floor in the message count costs at most `ln 2` nats. -/
theorem achievable_rate_le_of_information_gap {mode : HelperMode} {P Q τ d B R : ℝ}
    (hB : 0 ≤ B) (hGap : ∀ (n : ℕ) (code : Code n), code.PowerOK P Q →
      mode.Allows code.helper →
      (blockMutualInformation (code.messageObservation (1 + d) 1)).toReal -
        (code.leakage τ).toReal ≤ (n : ℝ) * B)
    (h : Achievable .weak mode P Q τ d R) : R ≤ B := by
  by_contra! hR
  let gap := R - B
  have hgap : 0 < gap := sub_pos.mpr hR
  have hR1 : 0 < R + 1 := by linarith [h.1]
  let δ : ℝ := gap / (4 * (R + 1))
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have hδhalf : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < 4 * (R + 1) by positivity)).mpr
    dsimp [gap]
    linarith
  have hδmul : δ * (R + 1) = gap / 4 := by
    dsimp [δ]
    field_simp [hR1.ne'] <;> ring
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * Real.log 2 / gap)
  have hcodes := h.2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨n, ⟨hcode, hnN, hn1⟩⟩ :=
    (hcodes.and ((eventually_ge_atTop N).and (eventually_ge_atTop 1))).exists
  obtain ⟨code, hsize, hpower, hmode, herr, hleak⟩ := hcode
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn1
  have hlarge : 8 * Real.log 2 < (n : ℝ) * gap :=
    (div_lt_iff₀ hgap).mp (hN.trans_le (by exact_mod_cast hnN))
  have hlogSize := log_message_count hsize
  have herr' : (code.error d).toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le herr
  have hleak' : (code.leakage τ).toReal ≤ δ * (n : ℝ) := by
    have hle := ENNReal.toReal_le_of_le_ofReal hδ.le hleak
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast] at hle
    exact (div_le_iff₀ hn).mp hle
  have hlogNonneg : 0 ≤ Real.log ((code.m + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ code.m + 1 by omega)
  have hlower : (1 - δ) * ((n : ℝ) * R - Real.log 2) ≤
      (1 - (code.error d).toReal) * Real.log ((code.m + 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogSize.le (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hlogNonneg)
  have hfinite := hGap n code hpower hmode
  have hbound : (1 - δ) * ((n : ℝ) * R - Real.log 2) ≤
      (n : ℝ) * B + δ * (n : ℝ) + Real.log 2 := by
    linarith [code.fano d]
  have hrew : (n : ℝ) * gap ≤ (n : ℝ) * (δ * (R + 1)) + (2 - δ) * Real.log 2 := by
    dsimp [gap]
    nlinarith only [hbound]
  rw [hδmul] at hrew
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm := mul_le_mul_of_nonneg_right (show 2 - δ ≤ 2 by linarith) hlog2.le
  nlinarith only [hrew, hlarge, hterm, hlog2]

/-- A bound on the finite-block information gap gives a bound on weak-secrecy capacity. -/
theorem weak_capacity_le_of_information_gap (mode : HelperMode) {P Q τ d B : ℝ}
    (hB : 0 ≤ B) (hGap : ∀ (n : ℕ) (code : Code n), code.PowerOK P Q →
      mode.Allows code.helper →
      (blockMutualInformation (code.messageObservation (1 + d) 1)).toReal -
        (code.leakage τ).toReal ≤ (n : ℝ) * B) :
    capacity .weak mode P Q τ d ≤ ENNReal.ofReal B := by
  exact iSup₂_le fun _ hR => ENNReal.ofReal_le_ofReal
    (achievable_rate_le_of_information_gap hB hGap hR)

/-- The operational secrecy capacities on the reverse-degraded line are both zero. -/
theorem capacity_zero_degraded (secrecy : Secrecy) (mode : HelperMode) (P Q : ℝ)
    {τ : ℝ} (hτ : τ ^ 2 ≤ 1) : capacity secrecy mode P Q τ 0 = 0 := by
  have hweakCap : capacity .weak mode P Q τ 0 ≤ 0 := by
    rw [← ENNReal.ofReal_zero]
    apply weak_capacity_le_of_information_gap mode le_rfl
    intro n code _ _
    have hMI := ENNReal.toReal_mono
      (blockMutualInformation_ne_top (code.messageObservation 1 τ))
      (code.messageInformation_le_leakage_of_degraded hτ)
    change (blockMutualInformation (code.messageObservation 1 1)).toReal ≤
      (code.leakage τ).toReal at hMI
    rw [add_zero, mul_zero]
    exact sub_nonpos.mpr hMI
  apply le_antisymm _ zero_le
  cases secrecy
  · exact hweakCap
  · exact (strong_capacity_le_weak mode P Q τ 0).trans hweakCap

open Lean in
run_cmd do
  for decl in [``Code.noiseless_observation_eq_signal, ``Code.fano, ``capacity_mono_eavesdropper_noise,
      ``weak_capacity_le_of_information_gap, ``capacity_zero_degraded] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
