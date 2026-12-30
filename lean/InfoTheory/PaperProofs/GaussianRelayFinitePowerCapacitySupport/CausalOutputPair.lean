import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport

/-! The joint relay and destination outputs as a causal Gaussian transformation. -/

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory InfoTheory.Bridge

namespace RelayCode

variable {n M : ℕ}

abbrev OutputPair (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The relay channel has a source-only drift at the relay. -/
def relayDrift (code : RelayCode n M) (a : ℝ) (m : Fin M) (i : Fin n) (_ : OutputPair n) : ℝ :=
  a * code.source m i

/-- The destination drift uses only the past relay coordinates of the output pair. -/
def destinationDrift (code : RelayCode n M) (b : ℝ) (m : Fin M) (i : Fin n) (y : OutputPair n) : ℝ :=
  code.source m i + b * code.relay i (fun j ↦ y.1 ⟨j.val, j.isLt.trans i.isLt⟩)

/-- The two output blocks in the normalized relay channel. -/
def outputs (code : RelayCode n M) (a b : ℝ) (m : Fin M) (z : OutputPair n) : OutputPair n :=
  (code.relayOutput a m z.1, code.destinationOutput a b m z.1 z.2)

theorem relayDrift_causal (code : RelayCode n M) (a : ℝ) (m : Fin M) :
    IsStrictlyCausal2 (code.relayDrift a m) := by
  intro i y y' _
  rfl

theorem destinationDrift_causal (code : RelayCode n M) (b : ℝ) (m : Fin M) :
    IsStrictlyCausal2 (code.destinationDrift b m) := by
  intro i y y' h
  have hHistory : (fun j : Fin i.val ↦ y.1 ⟨j.val, j.isLt.trans i.isLt⟩) =
      fun j : Fin i.val ↦ y'.1 ⟨j.val, j.isLt.trans i.isLt⟩ :=
    funext fun j ↦ (h ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt).1
  simp only [destinationDrift, hHistory]

theorem relayDrift_measurable (code : RelayCode n M) (a : ℝ) (m : Fin M) (i : Fin n) :
    Measurable (code.relayDrift a m i) := measurable_const

theorem destinationDrift_measurable (code : RelayCode n M) (b : ℝ) (m : Fin M) (i : Fin n) :
    Measurable (code.destinationDrift b m i) := by
  unfold destinationDrift
  exact measurable_const.add (measurable_const.mul ((code.measurable_relay i).comp
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n)).comp
      measurable_fst)))

theorem outputs_eq_causal (code : RelayCode n M) (a b : ℝ) (m : Fin M) :
    code.outputs a b m = causalOutput2 (code.relayDrift a m) (code.destinationDrift b m) := by
  funext z
  apply causalOutput2_unique (code.relayDrift_causal a m) (code.destinationDrift_causal b m) z
    (code.outputs a b m z)
  intro i
  exact ⟨rfl, rfl⟩

theorem outputs_measurable (code : RelayCode n M) (a b : ℝ) (m : Fin M) :
    Measurable (code.outputs a b m) := by
  rw [code.outputs_eq_causal a b m]
  exact measurable_causalOutput2 (code.relayDrift_measurable a m) (code.destinationDrift_measurable b m)

/-- The output law conditional on the given message. -/
def outputsLaw (code : RelayCode n M) (a b : ℝ) (m : Fin M) : Measure (OutputPair n) :=
  ((awgnNoise n 1).prod (awgnNoise n 1)).map (code.outputs a b m)

instance (code : RelayCode n M) (a b : ℝ) (m : Fin M) : IsProbabilityMeasure (code.outputsLaw a b m) :=
  (Measure.isProbabilityMeasure_map_iff (code.outputs_measurable a b m).aemeasurable).mpr inferInstance

private theorem gaussianNoisePair_entropy (n : ℕ) :
    let Q := (awgnNoise n 1).prod (awgnNoise n 1)
    let V := (volume : Measure (Fin n → ℝ)).prod volume
    Q ≪ V ∧ Integrable (llr Q V) Q ∧
      RdpFisherWassersteinLaw.entropyRelativeTo Q V = (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
  intro Q V
  let g : (Fin n → ℝ) → ℝ := (RdpFisherWassersteinLaw.standardGaussianDensity n).pdf
  let f : OutputPair n → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)
  have hg : Measurable (fun z ↦ ENNReal.ofReal (g z)) := by
    apply ENNReal.measurable_ofReal.comp
    change Measurable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPdf1D 1 (z i))
    exact Finset.measurable_prod _ fun i _ ↦ by unfold gaussianPdf1D; fun_prop
  have hgPos (z : Fin n → ℝ) : 0 < g z := by
    change 0 < ∏ i : Fin n, gaussianPdf1D 1 (z i)
    exact Finset.prod_pos fun i _ ↦ gaussianPdf1D_pos zero_lt_one (z i)
  have hf : Measurable f := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hRef : Q = V.withDensity f := by
    have hBlock : awgnNoise n 1 = volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) :=
      awgnNoise_eq_withDensity_gaussianPdf1D zero_lt_one
    have : SigmaFinite (volume.withDensity (fun z ↦ ENNReal.ofReal (g z))) := by
      rw [← hBlock]
      infer_instance
    dsimp only [Q, V]
    rw [hBlock]
    exact prod_withDensity_eq volume volume hg hg
  have hAC : Q ≪ V := hRef ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hAC, ?_⟩
  let q (p : OutputPair n) := ∑ i : Fin n, (p.1 i ^ 2 + p.2 i ^ 2)
  let k : ℝ := (n : ℝ) * Real.log (2 * Real.pi)
  have hLlr : llr Q V =ᵐ[Q] fun p ↦ -k - q p / 2 := by
    rw [hRef]
    filter_upwards [withDensity_absolutelyContinuous V f
      (RdpFisherWassersteinLaw.llr_withDensity V hf)] with p hp
    rw [hp]
    change Real.log (ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hgPos p.1).le,
      ENNReal.toReal_ofReal (hgPos p.2).le, Real.log_mul (hgPos p.1).ne' (hgPos p.2).ne']
    dsimp only [g, k, q]
    rw [RdpFisherWassersteinLaw.log_standardGaussianDensity,
      RdpFisherWassersteinLaw.log_standardGaussianDensity]
    simp only [RdpFisherWassersteinLaw.squaredError, Pi.zero_apply, sub_zero, Finset.sum_add_distrib]
    ring
  have hFirst (i : Fin n) : Integrable (fun p : OutputPair n ↦ p.1 i ^ 2) Q :=
    (integrable_sq_coord_awgnNoise 1 i).comp_fst (awgnNoise n 1)
  have hSecond (i : Fin n) : Integrable (fun p : OutputPair n ↦ p.2 i ^ 2) Q :=
    (integrable_sq_coord_awgnNoise 1 i).comp_snd (awgnNoise n 1)
  have hInt : Integrable q Q := integrable_finsetSum _ fun i _ ↦ (hFirst i).add (hSecond i)
  refine ⟨((integrable_const _).sub (hInt.div_const _)).congr hLlr.symm, ?_⟩
  have hQ : ∫ p, q p ∂Q = (n : ℝ) * 2 := by
    unfold q
    rw [integral_finsetSum Finset.univ (f := fun i (p : OutputPair n) ↦ p.1 i ^ 2 + p.2 i ^ 2)
      (fun i _ ↦ (hFirst i).add (hSecond i))]
    have hIntCoord (i : Fin n) : ∫ p : OutputPair n, (p.1 i ^ 2 + p.2 i ^ 2) ∂Q = 2 := by
      rw [integral_add (hFirst i) (hSecond i), integral_prod _ (hFirst i), integral_prod _ (hSecond i)]
      norm_num [Q, integral_sq_coord_awgnNoise (show (0 : ℝ) ≤ 1 by norm_num) i]
    simp_rw [hIntCoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [RdpFisherWassersteinLaw.entropyRelativeTo, integral_congr_ae hLlr,
    integral_sub (integrable_const _) (hInt.div_const _), integral_const, integral_div, hQ]
  simp [k]
  ring

/-- Conditional on each message, the causal triangular map preserves the exact
differential entropy of both independent Gaussian noise blocks. -/
theorem outputsLaw_entropy (code : RelayCode n M) (a b : ℝ) (m : Fin M) :
    let V := (volume : Measure (Fin n → ℝ)).prod volume
    Integrable (llr (code.outputsLaw a b m) V) (code.outputsLaw a b m) ∧
      RdpFisherWassersteinLaw.entropyRelativeTo (code.outputsLaw a b m) V =
        (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
  intro V
  let e := causalEquiv2 (code.relayDrift_causal a m) (code.destinationDrift_causal b m)
    (code.relayDrift_measurable a m) (code.destinationDrift_measurable b m)
  obtain ⟨hAC, hInt, hEntropy⟩ := gaussianNoisePair_entropy n
  have he : V.map e = (1 : ℝ≥0∞) • V := by
    rw [one_smul]
    exact (measurePreserving_causalOutput2_volume (code.relayDrift_causal a m)
      (code.destinationDrift_causal b m) (code.relayDrift_measurable a m)
      (code.destinationDrift_measurable b m)).map_eq
  have h := RdpFisherWassersteinLaw.entropyRelativeTo_map_scale
    ((awgnNoise n 1).prod (awgnNoise n 1)) V V e hAC 1 one_ne_zero ENNReal.one_ne_top he hInt
  have heFun : (e : OutputPair n → OutputPair n) =
      causalOutput2 (code.relayDrift a m) (code.destinationDrift b m) := rfl
  rw [heFun] at h
  change RdpFisherWassersteinLaw.entropyRelativeTo ((awgnNoise n 1).prod (awgnNoise n 1)) V = _ at hEntropy
  unfold outputsLaw
  rw [code.outputs_eq_causal a b m]
  simpa only [hEntropy, ENNReal.toReal_one, Real.log_one, sub_zero] using h

/-- The standard block Gaussian reference has the indicated positive density relative to the
actual output law conditional on the message. -/
theorem outputsLaw_reverseGaussianDensity (code : RelayCode n M) (a b : ℝ) (m : Fin M) :
    (awgnNoise n 1).prod (awgnNoise n 1) = (code.outputsLaw a b m).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp
        (-causalBlockLLR2 1 1 1 1 (code.relayDrift a m) (code.destinationDrift b m) y))) := by
  unfold outputsLaw
  rw [code.outputs_eq_causal a b m]
  exact awgnNoise2_eq_withDensity_causalBlockLLR2
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (code.relayDrift_causal a m) (code.destinationDrift_causal b m)
    (code.relayDrift_measurable a m) (code.destinationDrift_measurable b m)

/-- For finite input energies the conditional output KL to the independent Gaussian
reference is finite. -/
theorem outputsLaw_kl_finite (code : RelayCode n M) (a b : ℝ) (m : Fin M)
    (hRelay : (∫⁻ z, ENNReal.ofReal
      (∑ i : Fin n, (code.relayDrift a m i (code.outputs a b m z)) ^ 2)
      ∂((awgnNoise n 1).prod (awgnNoise n 1))) < ⊤)
    (hDest : (∫⁻ z, ENNReal.ofReal
      (∑ i : Fin n, (code.destinationDrift b m i (code.outputs a b m z)) ^ 2)
      ∂((awgnNoise n 1).prod (awgnNoise n 1))) < ⊤) :
    klDiv (code.outputsLaw a b m) ((awgnNoise n 1).prod (awgnNoise n 1)) ≠ ⊤ := by
  let L := causalBlockLLR2 1 1 1 1 (code.relayDrift a m) (code.destinationDrift b m)
  let P := code.outputsLaw a b m
  let Q := (awgnNoise n 1).prod (awgnNoise n 1)
  let f : OutputPair n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-L y))
  have hRef : Q = P.withDensity f := code.outputsLaw_reverseGaussianDensity a b m
  have hL : Measurable L := measurable_causalBlockLLR2 1 1 1 1
    (code.relayDrift_measurable a m) (code.destinationDrift_measurable b m)
  have hf : Measurable f := hL.neg.exp.ennreal_ofReal
  have hPQ : P ≪ Q := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hzero
    rw [hRef, withDensity_apply _ hS, lintegral_eq_zero_iff hf] at hzero
    have hfalse : ∀ᵐ y ∂P.restrict S, False :=
      hzero.mono fun y hy ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos (-L y))).ne' hy
    simpa [ae_iff] using (ae_restrict_iff' hS).mp hfalse
  have hReverse : llr Q P =ᵐ[P] -L := by
    rw [hRef]
    filter_upwards [RdpFisherWassersteinLaw.llr_withDensity P hf] with y hy
    rw [hy, Pi.neg_apply]
    change Real.log (ENNReal.ofReal (Real.exp (-L y))).toReal = -L y
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hLlr : llr P Q =ᵐ[P] L := by
    filter_upwards [neg_llr hPQ, hReverse] with y hy hRev
    exact neg_injective (hy.trans hRev)
  rw [code.outputs_eq_causal a b m] at hRelay hDest
  have hInt := (integrable_and_integral_causalBlockLLR2
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (code.relayDrift_causal a m) (code.destinationDrift_causal b m)
    (code.relayDrift_measurable a m) (code.destinationDrift_measurable b m) hRelay hDest).1
  have hInt' : Integrable L P := by
    dsimp only [P, outputsLaw]
    rw [code.outputs_eq_causal a b m]
    exact hInt
  exact klDiv_ne_top hPQ (hInt'.congr hLlr.symm)

/-- The average relay power bound gives a finite input second moment for each
message and each coordinate. -/
theorem relayInput_square_integrable (code : RelayCode n M) {a P₁ P₂ : ℝ}
    (hPow : code.RespectsPowers a P₁ P₂) (m : Fin M) (i : Fin n) :
    Integrable (fun zr ↦ (code.relayInput a m zr i) ^ 2) (awgnNoise n 1) := by
  let W := awgnNoise n 1
  let E (k : Fin M) := ∫⁻ zr, ENNReal.ofReal (∑ i : Fin n, (code.relayInput a k zr i) ^ 2) ∂W
  have hE : E m < ⊤ := by
    have hBound : (M : ℝ≥0∞)⁻¹ * ∑ k, E k < ⊤ := hPow.2.trans_lt ENNReal.ofReal_lt_top
    have hSum : (∑ k, E k) < ⊤ := by
      by_contra! hTop
      rw [top_unique hTop, ENNReal.mul_top (by simp)] at hBound
      exact (lt_irrefl _) hBound
    exact (Finset.single_le_sum (f := E) (fun _ _ ↦ zero_le) (Finset.mem_univ m)).trans_lt hSum
  exact integrable_sq_of_lintegral_sum_sq_lt_top (code.measurable_relayInput a m) hE i

/-- An average relay power constraint suffices for finiteness for each message,
since every message has positive probability. -/
theorem outputsLaw_kl_finite_of_power (code : RelayCode n M) (a b : ℝ) (m : Fin M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    klDiv (code.outputsLaw a b m) ((awgnNoise n 1).prod (awgnNoise n 1)) ≠ ⊤ := by
  let W := awgnNoise n 1
  refine code.outputsLaw_kl_finite a b m ?_ ?_
  · change (∫⁻ _ : OutputPair n, ENNReal.ofReal (∑ i : Fin n, (a * code.source m i) ^ 2)
        ∂(W.prod W)) < ⊤
    simpa only [lintegral_const, measure_univ, mul_one] using ENNReal.ofReal_lt_top
  · change (∫⁻ z : OutputPair n, ENNReal.ofReal
        (∑ i : Fin n, (code.source m i + b * code.relayInput a m z.1 i) ^ 2) ∂(W.prod W)) < ⊤
    have hSqTerm (i : Fin n) : Integrable (fun z : OutputPair n ↦
          (code.source m i + b * code.relayInput a m z.1 i) ^ 2) (W.prod W) := by
      have hUpper : Integrable (fun z : OutputPair n ↦
          2 * code.source m i ^ 2 + (2 * b ^ 2) * (code.relayInput a m z.1 i) ^ 2) (W.prod W) :=
        (integrable_const _).add (((code.relayInput_square_integrable hPow m i).comp_fst W).const_mul _)
      refine hUpper.mono' (((measurable_const.add (measurable_const.mul
        ((code.measurable_relayInput a m i).comp measurable_fst))).pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (code.source m i - b * code.relayInput a m z.1 i)]
    have hInt := integrable_finsetSum Finset.univ (fun i _ ↦ hSqTerm i)
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hInt.hasFiniteIntegral

/-- Every relay and destination output coordinate has a finite second moment
under the actual channel law conditional on the message. -/
theorem outputsLaw_coordinate_squares_integrable (code : RelayCode n M) (a b : ℝ) (m : Fin M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) (i : Fin n) :
    Integrable (fun y : OutputPair n ↦ (y.1 i) ^ 2) (code.outputsLaw a b m) ∧
      Integrable (fun y : OutputPair n ↦ (y.2 i) ^ 2) (code.outputsLaw a b m) := by
  let W := awgnNoise n 1
  have hZr : MemLp (fun z : OutputPair n ↦ z.1 i) 2 (W.prod W) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr ((integrable_sq_coord_awgnNoise 1 i).comp_fst W)
  have hZ : MemLp (fun z : OutputPair n ↦ z.2 i) 2 (W.prod W) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr ((integrable_sq_coord_awgnNoise 1 i).comp_snd W)
  have hXr : MemLp (fun z : OutputPair n ↦ code.relayInput a m z.1 i) 2 (W.prod W) :=
    (memLp_two_iff_integrable_sq
      ((code.measurable_relayInput a m i).comp measurable_fst).aestronglyMeasurable).mpr
      ((code.relayInput_square_integrable hPow m i).comp_fst W)
  have hX (c : ℝ) : MemLp (fun _ : OutputPair n ↦ c) 2 (W.prod W) := memLp_const _
  have hOutput : AEMeasurable (code.outputs a b m) (W.prod W) :=
    (code.outputs_measurable a b m).aemeasurable
  refine ⟨?_, ?_⟩
  · have hSq : Measurable (fun y : OutputPair n ↦ (y.1 i) ^ 2) :=
      ((measurable_pi_apply i).comp measurable_fst).pow_const 2
    apply (integrable_map_measure hSq.aestronglyMeasurable hOutput).mpr
    change Integrable (fun z : OutputPair n ↦ (a * code.source m i + z.1 i) ^ 2) (W.prod W)
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp ((hX (a * code.source m i)).add hZr)
  · have hSq : Measurable (fun y : OutputPair n ↦ (y.2 i) ^ 2) :=
      ((measurable_pi_apply i).comp measurable_snd).pow_const 2
    apply (integrable_map_measure hSq.aestronglyMeasurable hOutput).mpr
    change Integrable (fun z : OutputPair n ↦
      (code.source m i + b * code.relayInput a m z.1 i + z.2 i) ^ 2) (W.prod W)
    have hLp := ((hX (code.source m i)).add (hXr.const_mul b)).add hZ
    exact (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp

end RelayCode

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
