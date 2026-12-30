import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianRegression
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.NoiseCoupling
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalConverse
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoEnergy
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import Lean.Util.CollectAxioms

/-! The linear-estimator Sato converse for actual Gaussian wiretap helper codes. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open DirtyPaperWiretapCapacity (blockMutualInformation blockMutualInformation_ne_top)
open MimoIcConstantDof (vectorGaussian)

private theorem Code.coupledObservation_latent {n : ℕ} (code : Code n) (d τ ρ : ℝ) :
    code.coupledObservation d τ ρ = (code.latentLaw.prod (standardNoise n)).map
      (fun p => (p.1.1.1.1, p.1.1.1.2 + (1 + d) • p.1.1.2 + ρ • p.1.2 +
        Real.sqrt (1 - ρ ^ 2) • p.2, p.1.1.1.2 + p.1.1.2 + τ • p.1.2)) := by
  let split (p : Fin n → ℝ × ℝ) := (fun i => (p i).1, fun i => (p i).2)
  have hsplit : Measurable split := by
    exact (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
  have hprod := Measure.map_prod_map code.transmissionLaw (pairedNoise n) measurable_id hsplit
  rw [Measure.map_id, show (pairedNoise n).map split = (standardNoise n).prod (standardNoise n)
    from pairedNoise_split n] at hprod
  let obs : ((Fin (code.m + 1) × Block n) × Block n) × (Block n × Block n) →
      Fin (code.m + 1) × Block n × Block n := fun p =>
    (p.1.1.1, p.1.1.2 + (1 + d) • p.1.2 + ρ • p.2.1 +
      Real.sqrt (1 - ρ ^ 2) • p.2.2, p.1.1.2 + p.1.2 + τ • p.2.1)
  have hobs : Measurable obs := by fun_prop
  calc
    _ = (code.transmissionLaw.prod ((standardNoise n).prod (standardNoise n))).map obs := by
      unfold Code.coupledObservation
      rw [hprod, Measure.map_map hobs (measurable_id.prodMap hsplit)]
      congr 1
      funext p
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · ext i
          simp [Function.comp_def, obs, split, mixNoise, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          <;> ring
        · ext i
          simp [Function.comp_def, obs, split, mixNoise]
    _ = _ := by
      unfold Code.latentLaw
      rw [← Measure.prodAssoc_prod, Measure.map_map hobs MeasurableEquiv.prodAssoc.measurable] <;> rfl

/-- Finite-block information gap after recoupling to correlation `ρ` and subtracting `k Eⁿ`.
The reference variance is the residual variance bound from the independent inputs and noises. -/
theorem Code.sato_information_gap {n : ℕ} (code : Code n) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hpower : code.PowerOK P Q) (d τ ρ k : ℝ) (hρ : ρ ^ 2 < 1) :
    (blockMutualInformation (code.messageObservation (1 + d) 1)).toReal -
      (code.leakage τ).toReal ≤ (n : ℝ) * (1 / 2) * Real.log
        (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
          (1 - ρ ^ 2)) := by
  let A := 1 - k
  let B := 1 + d - k
  let T := ρ - k * τ
  let s := 1 - ρ ^ 2
  let v := s + (A ^ 2 * P + B ^ 2 * Q + T ^ 2)
  have hs : 0 < s := sub_pos.mpr hρ
  have hsv : s ≤ v := by
    apply le_add_of_nonneg_right
    positivity
  have hv := hs.trans_le hsv
  let c := code.residualMean A B T
  let a := fun p => code.residualSignal A B T p - c
  let b : code.Latent → Fin (code.m + 1) × Block n :=
    fun p => (p.1.1.1, p.1.1.2 + p.1.2 + τ • p.2)
  let σ := vectorGaussian (0 : Block n) s.toNNReal
  let γ := vectorGaussian (0 : Block n) v.toNNReal
  let J := (code.latentLaw.prod σ).map (fun p => (b p.1, a p.1 + p.2))
  let eve := code.messageObservation 1 τ
  let ν := eve.fst.prod eve.snd
  let restore : Block n × Block n → Block n := fun p => p.2 + k • p.1 + c
  have ha : Measurable a := (code.measurable_residualSignal A B T).sub measurable_const
  have hb : Measurable b := by fun_prop
  have hrestore : Measurable restore := by fun_prop
  have hJm : Measurable (fun p : code.Latent × Block n => (b p.1, a p.1 + p.2)) := by
    fun_prop
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).mpr inferInstance
  have hbLaw : code.latentLaw.map b = eve := by
    change (code.transmissionLaw.prod (standardNoise n)).map b = code.messageObservation 1 τ
    unfold b Code.messageObservation
    simp only [one_smul]
  have hJFst : J.fst = eve := by
    have hFirst : (code.latentLaw.prod σ).map Prod.fst = code.latentLaw := Measure.fst_prod
    change J.map Prod.fst = eve
    unfold J
    rw [Measure.map_map measurable_fst hJm]
    change (code.latentLaw.prod σ).map (b ∘ Prod.fst) = eve
    rw [← Measure.map_map hb measurable_fst, hFirst, hbLaw]
  have hOutput : J.map (fun p => (p.1.1, restore (p.1.2, p.2))) =
      code.messageObservation (1 + d) 1 := by
    have hScale : (standardNoise n).map (fun z => Real.sqrt s • z) = σ := by
      rw [map_standardNoise_scale, Real.sq_sqrt hs.le]
      rfl
    have hprod := Measure.map_prod_map code.latentLaw (standardNoise n) measurable_id
      (show Measurable (fun z : Block n => Real.sqrt s • z) by fun_prop)
    rw [Measure.map_id, hScale] at hprod
    have hBob := code.coupledObservation_bob d τ ρ hρ.le
    rw [code.coupledObservation_latent] at hBob
    rw [← hBob]
    unfold J
    rw [hprod, Measure.map_map (by fun_prop) hJm,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    dsimp [Function.comp_def, Prod.map, restore, b, a, Code.residualSignal, A, B, T, s]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hInt, hEnergy⟩ := code.residual_energy_le hpower A B T
  have hreg := klDiv_projectedGaussian_regression code.latentLaw a b ha hb ν hs hv hInt
  rw [hbLaw] at hreg
  have hupper := blockInformation_le_product_reference J eve.fst eve.snd γ
    (congrArg Measure.fst hJFst) restore hrestore
  rw [hOutput] at hupper
  have hcost : (n : ℝ) / 2 * (Real.log (v / s) + s / v - 1) +
      (∫ p, ∑ i, a p i ^ 2 ∂code.latentLaw) / (2 * v) ≤
        (n : ℝ) / 2 * Real.log (v / s) := by
    calc
      _ ≤ (n : ℝ) / 2 * (Real.log (v / s) + s / v - 1) +
          (n : ℝ) * (v - s) / (2 * v) := by
        have hpow : (∫ p, ∑ i, a p i ^ 2 ∂code.latentLaw) ≤ (n : ℝ) * (v - s) := by
          simpa [v, a, c] using hEnergy
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hpow (by positivity))
      _ = _ := by field_simp [hv.ne'] <;> ring
  have hsum := hupper.trans (hreg.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hcost)))
  have hε : code.leakage τ ≠ ⊤ := blockMutualInformation_ne_top eve
  have hlog : 0 ≤ (n : ℝ) / 2 * Real.log (v / s) :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hs).mpr hsv))
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩) hsum
  rw [ENNReal.toReal_add hε ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog] at hReal
  have hExpanded : v =
      (1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 := by
    dsimp [v, s, A, B, T]
    ring
  change _ ≤ (n : ℝ) * (1 / 2) * Real.log (_ / s)
  rw [← hExpanded]
  change _ ≤ (code.leakage τ).toReal + (n : ℝ) / 2 * Real.log (v / s) at hReal
  calc
    _ ≤ (n : ℝ) / 2 * Real.log (v / s) := sub_le_iff_le_add'.mpr hReal
    _ = _ := by ring

private theorem correlation_square_lt_one {ρ : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) :
    ρ ^ 2 < 1 := by
  have hprod := mul_pos (sub_pos.mpr hhi) (show 0 < 1 + ρ by linarith)
  nlinarith only [hprod]

private theorem sato_expression_nonneg {P Q τ d ρ k : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hρ : ρ ^ 2 < 1) :
    0 ≤ (1 / 2) * Real.log
      (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
        (1 - ρ ^ 2)) := by
  have hnum : 1 - ρ ^ 2 ≤
      (1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 := by
    nlinarith [sq_nonneg (ρ - k * τ), mul_nonneg (sq_nonneg (1 - k)) hP,
      mul_nonneg (sq_nonneg (1 + d - k)) hQ]
  exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (sub_pos.mpr hρ)).mpr hnum))

/-- The linear-estimator Sato converse for weak-secrecy capacity. -/
theorem weak_capacity_le_sato (mode : HelperMode) {P Q τ d ρ k : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (_hτ : 0 ≤ τ)
    (hρLower : -1 < ρ) (hρUpper : ρ < 1) (_hτZero : τ = 0 → ρ = 0) :
    capacity .weak mode P Q τ d ≤ ENNReal.ofReal ((1 / 2) * Real.log
      (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
        (1 - ρ ^ 2))) := by
  have hρ := correlation_square_lt_one hρLower hρUpper
  apply weak_capacity_le_of_information_gap mode (sato_expression_nonneg hP.le hQ.le hρ)
  intro n code hpower _
  simpa only [mul_assoc] using code.sato_information_gap hP.le hQ.le hpower d τ ρ k hρ

/-- The convenient Sato specialization at noise correlation `ρ = k τ`. -/
theorem weak_capacity_le_sato_ktau (mode : HelperMode) {P Q τ d k : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ) (hkτ : |k| * τ < 1) :
    capacity .weak mode P Q τ d ≤ ENNReal.ofReal
      (C (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2))) := by
  have habs : |k * τ| < 1 := by rwa [abs_mul, abs_of_nonneg hτ]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hden : 0 < 1 - k ^ 2 * τ ^ 2 := by
    simpa only [mul_pow] using sub_pos.mpr (correlation_square_lt_one hlo hhi)
  have h := weak_capacity_le_sato (ρ := k * τ) (k := k) (d := d) mode hP hQ hτ
    hlo hhi (fun ht => by simp [ht])
  have heq : (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 -
        2 * k * (k * τ) * τ + k ^ 2 * τ ^ 2) / (1 - (k * τ) ^ 2)) =
      1 + (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2)) := by
    rw [mul_pow]
    field_simp [hden.ne'] <;> ring
  rw [heq] at h
  exact h

/-- The noiseless-sum eavesdropper bound, with the estimator `k = 1 + w d`. -/
theorem weak_capacity_noiseless_le (mode : HelperMode) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (d : ℝ) : capacity .weak mode P Q 0 d ≤ ENNReal.ofReal (C (V_param P Q * d ^ 2)) := by
  let k := 1 + w_param P Q * d
  have h := weak_capacity_le_sato_ktau (τ := 0) (d := d) (k := k) mode hP hQ le_rfl
    (by simp)
  have hcoef : (1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q = V_param P Q * d ^ 2 := by
    dsimp [k, w_param, V_param]
    have hsum : P + Q ≠ 0 := (add_pos hP hQ).ne'
    field_simp [hsum] <;> ring
  simpa [hcoef] using h

/-- Lemma 1, general form, stated for the real value of the operational capacity. -/
theorem real_weak_capacity_le_sato (mode : HelperMode) {P Q τ d ρ k : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ)
    (hρLower : -1 < ρ) (hρUpper : ρ < 1) (hτZero : τ = 0 → ρ = 0) :
    (capacity .weak mode P Q τ d).toReal ≤ (1 / 2) * Real.log
        (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
          (1 - ρ ^ 2)) := by
  have hρ := correlation_square_lt_one hρLower hρUpper
  exact ENNReal.toReal_le_of_le_ofReal (sato_expression_nonneg hP.le hQ.le hρ)
    (weak_capacity_le_sato mode hP hQ hτ hρLower hρUpper hτZero)

/-- Lemma 1 with the estimator-adapted correlation, in real units. -/
theorem real_weak_capacity_le_sato_ktau (mode : HelperMode) {P Q τ d k : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ) (hkτ : |k| * τ < 1) :
    (capacity .weak mode P Q τ d).toReal ≤
      C (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2)) := by
  have habs : |k * τ| < 1 := by rwa [abs_mul, abs_of_nonneg hτ]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hden : 0 < 1 - k ^ 2 * τ ^ 2 := by
    simpa only [mul_pow] using sub_pos.mpr (correlation_square_lt_one hlo hhi)
  exact ENNReal.toReal_le_of_le_ofReal (C_nonneg (div_nonneg (by positivity) hden.le))
    (weak_capacity_le_sato_ktau mode hP hQ hτ hkτ)

/-- Theorem 2(1), the upper bound against the noiseless-sum eavesdropper. -/
theorem real_capacity_noiseless_le (secrecy : Secrecy) (mode : HelperMode)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (d : ℝ) :
    (capacity secrecy mode P Q 0 d).toReal ≤ C (V_param P Q * d ^ 2) := by
  have hweak := weak_capacity_noiseless_le mode hP hQ d
  have h : capacity secrecy mode P Q 0 d ≤ ENNReal.ofReal (C (V_param P Q * d ^ 2)) := by
    cases secrecy
    · exact hweak
    · exact (strong_capacity_le_weak mode P Q 0 d).trans hweak
  have hV : 0 ≤ V_param P Q := (V_pos hP hQ).le
  exact ENNReal.toReal_le_of_le_ofReal (C_nonneg (mul_nonneg hV (sq_nonneg d))) h

open Lean in
run_cmd do
  for decl in [``Code.sato_information_gap, ``weak_capacity_le_sato, ``weak_capacity_le_sato_ktau,
      ``real_weak_capacity_le_sato, ``real_weak_capacity_le_sato_ktau, ``real_capacity_noiseless_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
