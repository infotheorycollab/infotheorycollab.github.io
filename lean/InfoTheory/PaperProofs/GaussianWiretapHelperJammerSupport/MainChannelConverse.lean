import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianRegression
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalConverse
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import Lean.Util.CollectAxioms

/-! The helper-genie main-channel upper bound on the operational wiretap capacities. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open DirtyPaperWiretapCapacity (blockMutualInformation)
open MimoIcConstantDof (vectorGaussian)

/-- The helper is independent of the sender's message. A Gaussian reference for the observation
with the helper signal subtracted therefore gives a codewise main-channel information bound. -/
theorem Code.mainChannelInformation_le {n : ℕ} (code : Code n) {P Q : ℝ}
    (hP : 0 ≤ P) (hpower : code.PowerOK P Q) (d : ℝ) :
    blockMutualInformation (code.messageObservation (1 + d) 1) ≤
      ENNReal.ofReal ((n : ℝ) * C P) := by
  let μ := code.transmissionLaw
  let a : (Fin (code.m + 1) × Block n) × Block n → Block n := fun p => p.1.2
  let b : (Fin (code.m + 1) × Block n) × Block n → Fin (code.m + 1) × Block n :=
    fun p => (p.1.1, p.2)
  let v := 1 + P
  let σ := vectorGaussian (0 : Block n) ((1 : ℝ).toNNReal)
  let γ := vectorGaussian (0 : Block n) v.toNNReal
  let J := (μ.prod σ).map (fun p => (b p.1, a p.1 + p.2))
  have ha : Measurable a := by fun_prop
  have hb : Measurable b := by fun_prop
  have hJ : Measurable (fun p : ((Fin (code.m + 1) × Block n) × Block n) × Block n =>
      (b p.1, a p.1 + p.2)) := by fun_prop
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  have hbLaw : μ.map b = (messageLaw code.m).prod code.helper := by
    change (code.senderLaw.prod code.helper).map (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
    exact congrArg (fun law => law.prod code.helper) code.senderLaw_fst
  have henergy : Integrable (fun p => ∑ i, a p i ^ 2) μ :=
    hpower.1.comp_fst code.helper
  have hmeanPower : (∫ p, ∑ i, a p i ^ 2 ∂μ) ≤ (n : ℝ) * P := by
    have havg : (∫ p, ∑ i, a p i ^ 2 ∂μ) = ∫ x, ∑ i, x.2 i ^ 2 ∂code.senderLaw := by
      simpa [μ, a, Code.transmissionLaw] using
        (integral_fun_fst (μ := code.senderLaw) (ν := code.helper)
          (fun x : Fin (code.m + 1) × Block n => ∑ i, x.2 i ^ 2))
    exact havg.le.trans hpower.2.2.1
  have hv : 0 < v := by dsimp [v]; positivity
  have hreg := klDiv_projectedGaussian_regression μ a b ha hb
    ((messageLaw code.m).prod code.helper) zero_lt_one hv henergy
  rw [hbLaw, klDiv_self, zero_add] at hreg
  have hcost : (n : ℝ) / 2 * (Real.log (v / 1) + 1 / v - 1) +
      (∫ p, ∑ i, a p i ^ 2 ∂μ) / (2 * v) ≤ (n : ℝ) * C P := by
    have henergyBound := div_le_div_of_nonneg_right hmeanPower (show 0 ≤ 2 * v by positivity)
    calc
      _ ≤ (n : ℝ) / 2 * (Real.log (v / 1) + 1 / v - 1) + (n : ℝ) * P / (2 * v) :=
        add_le_add le_rfl henergyBound
      _ = (n : ℝ) * C P := by
        change _ = (n : ℝ) * ((1 / 2) * Real.log v)
        rw [div_one]
        field_simp [hv.ne'] <;> (dsimp [v]; ring)
  have hJoint : J.fst = μ.map b := by
    have hmap : (μ.prod σ).map Prod.fst = μ := Measure.fst_prod
    change J.map Prod.fst = μ.map b
    unfold J
    rw [Measure.map_map measurable_fst hJ]
    change (μ.prod σ).map (b ∘ Prod.fst) = μ.map b
    rw [← Measure.map_map hb measurable_fst, hmap]
  have hfst : J.fst.fst = messageLaw code.m := by
    rw [hJoint, hbLaw, Measure.fst_prod]
  let restore : Block n × Block n → Block n := fun p => p.2 + (1 + d) • p.1
  have hrestore : Measurable restore := by fun_prop
  have hobs := blockInformation_le_product_reference J (messageLaw code.m) code.helper γ
    hfst restore hrestore
  have hσ : σ = standardNoise n := by
    simp only [σ, Real.toNNReal_one, vectorGaussian, Pi.zero_apply, standardNoise]
  have houtput : J.map (fun p => (p.1.1, restore (p.1.2, p.2))) =
      code.messageObservation (1 + d) 1 := by
    unfold J
    rw [Measure.map_map (by fun_prop) hJ, hσ]
    unfold Code.messageObservation
    congr 1
    funext p
    simp [Function.comp_def, b, a, restore, add_right_comm]
  rw [houtput] at hobs
  exact hobs.trans (hreg.trans (ENNReal.ofReal_le_ofReal hcost))

/-- The operational weak-secrecy capacity is at most the main-channel capacity, irrespective
of the eavesdropper's noise level and the admissible helper laws. -/
theorem weak_capacity_le_main_channel (mode : HelperMode) {P Q τ d : ℝ} (hP : 0 ≤ P) :
    capacity .weak mode P Q τ d ≤ ENNReal.ofReal (C P) := by
  have hC : 0 ≤ C P := C_nonneg hP
  apply weak_capacity_le_of_information_gap mode hC
  intro n code hpower _
  have hmain := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg n) hC)
    (code.mainChannelInformation_le hP hpower d)
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans hmain

/-- The helper-genie bound makes the capacity finite for both secrecy criteria.
This allows reading the operational supremum as a real quantity. -/
theorem capacity_ne_top (secrecy : Secrecy) (mode : HelperMode) {P Q τ d : ℝ}
    (hP : 0 ≤ P) : capacity secrecy mode P Q τ d ≠ ∞ := by
  have hweak : capacity .weak mode P Q τ d ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weak_capacity_le_main_channel mode hP)
  cases secrecy
  · exact hweak
  · exact ne_top_of_le_ne_top hweak (strong_capacity_le_weak mode P Q τ d)

/-- The printed real capacity agrees with the operational extended-real supremum at
nonnegative sender power. -/
theorem ofReal_capacity_toReal (secrecy : Secrecy) (mode : HelperMode) {P Q τ d : ℝ}
    (hP : 0 ≤ P) :
    ENNReal.ofReal (capacity secrecy mode P Q τ d).toReal = capacity secrecy mode P Q τ d :=
  ENNReal.ofReal_toReal (capacity_ne_top secrecy mode hP)

/-- Proposition 1(2), with the operational weak-secrecy capacity on the degraded line. -/
theorem operational_degraded_line_erratum {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hτ : 1 < τ) :
    (capacity .weak .unrestricted P Q τ 0).toReal ≤ C P ∧
    (C P < C (S_param P Q) - C (S_param P Q / τ ^ 2) ↔
      P * (1 + P) < Q * (τ ^ 2 - 1 - P)) := by
  refine ⟨ENNReal.toReal_le_of_le_ofReal (C_nonneg hP.le)
    (weak_capacity_le_main_channel .unrestricted hP.le), ?_⟩
  unfold S_param
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  exact GaussianHelperDegradedLine.sato_gt_main_iff P Q (τ ^ 2) hP.le hQ.le (by positivity)

/-- The exact, outward-rounded example in Proposition 1(2). -/
theorem operational_degraded_line_erratum_example :
    C (S_param 1 10) - C (S_param 1 10 / 2 ^ 2) = (1 / 2) * Real.log (16 / 5) ∧
    (0.5815 : ℝ) < (1 / 2) * Real.log (16 / 5) ∧
    (0.3466 : ℝ) < (0.5815 : ℝ) ∧
    (1 / 2) * Real.log 2 < (0.3466 : ℝ) ∧
    C 1 = (1 / 2) * Real.log 2 ∧
    (capacity .weak .unrestricted 1 10 2 0).toReal ≤ C 1 := by
  refine ⟨?_, half_log_16_5_gt, by norm_num, half_log_2_lt, by unfold C; norm_num,
    (operational_degraded_line_erratum (by norm_num) (by norm_num) (by norm_num)).1⟩
  unfold C S_param
  rw [← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
  congr 2
  norm_num

open Lean in
run_cmd do
  for decl in [``Code.mainChannelInformation_le, ``weak_capacity_le_main_channel,
      ``ofReal_capacity_toReal, ``operational_degraded_line_erratum,
      ``operational_degraded_line_erratum_example] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
