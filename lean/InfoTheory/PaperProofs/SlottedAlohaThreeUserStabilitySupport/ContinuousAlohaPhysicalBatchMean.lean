import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalBatch
import Lean.Util.CollectAxioms

/-! Coordinate integrability and physical arrival rates for geometric batches. -/

open MeasureTheory Filter Finset ProbabilityTheory unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_lintegral_pmf_bind {Z X : Type*} [MeasurableSpace X]
    (P : PMF Z) (K : Z → PMF X) (f : X → ℝ≥0∞) :
    (∫⁻ y, f y ∂(P.bind K).toMeasure) = ∑' z, P z * ∫⁻ y, f y ∂(K z).toMeasure := by
  have hsum : (P.bind K).toMeasure = Measure.sum (fun z => P z • (K z).toMeasure) := by
    ext S hS
    rw [PMF.toMeasure_bind_apply _ _ _ hS, Measure.sum_apply _ hS]
    rfl
  rw [hsum, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]

private theorem ct_arrival_coordinate {m : ℕ} (q : AlohaCTState m) (i : Fin m) (o : Option (Fin m)) :
    alohaCTArrivalUpdate q o i = q i + if o = some i then 1 else 0 := by
  cases o with
  | none => simp [alohaCTArrivalUpdate]
  | some j =>
    by_cases hi : i = j <;> simp [alohaCTArrivalUpdate, alohaCTBirthPoint, hi, eq_comm]

/-- Conditional on `n` arrival labels, a coordinate has `n` times its
one-label mean. -/
theorem aloha_ct_fixed_batch_lintegral {m : ℕ} (rates : Fin m → ℝ≥0) (i : Fin m) (n : ℕ) :
    (∫⁻ a : AlohaCTState m, (a i : ℝ≥0∞) ∂(alohaCTFixedCountBatch rates n).toMeasure) =
      (n : ℝ≥0∞) * alohaCTArrivalLabelLaw rates (some i) := by
  classical
  let D := alohaCTArrivalLabelLaw rates
  induction n with
  | zero => simp [alohaCTFixedCountBatch, PMF.toMeasure_pure]
  | succ n ih =>
    let K := fun o => (alohaCTFixedCountBatch rates n).map (fun a => alohaCTArrivalUpdate a o)
    change (∫⁻ a : AlohaCTState m, (a i : ℝ≥0∞) ∂(D.bind K).toMeasure) = _
    rw [ct_lintegral_pmf_bind]
    have hK (o : Option (Fin m)) :
        (∫⁻ a : AlohaCTState m, (a i : ℝ≥0∞) ∂(K o).toMeasure) =
          (n : ℝ≥0∞) * D (some i) + if o = some i then 1 else 0 := by
      have hU : Measurable (fun a : AlohaCTState m => alohaCTArrivalUpdate a o) := Measurable.of_discrete
      rw [← show (alohaCTFixedCountBatch rates n).toMeasure.map (fun a => alohaCTArrivalUpdate a o) =
        (K o).toMeasure from PMF.toMeasure_map _ _ hU,
        lintegral_map (Measurable.of_discrete : Measurable (fun a : AlohaCTState m => (a i : ℝ≥0∞))) hU]
      simp_rw [ct_arrival_coordinate, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [lintegral_add_right _ measurable_const, ih, lintegral_const, measure_univ, mul_one]
    simp_rw [hK, mul_add, mul_ite, mul_one, mul_zero]
    rw [tsum_add, ENNReal.tsum_mul_right, D.tsum_coe, one_mul, tsum_eq_single (some i)]
    · simp [D, Nat.cast_add, add_mul]
    · intro o ho
      simp [ho]

private theorem ct_geometric_count_lintegral {m : ℕ} (rates : Fin m → ℝ≥0) :
    (∑' n : ℕ, ((geometricMeasure (alohaCTBatchStopProbability rates)).toPMF n) * (n : ℝ≥0∞)) =
      (∑ i, rates i : ℝ≥0) := by
  let L := ∑ i, (rates i : ℝ)
  let P := (geometricMeasure (alohaCTBatchStopProbability rates)).toPMF
  let a := L / (1 + L)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (rates i).2
  have hR : 0 < 1 + L := by positivity
  have ha : 0 ≤ a := div_nonneg hL hR.le
  have ha' : ‖a‖ < 1 := by rw [Real.norm_of_nonneg ha]; exact (div_lt_one hR).mpr (by linarith)
  have hs : Summable (fun n : ℕ => (n : ℝ) * alohaCTBatchCountWeight L n) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 ha').div_const (1 + L)
    simpa only [pow_one, alohaCTBatchCountWeight, a, ← mul_div_assoc] using h
  have hTerm (n : ℕ) : P n * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * alohaCTBatchCountWeight L n) := by
    have hP := ENNReal.ofReal_toReal (P.apply_ne_top n)
    rw [← hP, aloha_ct_batch_count_pmf_mass rates n, ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, mul_comm]
  change (∑' n : ℕ, P n * (n : ℝ≥0∞)) = _
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
    unfold alohaCTBatchCountWeight; positivity) hs, aloha_ct_embedded_count_mean L hL]
  rw [show L = ((∑ i, rates i : ℝ≥0) : ℝ) from by simp [L], ENNReal.ofReal_coe_nnreal]

/-- The physical batch carries exactly the physical arrival intensity
in each coordinate, with ordinary Bochner integrability. -/
theorem aloha_ct_physical_batch_coordinate_mean {m : ℕ} (rates : Fin m → ℝ≥0) (i : Fin m) :
    let μ := (alohaCTPhysicalBatchLaw rates).toMeasure
    Integrable (fun a => (a i : ℝ)) μ ∧ (∫ a, (a i : ℝ) ∂μ) = (rates i : ℝ) := by
  intro μ
  let L := ∑ j, rates j
  let D := alohaCTArrivalLabelLaw rates
  have hMean : (∫⁻ a : AlohaCTState m, (a i : ℝ≥0∞) ∂μ) = (rates i : ℝ≥0∞) := by
    unfold μ alohaCTPhysicalBatchLaw
    rw [ct_lintegral_pmf_bind]
    simp_rw [aloha_ct_fixed_batch_lintegral, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, ct_geometric_count_lintegral]
    change (L : ℝ≥0∞) * D (some i) = _
    by_cases hz : L = 0
    · have hr : rates i = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ rates j)) (Finset.mem_univ i) : rates i ≤ L).trans_eq hz) zero_le
      simp [hz, hr]
    · have hD : D (some i) = ((rates i / L : ℝ≥0) : ℝ≥0∞) := by
        unfold D alohaCTArrivalLabelLaw
        rw [dite_eq_right (show (∑ j, rates j) ≠ 0 from hz), PMF.ofFintype_apply]
        rfl
      rw [hD, ← ENNReal.coe_mul, mul_div_cancel₀ _ hz]
  have hi : Integrable (fun a : AlohaCTState m => (a i : ℝ)) μ := by
    refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
    change (∫⁻ a : AlohaCTState m, ‖(a i : ℝ)‖ₑ ∂μ) < ∞
    simp_rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hMean]
    exact ENNReal.coe_lt_top
  refine ⟨hi, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun a => Nat.cast_nonneg (a i))
  simp only [ENNReal.ofReal_natCast, hMean] at h
  have hpos : 0 ≤ ∫ a : AlohaCTState m, (a i : ℝ) ∂μ := integral_nonneg fun _ => Nat.cast_nonneg _
  simpa only [ENNReal.toReal_ofReal hpos, ENNReal.coe_toReal] using congrArg ENNReal.toReal h

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_fixed_batch_lintegral, ``aloha_ct_physical_batch_coordinate_mean] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
