import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaEmbedding
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalTick
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTickExpectation
import Mathlib.Probability.Distributions.Geometric
import Lean.Util.CollectAxioms

/-! The independent arrival-count batch between physical contention epochs. -/

open MeasureTheory Filter Finset ProbabilityTheory unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The conditional arrival label. At zero total rate the mark is inert. -/
def alohaCTArrivalLabelLaw {m : ℕ} (rates : Fin m → ℝ≥0) : PMF (Option (Fin m)) := by
  let L := ∑ i, rates i
  exact if h : L = 0 then PMF.pure none else
    PMF.ofFintype (fun o => ((o.elim 0 (fun i => rates i / L) : ℝ≥0) : ℝ≥0∞)) (by
      rw [Fintype.sum_option]
      change 0 + (∑ i, ((rates i / L : ℝ≥0) : ℝ≥0∞)) = 1
      rw [zero_add, ← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, show (∑ i, rates i) = L from rfl,
        div_self h, ENNReal.coe_one])

def alohaCTArrivalUpdate {m : ℕ} (q : AlohaCTState m) (o : Option (Fin m)) : AlohaCTState m :=
  o.elim q (fun i => alohaCTBirthPoint i q)

/-- The count vector of `n` independent arrival labels. -/
def alohaCTFixedCountBatch {m : ℕ} (rates : Fin m → ℝ≥0) : ℕ → PMF (AlohaCTState m)
  | 0 => PMF.pure 0
  | n + 1 => (alohaCTArrivalLabelLaw rates).bind fun o =>
    (alohaCTFixedCountBatch rates n).map (fun a => alohaCTArrivalUpdate a o)

/-- Probability that rate-one contention beats the next superposed arrival. -/
def alohaCTBatchStopProbability {m : ℕ} (rates : Fin m → ℝ≥0) : I :=
  let L := ∑ i, (rates i : ℝ)
  let hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (rates i).2
  ⟨1 / (1 + L), ⟨div_nonneg zero_le_one (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩⟩

/-- The geometric number of independent labels in one interval. -/
def alohaCTPhysicalBatchLaw {m : ℕ} (rates : Fin m → ℝ≥0) : PMF (AlohaCTState m) :=
  (geometricMeasure (alohaCTBatchStopProbability rates)).toPMF.bind (alohaCTFixedCountBatch rates)

theorem aloha_ct_batch_stop_pos {m : ℕ} (rates : Fin m → ℝ≥0) :
    0 < (alohaCTBatchStopProbability rates : ℝ) := by
  change 0 < 1 / (1 + ∑ i, (rates i : ℝ))
  positivity

theorem aloha_ct_batch_count_pmf_mass {m : ℕ} (rates : Fin m → ℝ≥0) (n : ℕ) :
    ((geometricMeasure (alohaCTBatchStopProbability rates)).toPMF n).toReal =
      alohaCTBatchCountWeight (∑ i, (rates i : ℝ)) n := by
  let L := ∑ i, (rates i : ℝ)
  have hR : 0 < 1 + L := by unfold L; positivity
  have hp : alohaCTBatchStopProbability rates ≠ 0 := by
    intro h
    have hh := aloha_ct_batch_stop_pos rates
    rw [h] at hh
    exact hh.false
  rw [Measure.toPMF_apply, ← measureReal_def, geometricMeasure_real_singleton hp]
  change (1 - 1 / (1 + L)) ^ n * (1 / (1 + L)) = (L / (1 + L)) ^ n / (1 + L)
  rw [show 1 - 1 / (1 + L) = L / (1 + L) from by field_simp [hR.ne'] <;> ring]
  ring

theorem aloha_ct_arrival_label_real {m : ℕ} (rates : Fin m → ℝ≥0) (o : Option (Fin m)) :
    ((alohaCTArrivalLabelLaw rates) o).toReal =
      if (∑ i, (rates i : ℝ)) = 0 then if o = none then 1 else 0
      else (o.elim 0 (fun i => (rates i : ℝ) / ∑ j, (rates j : ℝ))) := by
  classical
  let L := ∑ i, rates i
  have hL : ((L : ℝ≥0) : ℝ) = ∑ i, (rates i : ℝ) := by simp [L]
  unfold alohaCTArrivalLabelLaw
  by_cases h : L = 0
  · have hzero : (∑ i, (rates i : ℝ)) = 0 := by rw [← hL, h, NNReal.coe_zero]
    rw [dif_pos (show (∑ i, rates i) = 0 from h), ite_eq_left hzero]
    by_cases ho : o = none <;> simp [PMF.pure_apply, ho]
  · have hreal : (∑ i, (rates i : ℝ)) ≠ 0 := by rw [← hL]; exact_mod_cast h
    rw [dif_neg (show (∑ i, rates i) ≠ 0 from h), ite_eq_right hreal, PMF.ofFintype_apply]
    cases o <;> simp [ENNReal.coe_toReal, NNReal.coe_div, hL]

theorem aloha_ct_arrival_test_step {m : ℕ} (rates : Fin m → ℝ≥0)
    (f : AlohaCTState m → ℝ) (q : AlohaCTState m) :
    alohaCTArrivalStep rates f q =
      harrisMarkStep (fun o => ((alohaCTArrivalLabelLaw rates) o).toReal) alohaCTArrivalUpdate f q := by
  classical
  unfold alohaCTArrivalStep harrisMarkStep
  rw [Fintype.sum_option]
  simp only [aloha_ct_arrival_label_real]
  by_cases hz : (∑ i, (rates i : ℝ)) = 0 <;> simp [hz, alohaCTArrivalUpdate]

private theorem ct_arrival_update_add {m : ℕ} (q a : AlohaCTState m) (o : Option (Fin m)) :
    q + alohaCTArrivalUpdate a o = alohaCTArrivalUpdate q o + a := by
  cases o with
  | none => rfl
  | some j =>
    funext i
    simp only [alohaCTArrivalUpdate, Option.elim_some, alohaCTBirthPoint, Pi.add_apply]
    omega

/-- A fixed count of independent labels gives the iterated arrival operator. -/
theorem aloha_ct_fixed_batch_test {m : ℕ} (rates : Fin m → ℝ≥0)
    (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (n : ℕ) (q : AlohaCTState m) :
    (∫ a, f (q + a) ∂(alohaCTFixedCountBatch rates n).toMeasure) =
      (alohaCTArrivalStep rates)^[n] f q := by
  induction n generalizing q with
  | zero =>
    rw [alohaCTFixedCountBatch, PMF.toMeasure_pure, integral_dirac]
    simp
  | succ n ih =>
    let D := alohaCTArrivalLabelLaw rates
    let K := fun o => (alohaCTFixedCountBatch rates n).map (fun a => alohaCTArrivalUpdate a o)
    change (∫ a, f (q + a) ∂(D.bind K).toMeasure) = _
    have hi : Integrable (fun a => f (q + a)) (D.bind K).toMeasure :=
      Integrable.of_bound AEStronglyMeasurable.of_discrete B (Eventually.of_forall fun a => by
        simpa only [Real.norm_eq_abs] using hf (q + a))
    rw [aloha_ct_integral_pmf_bind D K _ hi, tsum_fintype, Function.iterate_succ_apply',
      aloha_ct_arrival_test_step, harrisMarkStep]
    apply Finset.sum_congr rfl
    intro o _
    congr 1
    have hU : Measurable (fun a : AlohaCTState m => alohaCTArrivalUpdate a o) := Measurable.of_discrete
    have hMap : (alohaCTFixedCountBatch rates n).toMeasure.map (fun a => alohaCTArrivalUpdate a o) =
        (K o).toMeasure := PMF.toMeasure_map _ _ hU
    rw [← hMap, integral_map_of_stronglyMeasurable hU Measurable.of_discrete.stronglyMeasurable]
    simpa only [ct_arrival_update_add] using ih (alohaCTArrivalUpdate q o)

/-- The actual geometric batch has the exact mixture of arrival iterations. -/
theorem aloha_ct_physical_batch_test {m : ℕ} (rates : Fin m → ℝ≥0)
    (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (q : AlohaCTState m) :
    (∫ a, f (q + a) ∂(alohaCTPhysicalBatchLaw rates).toMeasure) =
      ∑' n, alohaCTBatchCountWeight (∑ j, (rates j : ℝ)) n * (alohaCTArrivalStep rates)^[n] f q := by
  have hi : Integrable (fun a => f (q + a)) (alohaCTPhysicalBatchLaw rates).toMeasure :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete B (Eventually.of_forall fun a => by
      simpa only [Real.norm_eq_abs] using hf (q + a))
  unfold alohaCTPhysicalBatchLaw at hi ⊢
  rw [aloha_ct_integral_pmf_bind _ _ _ hi]
  exact tsum_congr fun n => by rw [aloha_ct_batch_count_pmf_mass, aloha_ct_fixed_batch_test rates f hf]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_batch_stop_pos, ``aloha_ct_batch_count_pmf_mass, ``aloha_ct_arrival_label_real,
      ``aloha_ct_arrival_test_step, ``aloha_ct_fixed_batch_test, ``aloha_ct_physical_batch_test] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
