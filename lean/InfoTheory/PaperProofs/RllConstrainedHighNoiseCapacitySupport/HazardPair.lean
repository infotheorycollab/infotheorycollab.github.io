import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HazardEstimate

/-! Uniform pair estimates and the probability of a double defect. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

def pairSlack (d q p : ℝ) := d*q+2*(d-p*q)+|2*d-q|

structure PairControl (μ : ProbabilityMeasure Paths) (q e : ℝ) : Prop where
  prob : 0 ≤ q ∧ q ≤ 1
  sum : ∀ (a : ℤ) (P : Set Paths), MeasurableSet[historySigma a] P →
    |(μ : Measure Paths).real (P ∩ defectEvent a)+(μ : Measure Paths).real (P ∩ defectEvent (a+1))
      -(μ : Measure Paths).real P*q| ≤ e
  both : ∀ a : ℤ, (μ : Measure Paths).real (defectEvent a ∩ defectEvent (a+1)) ≤ e

lemma real_inter_partition {μ : Measure Paths} [IsFiniteMeasure μ] (D : Set Paths)
    {P : Set Paths} (hp : MeasurableSet P) :
    μ.real (P ∩ D)+μ.real (Pᶜ ∩ D) = μ.real D := by
  rw [Set.inter_comm,Set.inter_comm (Pᶜ),← Set.sdiff_eq]
  exact measureReal_inter_add_sdiff hp

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) {m : ℕ}
local notation "M" => (μ : Measure Paths)
local notation "d" => StationaryInput.bias (fromPaths μ hs)
local notation "q" => contextQ hs m
local notation "p" => contextMass μ m

theorem hazard_pair (hl : LegalPaths μ) (hm : MarkovOrder μ (m+1)) (ha : 0 < p) :
    PairControl μ q (pairSlack d q p) := by
  have hq : 0 ≤ q := (historyRow hs (altWord false m)).nonneg false
  have hu : q ≤ 1 := by
    have he := (historyRow hs (altWord false m)).sum_one
    rw [Fintype.sum_bool] at he
    unfold contextQ
    linarith only [he,(historyRow hs (altWord false m)).nonneg true]
  have hz : p*q ≤ d := by
    rw [mul_comm]
    exact context_defect_mass hs hl m
  refine ⟨⟨hq,hu⟩,?_,?_⟩
  · intro a P hp
    have hp' := history_le a _ hp
    have h1 := real_inter_partition (μ := M) (defectEvent a) hp'
    have h2 := real_inter_partition (μ := M) (defectEvent (a+1)) hp'
    rw [defectEvent_mass hs hl] at h1 h2
    have h3 := paired_upper hs hl hm ha a hp.compl
    rw [measureReal_compl hp',probReal_univ] at h3
    unfold pairSlack
    rw [abs_le]
    exact ⟨by linarith only [h1,h2,h3,neg_le_abs (2*d-q)],
      by linarith only [paired_upper hs hl hm ha a hp,abs_nonneg (2*d-q)]⟩
  intro a
  have he := hazard_upper hs hl hm ha (a+1) (defect_past a)
  have ht : (M).real (defectEvent a ∩ pastWord (a+1) (altWord false m)) ≤ d :=
    (measureReal_mono Set.inter_subset_left).trans_eq (defectEvent_mass hs hl a)
  unfold pairSlack
  linarith only [he,mul_le_mul_of_nonneg_right ht hq,hz,abs_nonneg (2*d-q)]

end
run_cmd do
  for result in #[``real_inter_partition, ``hazard_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
