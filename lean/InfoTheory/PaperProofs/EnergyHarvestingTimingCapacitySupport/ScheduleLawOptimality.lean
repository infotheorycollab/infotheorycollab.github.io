import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleArrival

/-! The Bellman slack identity for a probability measure on infinite
schedules, and the almost-sure equality in the schedule variational bound. -/

noncomputable section

open scoped BigOperators ENNReal
open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Marginal output mass of a schedule law under geometric availability. -/
def scheduleLawOutput (q : ℝ) (μ : Measure (Continuation 0)) (j : ℕ) : ℝ :=
  ∫ C : Continuation 0,
    (∑' g : ℕ, if C.firstAttempt g = j then geomPMF q g else 0) ∂μ

/-- Finite mean of the marginal timing law. -/
def ScheduleLawFiniteMean (q : ℝ) (μ : Measure (Continuation 0)) : Prop :=
  Summable (fun j : ℕ => (j : ℝ) * scheduleLawOutput q μ j)

/-- Mean of the marginal timing law. -/
def scheduleLawMean (q : ℝ) (μ : Measure (Continuation 0)) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * scheduleLawOutput q μ j

/-- Timing mutual information as output entropy minus the schedule-averaged
conditional output entropy. -/
def scheduleLawMutualInfo (q : ℝ) (μ : Measure (Continuation 0)) : ℝ :=
  (∑' j : ℕ, negMulLog (scheduleLawOutput q μ j)) -
    ∫ C : Continuation 0,
      (∑' j : ℕ, negMulLog (∑' g : ℕ, if C.firstAttempt g = j then geomPMF q g else 0)) ∂μ

theorem scheduleLawOutput_eq_flow (q : ℝ) (μ : Measure (Continuation 0))
    [IsProbabilityMeasure μ] (j : ℕ) :
    scheduleLawOutput q μ j = (Continuation.flowOfMeasure q μ).outP j := by
  unfold scheduleLawOutput
  simp_rw [← Continuation.pathFlow_outP_eq_firstAttempt]
  exact Continuation.integral_pathFlow_outP q μ j

theorem scheduleLawFiniteMean_iff (q : ℝ) (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] :
    ScheduleLawFiniteMean q μ ↔ (Continuation.flowOfMeasure q μ).FiniteMean := by
  simp only [ScheduleLawFiniteMean, DAGFlow.FiniteMean, scheduleLawOutput_eq_flow]

theorem scheduleLawMean_eq_flow (q : ℝ) (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] :
    scheduleLawMean q μ = (Continuation.flowOfMeasure q μ).mean := by
  simp only [scheduleLawMean, DAGFlow.mean, scheduleLawOutput_eq_flow]

theorem scheduleLawMutualInfo_eq_flow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] (hμ : ScheduleLawFiniteMean q μ) :
    scheduleLawMutualInfo q μ = (Continuation.flowOfMeasure q μ).mutualInfo := by
  unfold scheduleLawMutualInfo DAGFlow.mutualInfo
  simp_rw [scheduleLawOutput_eq_flow, ← Continuation.pathFlow_outP_eq_firstAttempt]
  change _ - (∫ C : Continuation 0, (C.pathFlow q).margEnt ∂μ) = _
  rw [(Continuation.scheduleLaw_mean_and_condEnt hq0 hq1 μ
    ((scheduleLawFiniteMean_iff q μ).mp hμ)).2]
  rfl

private theorem ae_pathFlow_positive_edges {q : ℝ} (μ : Measure (Continuation 0))
    [IsProbabilityMeasure μ] :
    ∀ᵐ C : Continuation 0 ∂μ, ∀ i j : ℕ,
      0 < (C.pathFlow q).pi i j → 0 < (Continuation.flowOfMeasure q μ).pi i j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hp : 0 < (Continuation.flowOfMeasure q μ).pi i j
  · exact Filter.Eventually.of_forall (fun _ _ => hp)
  · have hz : (Continuation.flowOfMeasure q μ).pi i j = 0 :=
      le_antisymm (le_of_not_gt hp) ((Continuation.flowOfMeasure q μ).nonneg i j)
    have hzero : μ (Continuation.traverses i j) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ _)
    have hnot : ∀ᵐ C : Continuation 0 ∂μ, C ∉ Continuation.traverses i j := by
      rw [ae_iff]
      simp only [not_not]
      change μ (Continuation.traverses i j) = 0
      exact hzero
    filter_upwards [hnot] with C hC hpos
    rw [Continuation.pathFlow_pi_indicator, Set.indicator_of_notMem hC] at hpos
    exact (lt_irrefl _ hpos).elim

/-- The weighted slack formula for every finite-mean schedule law.
For an optimal measure, almost every schedule itself attains equality in
the variational inequality against the optimizing output law. -/
theorem scheduleLaw_optimal_bellman_identity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ j, F.outP j = P.outP j) ∧
      let z := zPotential (capNats q) P.outP
      let V := bellmanV q z
      (∀ (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ], ScheduleLawFiniteMean q μ →
        HasSum (fun j => ∑ i ∈ Finset.range j,
          (μ (Continuation.traverses i j)).toReal * edgeSlack q V z i j)
          (capNats q * scheduleLawMean q μ - scheduleLawMutualInfo q μ -
            ∑' j : ℕ, bregman (scheduleLawOutput q μ j) (P.outP j))) ∧
      (∀ (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ], ScheduleLawFiniteMean q μ →
        scheduleLawMutualInfo q μ = capNats q * scheduleLawMean q μ →
        ∀ᵐ C : Continuation 0 ∂μ,
          ((C.pathFlow q).toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) =
            capNats q * (C.pathFlow q).mean) := by
  obtain ⟨P, hP, hopt, huniq, _, _, _, _, _, _, _, _, hsum, htight, _, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  refine ⟨P, hP, hopt, huniq, ?_, ?_⟩
  · intro μ _ hμ
    let F := Continuation.flowOfMeasure q μ
    have hF : F.FiniteMean := (scheduleLawFiniteMean_iff q μ).mp hμ
    rw [scheduleLawMean_eq_flow, scheduleLawMutualInfo_eq_flow hq0 hq1 μ hμ]
    simp_rw [scheduleLawOutput_eq_flow]
    exact hsum F hF
  · intro μ _ hμ hmax
    let F := Continuation.flowOfMeasure q μ
    let z := zPotential (capNats q) P.outP
    let V := bellmanV q z
    have hF : F.FiniteMean := (scheduleLawFiniteMean_iff q μ).mp hμ
    have hFopt : lagrangian q F = 0 := by
      rw [scheduleLawMean_eq_flow, scheduleLawMutualInfo_eq_flow hq0 hq1 μ hμ] at hmax
      unfold lagrangian
      exact sub_eq_zero.mpr hmax
    filter_upwards [Continuation.ae_pathFlow_finiteMean hq0 hq1 μ hF,
      ae_pathFlow_positive_edges (q := q) μ] with C hC hpos
    have hs := hsum (C.pathFlow q) hC
    have hz (j : ℕ) :
        (∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * edgeSlack q V z i j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases ((C.pathFlow q).nonneg i j).eq_or_lt with hzero | hactive
      · rw [← hzero, zero_mul]
      · rw [htight F hF hFopt i j (Finset.mem_range.mp hi) (hpos i j hactive), mul_zero]
    have htotal := hs.tsum_eq
    change (∑' j : ℕ, ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * edgeSlack q V z i j) = _
      at htotal
    simp_rw [hz, tsum_zero, C.pathFlow_mutualInfo q, sub_zero] at htotal
    linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``scheduleLawOutput_eq_flow, ``scheduleLawMutualInfo_eq_flow, ``scheduleLaw_optimal_bellman_identity] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
