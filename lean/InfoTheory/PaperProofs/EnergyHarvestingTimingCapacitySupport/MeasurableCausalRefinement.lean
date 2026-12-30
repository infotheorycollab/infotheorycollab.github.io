import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowCompactness

/-! General causal schedule refinement through countable finite-window
profiles and a bounded-mean flow limit. -/

noncomputable section

open scoped BigOperators Topology
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

private lemma condEnt_column_nonneg (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (j : ℕ) :
    0 ≤ ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j) :=
  Finset.sum_nonneg (fun _ hi => mul_nonneg (F.nonneg _ _)
    (negMulLog_nonneg (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le
      (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hi)).le))

/-- A feasible measurable causal law can be refined to a unit flow, with the
same output and at least the same mutual information. -/
theorem exists_refined_flow (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ P.outP = L.output ∧ L.mutualInfo ≤ P.mutualInfo := by
  let D := L.encodedProfileStrategy hq0 hq1
  let F (n : ℕ) := (D n).refinementFlow hq0 hq1
  let M := ∑' t : ℕ, ((t : ℝ) * L.output t + (t : ℝ) * geomPMF q t)
  have hF (n : ℕ) : (F n).FiniteMean := (D n).refinementFlow_finiteMean hq0 hq1
  have hOut (n t : ℕ) : (F n).outP t = (D n).outP t := (D n).refinementFlow_outP hq0 hq1 t
  have hMean (n : ℕ) : (F n).mean ≤ M := by
    simpa only [DAGFlow.mean, hOut, DiscreteStrategy.meanT] using
      L.encodedProfileStrategy_mean_le hq0 hq1 n
  obtain ⟨P, sub, hSub, hPi, hP⟩ := DAGFlow.exists_subsequence_of_bounded_mean hq0 hq1 F hF M hMean
  have hEq (t : ℕ) : P.outP t = L.output t := by
    have hConv : Tendsto (fun n => (D (sub n)).outP t) atTop (𝓝 (L.output t)) :=
      (L.encodedProfileStrategy_outP_tendsto hq0 hq1 t).comp hSub.tendsto_atTop
    simp_rw [← hOut] at hConv
    exact tendsto_nhds_unique (hP t) hConv
  have hPfin : P.FiniteMean := by
    change Summable (fun t : ℕ => (t : ℝ) * P.outP t)
    simp_rw [hEq]
    exact L.finiteMean
  refine ⟨P, hPfin, funext hEq, ?_⟩
  have hMarg : Tendsto (fun n => (F (sub n)).margEnt) atTop (𝓝 P.margEnt) := by
    unfold DAGFlow.margEnt
    simp_rw [hOut, hEq]
    exact (L.encodedProfileStrategy_margEnt_tendsto hq0 hq1).comp hSub.tendsto_atTop
  have hMI : Tendsto (fun n => (D (sub n)).mutualInfo) atTop (𝓝 L.mutualInfo) :=
    (L.encodedProfileStrategy_mutualInfo_tendsto hq0 hq1).comp hSub.tendsto_atTop
  have hLower (K : ℕ) :
      (∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, P.pi i j * negMulLog (edgeWeight q i j)) ≤
        P.margEnt - L.mutualInfo := by
    have hSum (j : ℕ) : Tendsto
        (fun n => ∑ i ∈ Finset.range j, (F (sub n)).pi i j * negMulLog (edgeWeight q i j)) atTop
        (𝓝 (∑ i ∈ Finset.range j, P.pi i j * negMulLog (edgeWeight q i j))) :=
      tendsto_finset_sum _ (fun i _ => (hPi i j).mul_const _)
    refine le_of_tendsto_of_tendsto (tendsto_finset_sum _ (fun j _ => hSum j)) (hMarg.sub hMI) ?_
    refine Eventually.of_forall (fun n => ?_)
    have h := (D (sub n)).refinementFlow_mutualInfo hq0 hq1
    have hBound : (F (sub n)).condEnt ≤ (F (sub n)).margEnt - (D (sub n)).mutualInfo := by
      change (D (sub n)).mutualInfo ≤ (F (sub n)).margEnt - (F (sub n)).condEnt at h
      linarith
    exact (((F (sub n)).condEnt_summable hq0 hq1 (hF (sub n))).sum_le_tsum _
      (fun j _ => condEnt_column_nonneg hq0 hq1 _ j)).trans hBound
  have hCond : P.condEnt ≤ P.margEnt - L.mutualInfo :=
    le_of_tendsto (P.condEnt_summable hq0 hq1 hPfin).hasSum.tendsto_sum_nat
      (Eventually.of_forall hLower)
  unfold DAGFlow.mutualInfo
  linarith

/-- Proposition 1(1) for general measurable causal strategies. -/
theorem exists_refined_scheduleLaw (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      scheduleLawOutput q (μ : Measure (Continuation 0)) = L.output ∧
      scheduleLawMean q (μ : Measure (Continuation 0)) = L.mean ∧
      L.mutualInfo ≤ scheduleLawMutualInfo q (μ : Measure (Continuation 0)) := by
  obtain ⟨P, hP, hOut, hMI⟩ := L.exists_refined_flow hq0 hq1
  obtain ⟨hμ, hp, hm, hi⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  have hmean : P.mean = L.mean := by simp only [DAGFlow.mean, hOut, mean]
  exact ⟨⟨P.markovScheduleLaw, inferInstance⟩, hμ, (funext hp).trans hOut,
    hm.trans hmean, hMI.trans_eq hi.symm⟩

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``MeasurableCausalLaw.exists_refined_scheduleLaw
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "MeasurableCausalLaw.exists_refined_scheduleLaw depends on disallowed axioms: {extra}"
