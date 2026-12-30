import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NearOptimalBudget
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedScheduleOutput
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCostRemoval

/-! Uniform coordinate and tail perturbation bounds after removing the
schedules with an edge above the Bellman slack threshold. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem DistN.abs_surv_sub_le_variation (P Q : DistN)
    (hAbs : Summable (fun j => |P.p j - Q.p j|)) (N : ℕ) :
    |P.surv N - Q.surv N| ≤ ∑' j, |P.p j - Q.p j| := by
  have hTail := (hasSum_nat_add_iff' (N + 1)).mpr hAbs.hasSum
  have hSigned := (P.surv_hasSum N).sub (Q.surv_hasSum N)
  have hNorm : Summable (fun k : ℕ => ‖P.p (k + (N + 1)) - Q.p (k + (N + 1))‖) := by
    simpa only [Real.norm_eq_abs] using hTail.summable
  calc
    |P.surv N - Q.surv N| = |∑' k, (P.p (k + (N + 1)) - Q.p (k + (N + 1)))| := by rw [hSigned.tsum_eq]
    _ ≤ ∑' k, |P.p (k + (N + 1)) - Q.p (k + (N + 1))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' j, |P.p j - Q.p j| := by
      rw [hTail.tsum_eq]
      exact sub_le_self _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- For a sufficiently high-rate schedule law, restrict to schedules whose
Bellman edge slacks are all below `τ`. The removed mass is bounded by
`M ε / τ`, and this increases the output and tail perturbation by at most
that same amount. -/
theorem exists_near_optimal_retained_control {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (P : DAGFlow q) (hP : P.FiniteMean) (hOpt : lagrangian q P = 0)
    (hFull : ∀ t : ℕ, 1 ≤ t → 0 < P.outP t) (V : ℕ → ℝ)
    (hSlack0 : ∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) P.outP) i j)
    (hSlackSum : ∀ F : DAGFlow q, F.FiniteMean →
      HasSum (fun j => ∑ i ∈ Finset.range j,
        F.pi i j * edgeSlack q V (zPotential (capNats q) P.outP) i j)
        (capNats q * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1))) :
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : ProbabilityMeasure (Continuation 0)) (ε τ : ℝ),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) → 0 < ε → ε < capNats q / 2 →
      capNats q - ε ≤ scheduleLawRate q (μ : Measure (Continuation 0)) → 0 < τ →
      let A := edgeSlack q V (zPotential (capNats q) P.outP)
      let B := Continuation.overCost A τ
      let w := ((μ : Measure (Continuation 0)) Bᶜ).toReal
      let R := Continuation.flowOfMeasure q (Continuation.retainedLaw μ Bᶜ : Measure (Continuation 0))
      let b := 2 * Real.sqrt (M * ε) + M * ε / τ
      ((μ : Measure (Continuation 0)) B).toReal ≤ M * ε / τ ∧
      (∀ t : ℕ, |w * R.outP t - P.outP t| ≤ b) ∧
      (∀ N : ℕ, |w * (R.toDistN hq0 hq1).surv N - (P.toDistN hq0 hq1).surv N| ≤ b) := by
  obtain ⟨M, hM, hBudget⟩ := exists_near_optimal_flow_budget hq0 hq1 P hP hOpt hFull V hSlackSum
  refine ⟨M, hM, fun μ ε τ hμ hε hSmall hRate hτ => ?_⟩
  intro A B w R b
  let F := Continuation.flowOfMeasure q (μ : Measure (Continuation 0))
  have hF := (scheduleLawFiniteMean_iff q (μ : Measure (Continuation 0))).mp hμ
  rw [scheduleLawRate_eq_flow hq0 hq1 _ hμ] at hRate
  obtain ⟨_, hSum, hSlack, hAbs, hL1⟩ := hBudget F ε hF hε hSmall hRate
  have hBad : ((μ : Measure (Continuation 0)) B).toReal ≤ M * ε / τ :=
    (Continuation.measure_overCost_le (μ : Measure (Continuation 0)) A hSlack0 hτ hSum).trans
      (div_le_div_of_nonneg_right hSlack hτ.le)
  have hMeas : MeasurableSet B := Continuation.measurableSet_overCost A τ
  have hMass : ((μ : Measure (Continuation 0)) B).toReal + w = 1 := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := (μ : Measure (Continuation 0))) hMeas)
    rwa [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hRemoved : 1 - w ≤ M * ε / τ := by linarith only [hMass, hBad]
  obtain ⟨hOut, hTail⟩ := Continuation.retainedLaw_output_perturbation hq0 hq1 μ hMeas.compl
  refine ⟨hBad, fun t => ?_, fun N => ?_⟩
  · have hRet : 0 ≤ F.outP t - w * R.outP t ∧ F.outP t - w * R.outP t ≤ 1 - w := hOut t
    have hOrig : |F.outP t - P.outP t| ≤ 2 * Real.sqrt (M * ε) :=
      (hAbs.le_tsum t (fun j _ => abs_nonneg _)).trans hL1
    have hUnscaled : |w * R.outP t - F.outP t| ≤ M * ε / τ := by
      rw [abs_sub_comm, abs_of_nonneg hRet.1]
      exact hRet.2.trans hRemoved
    exact (abs_sub_le _ (F.outP t) _).trans (by unfold b; linarith only [hUnscaled, hOrig])
  · let p := (P.toDistN hq0 hq1).surv N
    let v := (F.toDistN hq0 hq1).surv N
    let r := (R.toDistN hq0 hq1).surv N
    have hRet : 0 ≤ v - w * r ∧ v - w * r ≤ 1 - w := hTail N
    have hOrig : |v - p| ≤ 2 * Real.sqrt (M * ε) :=
      ((F.toDistN hq0 hq1).abs_surv_sub_le_variation (P.toDistN hq0 hq1) hAbs N).trans hL1
    have hUnscaled : |w * r - v| ≤ M * ε / τ := by
      rw [abs_sub_comm, abs_of_nonneg hRet.1]
      exact hRet.2.trans hRemoved
    exact (abs_sub_le (w * r) v p).trans (by unfold b; linarith only [hUnscaled, hOrig])

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_near_optimal_retained_control
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_near_optimal_retained_control depends on disallowed axioms: {extra}"
