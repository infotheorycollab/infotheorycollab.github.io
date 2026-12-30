import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.HighRateMeanBound
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OutputVariation

/-! A common quantitative budget for the objective deficit, Bellman slack,
and output variation of each near-optimal finite-mean flow. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- At fixed arrival parameter, the objective deficit and expected slack are
linear in the rate gap. The output perturbation is at most a common multiple
of its square root. -/
theorem exists_near_optimal_flow_budget {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (P : DAGFlow q) (hP : P.FiniteMean) (hOpt : lagrangian q P = 0)
    (hFull : ∀ t : ℕ, 1 ≤ t → 0 < P.outP t) (V : ℕ → ℝ)
    (hSlackSum : ∀ F : DAGFlow q, F.FiniteMean →
      HasSum (fun j => ∑ i ∈ Finset.range j,
        F.pi i j * edgeSlack q V (zPotential (capNats q) P.outP) i j)
        (capNats q * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1))) :
    ∃ M : ℝ, 0 < M ∧ ∀ (F : DAGFlow q) (ε : ℝ), F.FiniteMean →
      0 < ε → ε < capNats q / 2 → capNats q - ε ≤ F.rate →
      -lagrangian q F ≤ M * ε ∧
      Summable (fun j => ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V (zPotential (capNats q) P.outP) i j) ∧
      (∑' j, ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V (zPotential (capNats q) P.outP) i j) ≤ M * ε ∧
      Summable (fun j => |F.outP j - P.outP j|) ∧
      (∑' j, |F.outP j - P.outP j|) ≤ 2 * Real.sqrt (M * ε) := by
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 ⟨P, hP, hOpt⟩
  obtain ⟨M, hM, hMean⟩ := exists_dagFlow_mean_bound_of_rate hq0 hq1 (half_pos hc)
  refine ⟨M, hM, fun F ε hF hε hSmall hRate => ?_⟩
  have hM' := hMean F hF (by linarith only [hSmall, hRate])
  have hFmean : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
  have hGap : capNats q - F.rate ≤ ε := by linarith only [hRate]
  have hLoss : -lagrangian q F ≤ M * ε := by
    have hId : -lagrangian q F = (capNats q - F.rate) * F.mean := by
      rw [lagrangian, sub_mul, DAGFlow.rate, div_mul_cancel₀ _ hFmean.ne']
      ring
    rw [hId]
    exact (mul_le_mul_of_nonneg_right hGap hFmean.le).trans
      (by simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left hM' hε.le)
  have hKL : 0 ≤ (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) := by
    unfold DistN.klDiv
    apply tsum_nonneg
    intro j
    cases j with
    | zero =>
      change 0 ≤ bregman (F.outP 0) (P.outP 0)
      simp [F.outP_zero, P.outP_zero, bregman]
    | succ j => exact bregman_nonneg (F.outP_nonneg hq0 hq1 _) (hFull _ (by omega))
  have hSlack := hSlackSum F hF
  refine ⟨hLoss, hSlack.summable, ?_, ?_⟩
  · rw [hSlack.tsum_eq]
    unfold lagrangian at hLoss
    linarith only [hKL, hLoss]
  · have hB n := ((variational_bregman_bound hq0 hq1 P F hP hF hOpt).2 n).trans hLoss
    exact (F.toDistN hq0 hq1).output_variation_le_of_bregman_budget (P.toDistN hq0 hq1) hFull hB

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_near_optimal_flow_budget
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_near_optimal_flow_budget depends on disallowed axioms: {extra}"
