import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCappedEntropyBound
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedFiniteConditionalEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedOutputTruncation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPhysicalEntropy

/-! Passing the finite capped information inequality to the actual timing
outputs under the max-coupling. -/

noncomputable section

open scoped Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

/-- The excess mutual information of the clipped encoder over its max-coupled
physical encoder is bounded by the mismatch entropy budget in Theorem 5(2). -/
theorem mutualInfo_sub_physical_le (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) :
    L.mutualInfo - (L.physicalLaw hm hq0 hq1).mutualInfo ≤
      xGrid q m * (1 - Real.log (xGrid q m) + Real.log (1 / q)) := by
  let P := L.physicalLaw hm hq0 hq1
  let μ := L.auxiliaryLaw
  let budget := xGrid q m * (1 - Real.log (xGrid q m) + Real.log (1 / q))
  let info (wait : α → ℕ → ℕ) (N : ℕ) : ℝ :=
    (∑ j ∈ Finset.range (N + 2), negMulLog (waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q j)) -
      ∫ a, ∑ j ∈ Finset.range (N + 2), negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j)
        ∂(μ : Measure α)
  have hFin (N : ℕ) : info L.decision N - info L.physicalWait N ≤ budget := by
    let f (a : α) (z t : Fin (N + 2)) := L.cappedJointMass N a z t
    have hMeas (z t : Fin (N + 2)) : Measurable (fun a => f a z t) := L.measurable_cappedJointMass N z t
    have h0 (a : α) (z t : Fin (N + 2)) : 0 ≤ f a z t := L.cappedJointMass_nonneg hq0 hq1 N a z t
    have hsum (a : α) : (∑ z, ∑ t, f a z t) = 1 := by
      have h := L.cappedJoint_weighted_sum hq0 hq1 N a (fun _ _ => 1)
      simpa only [f, mul_one, (geomPMF_hasSum hq0 hq1).tsum_eq] using h
    have hI := finite_output_information_difference_le (μ := (μ : Measure α)) f hMeas h0 (fun a => (hsum a).le)
    dsimp only at hI
    have hrow (a : α) (z : Fin (N + 2)) : (∑ t, f a z t) =
        causalWaitMass q (fun g => min (L.decision a g) (N + 1)) z := L.cappedJointMass_fst hq0 hq1 N a z
    have hcol (a : α) (t : Fin (N + 2)) : (∑ z, f a z t) =
        causalWaitMass q (fun g => min (L.physicalWait a g) (N + 1)) t := L.cappedJointMass_snd hq0 hq1 N a t
    have hM (t : Fin (N + 2)) : (∑ z, L.cappedJointOutput N z t) = (∫ a, ∑ z, f a z t ∂(μ : Measure α)) := by
      unfold cappedJointOutput
      rw [integral_finsetSum _]
      intro z _
      exact (integrable_const (1 : ℝ)).mono' (hMeas z t).aestronglyMeasurable
        (Eventually.of_forall (fun a => by
          rw [Real.norm_of_nonneg (h0 a z t)]
          exact causalWaitMass_le_one hq0 hq1 _ _))
    have hEnt := L.capped_conditionalEntropy_le hm hq0 hq1 N
    simp_rw [hM] at hEnt
    have h := hI.trans hEnt
    have hMarg (wait : α → ℕ → ℕ) :
        (∑ j : Fin (N + 2), negMulLog
          (∫ a, causalWaitMass q (fun g => min (wait a g) (N + 1)) j ∂(μ : Measure α))) =
          ∑ j ∈ Finset.range (N + 2), negMulLog
            (waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q j) :=
      Fin.sum_univ_eq_sum_range
        (fun j => negMulLog (waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q j)) (N + 2)
    have hCond (wait : α → ℕ → ℕ) (a : α) :
        (∑ j : Fin (N + 2), negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j)) =
          ∑ j ∈ Finset.range (N + 2), negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j) :=
      Fin.sum_univ_eq_sum_range
        (fun j => negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j)) (N + 2)
    simp_rw [hrow, hcol] at h
    rw [hMarg L.decision, hMarg L.physicalWait] at h
    simp_rw [hCond L.decision, hCond L.physicalWait] at h
    exact h
  have hC : Tendsto (info L.decision) atTop (𝓝 L.mutualInfo) :=
    capped_waitTable_information_tendsto hq0 hq1 μ L.decision L.measurable_decision
      (L.outputDist hm hq0 hq1) rfl L.finiteMean (L.conditionalDist hm hq0 hq1) (fun _ => rfl)
      (Eventually.of_forall (L.conditionalDist_finiteMean hm hq0 hq1)) (L.integrable_rowEntropy hm hq0 hq1)
  obtain ⟨hPM, _, hPE⟩ := P.conditionalOutputDist_integrable hq0 hq1
  have hP : Tendsto (info L.physicalWait) atTop (𝓝 P.mutualInfo) :=
    capped_waitTable_information_tendsto hq0 hq1 μ L.physicalWait L.measurable_physicalWait
      (P.outputDist hq0 hq1) rfl P.finiteMean (P.conditionalOutputDist hq0 hq1) (fun _ => rfl) hPM hPE
  exact le_of_tendsto_of_tendsto (hC.sub hP) tendsto_const_nhds (Eventually.of_forall hFin)

/-- The max-coupling proves the printed rate loss bound for every measurable
clipped timing law. -/
theorem rate_sub_physicalCapacity_le_delta {N : ℕ} (L : ClippedCausalLaw q (N + 1) α)
    (hq0 : 0 < q) (hq1 : q < 1) : L.rate - capNats q ≤ deltaN q N := by
  have hm : 1 ≤ N + 1 := by omega
  let P := L.physicalLaw hm hq0 hq1
  let ε := xGrid q (N + 1)
  let H := ε * (1 - Real.log ε + Real.log (1 / q))
  obtain ⟨⟨hc0, hc1⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  have hmP : 0 < P.mean := zero_lt_one.trans_le ((P.outputDist hq0 hq1).mean_ge_one P.finiteMean)
  have hP := P.rate_le_causalTimingCapacity hq0 hq1
  rw [causalTimingCapacity_eq_capNats hq0 hq1] at hP
  have hI : P.mutualInfo ≤ capNats q * P.mean := (div_le_iff₀ hmP).mp hP
  have hClip : L.mutualInfo ≤ P.mutualInfo + H := by
    have h := L.mutualInfo_sub_physical_le hm hq0 hq1
    change L.mutualInfo - P.mutualInfo ≤ H at h
    linarith
  have hH : H ≤ ε * (1 - Real.log ε) + ε * Real.log (1 / q) := le_of_eq (by unfold H; ring)
  exact theorem5_exponential_error_step hq0 hq1 N hc0 hc1 (L.mean_ge_clippedAvailability hq0 hq1)
    (L.physicalMean_sub_le hm hq0 hq1) hI hClip (xGrid_pos hq1 _).le le_rfl hH

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``ClippedCausalLaw.mutualInfo_sub_physical_le, ``ClippedCausalLaw.rate_sub_physicalCapacity_le_delta] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
