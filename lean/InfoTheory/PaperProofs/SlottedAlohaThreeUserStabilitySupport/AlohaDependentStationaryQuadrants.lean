import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentArrivalEmpty
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge

/-! The covariance and ratio comparisons for a proper stationary
queue law with temporally dependent exogenous arrivals. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open MeasureTheory

local instance : MeasurableSpace (List AlohaQueuePair) := ⊤

/-- Construct the exact stationary quadrants from a joint slot law and
finite stationary block laws, allowing temporal arrival dependence. -/
theorem aloha_dependent_stationary_quadrant_record (P : Params3) (π : PMF AlohaQueuePair)
    (hB : P.Branch1 ∨ P.Branch2)
    (J : ℕ → PMF (AlohaQueuePair × List AlohaQueuePair))
    (hlen : ∀ n z, z ∈ (J n).support → z.2.length = n)
    (hstat : ∀ n k, k ≤ n →
      (J n).bind (fun z => (alohaAccessWord P n).map
        (fun B => alohaBlockState z.1 z.2 B k)) = π)
    (hqueue : ∀ n, (J n).map Prod.fst = π)
    (hInt : ∀ n, Integrable (fun z => ((z.2.map alohaQueueTotal).sum : ℝ)) (J n).toMeasure)
    (hmean : ∀ n, (∫ z, ((z.2.map alohaQueueTotal).sum : ℝ) ∂(J n).toMeasure) ≤
      n * (P.lam2 + P.lam3))
    (μ : Measure AlohaMomentSample) [IsProbabilityMeasure μ]
    (haccess : μ.map Prod.fst = alohaServiceMeasure P π)
    (hnext : μ.map alohaNextQueues = π.toMeasure)
    (h2 : Integrable (fun z => (z.2.1 : ℝ)) μ)
    (h3 : Integrable (fun z => (z.2.2 : ℝ)) μ)
    (hm2 : (∫ z, (z.2.1 : ℝ) ∂μ) = P.lam2)
    (hm3 : (∫ z, (z.2.2 : ℝ) ∂μ) = P.lam3) :
    ∃ S : StationaryQuadrants P,
      S.pi00 = π.toMeasure.real {(0, 0)} ∧
      S.pi10 = π.toMeasure.real alohaQuadrant10 ∧
      S.pi01 = π.toMeasure.real alohaQuadrant01 ∧
      S.pi11 = π.toMeasure.real alohaQuadrant11 ∧
      (0 < P.p1 →
        (S.mu1 < P.mu1Ind ↔ 0 < S.covI2I3) ∧ (S.mu1 ≤ P.mu1Ind ↔ 0 ≤ S.covI2I3)) ∧
      (P.Branch1 → (0 < S.covI2I3 ↔ S.pi10 / S.pi00 < P.q2Ind / (P.p2 - P.q2Ind))) ∧
      (P.Branch2 → (0 < S.covI2I3 ↔ S.pi01 / S.pi00 < P.q3Ind / (P.p3 - P.q3Ind))) := by
  have hsub : P.lam2 + P.lam3 < 1 := by
    rcases hB with hB1 | hB2
    · exact P.lam2_add_lam3_lt_one hB1
    · have h := P.swap23.lam2_add_lam3_lt_one (P.branch1_swap23.mpr hB2)
      simpa only [Params3.swap23, add_comm] using h
  have hempty := aloha_dependent_stationary_empty_mem_support P π (P.lam2 + P.lam3)
    (add_nonneg P.hlam2_pos.le P.hlam3_pos.le) hsub J hlen hstat hqueue hInt hmean
  have hb := aloha_stationary_joint_quadrant_rate_balance P π μ haccess hnext h2 h3 hm2 hm3
  let S : StationaryQuadrants P := {
    pi00 := π.toMeasure.real {(0, 0)}
    pi10 := π.toMeasure.real alohaQuadrant10
    pi01 := π.toMeasure.real alohaQuadrant01
    pi11 := π.toMeasure.real alohaQuadrant11
    hpi00_pos := by
      rw [measureReal_def, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      exact ENNReal.toReal_pos ((π.mem_support_iff _).mp hempty) (π.apply_ne_top _)
    hpi10_nonneg := measureReal_nonneg
    hpi01_nonneg := measureReal_nonneg
    hpi11_nonneg := measureReal_nonneg
    hsum := aloha_quadrants_total π
    hbal2 := hb.1
    hbal3 := hb.2 }
  exact ⟨S, rfl, rfl, rfl, rfl, fun hp => prop1_part3_cov_iff_mu1 hp hB S,
    fun hB1 => (prop1_part3_ratio_iff hB1 S).2.1,
    fun hB2 => (prop1_part3_ratio_iff_branch2 hB2 S).2.1⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_dependent_stationary_quadrant_record
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
