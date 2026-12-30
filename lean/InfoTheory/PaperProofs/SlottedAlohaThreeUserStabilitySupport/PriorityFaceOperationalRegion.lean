import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceRegion
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgEmptyStart

/-! Pointwise dominant-system region at the priority endpoint, with the
zero-rate axes interpreted by the stationary law reached from empty. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityZeroRatesEmpty (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) : Prop :=
  (priorityArrivalMean A2 = 0 → ∀ᵐ q ∂π.toMeasure, q.1 = 0) ∧
  (priorityArrivalMean A3 = 0 → ∀ᵐ q ∂π.toMeasure, q.2 = 0)

/-- The ordinary empty-start convergence theorem supplies the two
zero-rate emptiness facts at the priority endpoint. -/
theorem priority_zero_rates_empty_from_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ)
    (Qt At Dt : ℕ → Ω → Fin 2 → ℕ) (hQt : ∀ t, Measurable (Qt t))
    (hinit : ∀ᵐ z ∂μ, ∀ j, Qt 0 z j = 0)
    (hupdate : ∀ t, ∀ᵐ z ∂μ, ∀ j, Qt (t + 1) z j = Qt t z j - Dt t z j + At t z j)
    (hInt : ∀ t j, Integrable (fun z => (At t z j : ℝ)) μ)
    (hmean : ∀ t j, (∫ z, (At t z j : ℝ) ∂μ) =
      ![priorityArrivalMean A2, priorityArrivalMean A3] j)
    (hlim : Tendsto (fun t => alohaQueueLaw μ (Qt t)) atTop
      (𝓝 (alohaQueueLaw π.toMeasure (fun q : PriorityFaceQueues => ![q.1,q.2])))) :
    priorityZeroRatesEmpty π A2 A3 := by
  have hm : Measurable (fun q : PriorityFaceQueues => ![q.1,q.2]) := .of_discrete
  constructor
  · intro hzero
    have hf := aloha_zero_arrivals_empty_in_limit μ π.toMeasure Qt At Dt
      (fun q : PriorityFaceQueues => ![q.1,q.2]) hQt hm (0 : Fin 2)
      (hinit.mono fun _ h => h 0) (fun t => (hupdate t).mono fun _ h => h 0)
      (fun t => hInt t 0) (fun t => (hmean t 0).trans hzero) hlim
    exact hf
  · intro hzero
    have hf := aloha_zero_arrivals_empty_in_limit μ π.toMeasure Qt At Dt
      (fun q : PriorityFaceQueues => ![q.1,q.2]) hQt hm (1 : Fin 2)
      (hinit.mono fun _ h => h 1) (fun t => (hupdate t).mono fun _ h => h 1)
      (fun t => hInt t 1) (fun t => (hmean t 1).trans hzero) hlim
    exact hf

private theorem quadrant_null {π : PMF PriorityFaceQueues} (E : Set PriorityFaceQueues)
    {P : PriorityFaceQueues → Prop} (hP : ∀ᵐ q ∂π.toMeasure, P q)
    (hE : ∀ q ∈ E, ¬P q) : π.toMeasure.real E = 0 := by
  have hnull : π.toMeasure E = 0 :=
    measure_mono_null (fun q hq => hE q hq) (ae_iff.mp hP)
  simp [measureReal_def, hnull]

/-- On either zero-rate axis, the actual priority service together with
the two autonomous arrival rates is in the independent region. -/
theorem priority_face_axis_mem_hatLambda (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hz : priorityZeroRatesEmpty π A2 A3)
    (haxis : priorityArrivalMean A2 = 0 ∨ priorityArrivalMean A3 = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (hupper : lam ≤ priorityService P π) :
    priorityArrivalVector lam A2 A3 ∈ hatLambda (priorityAccessVector P) := by
  let c := (P.clear : ℝ)
  let p := (P.contend : ℝ)
  let q2 := π.toMeasure.real alohaQuadrant10
  let u := π.toMeasure.real alohaQuadrant01
  let q3 := p * u
  let v := π.toMeasure.real alohaQuadrant11
  have hp : 0 ≤ p := P.contend_pos.le
  have hq2 : 0 ≤ q2 := measureReal_nonneg
  have hq3 : 0 ≤ q3 := mul_nonneg hp measureReal_nonneg
  have hq2₁ : q2 ≤ 1 := measureReal_le_one
  have hq3p : q3 ≤ p := mul_le_of_le_one_right hp measureReal_le_one
  have hzero : v = 0 ∧ q2 * q3 = 0 := by
    rcases haxis with hz2 | hz3
    · have h := hz.1 hz2
      have hv : v = 0 := quadrant_null _ h fun q hq => Nat.ne_of_gt hq.1
      have ht : q2 = 0 := quadrant_null _ h fun q hq => Nat.ne_of_gt hq.1
      exact ⟨hv, by rw [ht, zero_mul]⟩
    · have h := hz.2 hz3
      have hv : v = 0 := quadrant_null _ h fun q hq => Nat.ne_of_gt hq.2
      have hu : u = 0 := quadrant_null _ h fun q hq => Nat.ne_of_gt hq.2
      exact ⟨hv, by simp [q3, hu]⟩
  obtain ⟨hbal2, hbal3⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  change priorityArrivalMean A2 = c * q2 + (c * (1-p)) * v at hbal2
  change priorityArrivalMean A3 = (c * p) * u at hbal3
  rw [hzero.1, mul_zero, add_zero] at hbal2
  have hbal3' : priorityArrivalMean A3 = c * q3 := by simpa [q3, mul_assoc] using hbal3
  have hsum : π.toMeasure.real {(0, 0)} + q2 + u = 1 := by
    have h := aloha_quadrants_total π
    change π.toMeasure.real {(0, 0)} + q2 + u + v = 1 at h
    simpa [hzero.1] using h
  have hserv : priorityService P π = (1 - c) * (1 - q2) * (1 - q3) := by
    change (1 - c) * (π.toMeasure.real {(0, 0)} + (1 - p) * u) = _
    have he : π.toMeasure.real {(0, 0)} + (1 - p) * u = (1 - q2) * (1 - q3) := by
      have hu : p * u = q3 := rfl
      nlinarith only [hsum, hu, hzero.2]
    rw [he]
    ring
  refine ⟨?_, ![1 - c, q2, q3], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hlam
    · exact integral_nonneg fun _ => Nat.cast_nonneg _
    · exact integral_nonneg fun _ => Nat.cast_nonneg _
  · intro i
    fin_cases i
    · exact ⟨sub_nonneg.mpr P.clear.property.2, le_rfl⟩
    · exact ⟨hq2, hq2₁⟩
    · exact ⟨hq3, hq3p⟩
  · intro i
    fin_cases i
    · change lam ≤ ![1 - c, q2, q3] 0 *
        ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]
      simpa [hserv, mul_assoc] using hupper
    · change priorityArrivalMean A2 ≤ ![1 - c, q2, q3] 1 *
        ∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)]
      have he : q2 * (1 - q3) = q2 := by nlinarith only [hzero.2]
      simp
      calc
        _ = c * q2 := hbal2
        _ ≤ q2 * (c * (1 - q3)) := by rw [mul_left_comm q2 c, he]
    · change priorityArrivalMean A3 ≤ ![1 - c, q2, q3] 2 *
        ∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      have he : q3 * (1 - q2) = q3 := by nlinarith only [hzero.2]
      simp
      calc
        _ = c * q3 := hbal3'
        _ ≤ q3 * (c * (1 - q2)) := by rw [mul_left_comm q3 c, he]

/-- The arrival family and its chosen stationary subsystem law on each
of the two autonomous rate coordinates. -/
structure PriorityRegionData where
  arrival2 : ℝ → ℝ → PMF ℕ
  arrival3 : ℝ → ℝ → PMF ℕ
  law : ℝ → ℝ → PMF PriorityFaceQueues

/-- The priority dominant region uses the pointwise actual service, a
stationary autonomous subsystem and zero-rate emptiness. -/
def priorityOperationalRegion (P : PriorityFaceAccess) (D : PriorityRegionData) :
    Set (Fin 3 → ℝ) :=
  {w |
    let A2 := D.arrival2 (w 1) (w 2)
    let A3 := D.arrival3 (w 1) (w 2)
    let π := D.law (w 1) (w 2)
    priorityInvariant P π A2 A3 ∧
    Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure ∧
    Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure ∧
    priorityZeroRatesEmpty π A2 A3 ∧
    w 1 = priorityArrivalMean A2 ∧ w 2 = priorityArrivalMean A3 ∧
    0 ≤ w 0 ∧ w 0 < priorityService P π}

theorem priority_operational_region_enclosure (P : PriorityFaceAccess) (D : PriorityRegionData) :
    priorityOperationalRegion P D ⊆ hatLambda (priorityAccessVector P) := by
  intro w hw
  let A2 := D.arrival2 (w 1) (w 2)
  let A3 := D.arrival3 (w 1) (w 2)
  let π := D.law (w 1) (w 2)
  obtain ⟨hinv, h2, h3, hz, hw2, hw3, hnonneg, hlt⟩ := hw
  have he : w = priorityArrivalVector (w 0) A2 A3 := by
    funext i
    fin_cases i
    · rfl
    · exact hw2
    · exact hw3
  have hp1 : (P.clear : ℝ) < 1 := by
    by_contra! hc
    have hc' : (P.clear : ℝ) = 1 := le_antisymm P.clear.property.2 hc
    have hs0 : priorityService P π = 0 := by simp [priorityService, hc']
    exact hnonneg.not_gt (hs0 ▸ hlt)
  rw [he]
  by_cases haxis : priorityArrivalMean A2 = 0 ∨ priorityArrivalMean A3 = 0
  · exact priority_face_axis_mem_hatLambda P π A2 A3 hinv h2 h3 hz haxis hnonneg hlt.le
  · have hpos2 : 0 < priorityArrivalMean A2 :=
      lt_of_le_of_ne (integral_nonneg fun _ => Nat.cast_nonneg _) (fun h => haxis (Or.inl h.symm))
    have hpos3 : 0 < priorityArrivalMean A3 :=
      lt_of_le_of_ne (integral_nonneg fun _ => Nat.cast_nonneg _) (fun h => haxis (Or.inr h.symm))
    exact priority_face_mem_hatLambda P π A2 A3 hinv h2 h3 hpos2 hpos3 hnonneg
      (hlt.trans (priority_face_strict_service P π A2 A3 hinv h2 h3 hpos2 hpos3 hp1)).le

/-- A single positive stable slice gives a strict global enclosure
for the operational dominant region at its fixed priority accesses. -/
theorem priority_operational_strict_regions (P : PriorityFaceAccess) (D : PriorityRegionData)
    {lam2 lam3 : ℝ} (hpos2 : 0 < lam2) (hpos3 : 0 < lam3)
    (hmean2 : priorityArrivalMean (D.arrival2 lam2 lam3) = lam2)
    (hmean3 : priorityArrivalMean (D.arrival3 lam2 lam3) = lam3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) (D.arrival2 lam2 lam3).toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) (D.arrival3 lam2 lam3).toMeasure)
    (hinv : priorityInvariant P (D.law lam2 lam3) (D.arrival2 lam2 lam3) (D.arrival3 lam2 lam3))
    (hp1 : (P.clear : ℝ) < 1) :
    priorityOperationalRegion P D ⊂ hatLambda (priorityAccessVector P) ∧
    priorityOperationalRegion P D ⊂ regionM 3 := by
  apply priority_face_strict_regions P (D.law lam2 lam3) (D.arrival2 lam2 lam3) (D.arrival3 lam2 lam3)
    hinv h2 h3
    (by simpa [hmean2] using hpos2) (by simpa [hmean3] using hpos3) hp1 _ (priority_operational_region_enclosure P D)
  intro lam hw
  obtain ⟨_, _, _, _, _, _, _, h⟩ := hw
  change lam < priorityService P (D.law (priorityArrivalMean (D.arrival2 lam2 lam3))
    (priorityArrivalMean (D.arrival3 lam2 lam3))) at h
  rw [hmean2, hmean3] at h
  exact h.le

open Lean Elab Command in
run_cmd do
  for n in [``priorityZeroRatesEmpty, ``priority_zero_rates_empty_from_limit,
      ``priority_face_axis_mem_hatLambda, ``PriorityRegionData, ``priorityOperationalRegion,
      ``priority_operational_region_enclosure, ``priority_operational_strict_regions] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
