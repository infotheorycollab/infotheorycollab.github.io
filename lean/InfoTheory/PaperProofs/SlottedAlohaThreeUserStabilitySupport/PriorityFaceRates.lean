import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceModel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.QueueRateBalance
import Mathlib.MeasureTheory.Integral.Prod

/-! Stationary rate balance at the actual probability-one access endpoint. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityArrivalMean (A : PMF ℕ) : ℝ := ∫ n, (n : ℝ) ∂A.toMeasure

private theorem departure2_bound (q : PriorityFaceQueues) (b : PriorityFaceBits) :
    ‖(priorityDeparture2 q b : ℝ)‖ ≤ 1 := by
  unfold priorityDeparture2
  split_ifs <;> norm_num

private theorem departure3_bound (q : PriorityFaceQueues) (b : PriorityFaceBits) :
    ‖(priorityDeparture3 q b : ℝ)‖ ≤ 1 := by
  unfold priorityDeparture3
  split_ifs <;> norm_num

private theorem next2_real (z : PriorityFaceSample) :
    ((priorityNextQueues z).1 : ℝ) =
      (z.1.1 : ℝ) - (priorityDeparture2 z.1 z.2.1 : ℝ) + (z.2.2.1 : ℝ) := by
  have hb : priorityDeparture2 z.1 z.2.1 ≤ z.1.1 := by
    unfold priorityDeparture2
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.mpr h.2.1
    · exact Nat.zero_le _
  simp [priorityNextQueues, priorityPostService, Nat.cast_sub hb]

private theorem next3_real (z : PriorityFaceSample) :
    ((priorityNextQueues z).2 : ℝ) =
      (z.1.2 : ℝ) - (priorityDeparture3 z.1 z.2.1 : ℝ) + (z.2.2.2 : ℝ) := by
  have hb : priorityDeparture3 z.1 z.2.1 ≤ z.1.2 := by
    unfold priorityDeparture3
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.mpr h.2.2.2
    · exact Nat.zero_le _
  simp [priorityNextQueues, priorityPostService, Nat.cast_sub hb]

private theorem priority_coordinate_balance (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (coord : PriorityFaceQueues → ℕ) (A D : PriorityFaceSample → ℝ)
    (hA : Integrable A (prioritySlotMeasure P π A2 A3))
    (hD : Integrable D (prioritySlotMeasure P π A2 A3))
    (hupdate : ∀ z, (coord (priorityNextQueues z) : ℝ) = (coord z.1 : ℝ) - D z + A z) :
    (∫ z, D z ∂prioritySlotMeasure P π A2 A3) = ∫ z, A z ∂prioritySlotMeasure P π A2 A3 := by
  let μ := prioritySlotMeasure P π A2 A3
  have hpre : μ.map Prod.fst = π.toMeasure :=
    (measurePreserving_fst (μ := π.toMeasure)
      (ν := (priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure))).map_eq
  have hc : Measurable coord := .of_discrete
  have hn : Measurable priorityNextQueues := .of_discrete
  have hstat : μ.map (coord ∘ priorityNextQueues) = μ.map (coord ∘ Prod.fst) := by
    rw [← Measure.map_map hc hn, ← Measure.map_map hc measurable_fst, hpre]
    rw [show μ.map priorityNextQueues = π.toMeasure from hinv]
  exact stationary_nat_queue_rate_balance μ (coord ∘ Prod.fst) (coord ∘ priorityNextQueues)
    A D .of_discrete .of_discrete hstat hA hD (ae_of_all _ hupdate)

/-- Invariance equates the two departure and arrival means with only the
arrival moment assumptions required for the priority endpoint. -/
theorem priority_invariant_departure_balance (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure) :
    (∫ z, (priorityDeparture2 z.1 z.2.1 : ℝ) ∂prioritySlotMeasure P π A2 A3) =
      priorityArrivalMean A2 ∧
    (∫ z, (priorityDeparture3 z.1 z.2.1 : ℝ) ∂prioritySlotMeasure P π A2 A3) =
      priorityArrivalMean A3 := by
  let μ := prioritySlotMeasure P π A2 A3
  let M := A2.toMeasure.prod A3.toMeasure
  have ht : MeasurePreserving Prod.snd μ ((priorityAccessMeasure P).prod M) :=
    measurePreserving_snd
  have ha : MeasurePreserving Prod.snd ((priorityAccessMeasure P).prod M) M :=
    measurePreserving_snd
  have ha2 : MeasurePreserving Prod.fst M A2.toMeasure := measurePreserving_fst
  have ha3 : MeasurePreserving Prod.snd M A3.toMeasure := measurePreserving_snd
  have hbal2 := priority_coordinate_balance P π A2 A3 hinv Prod.fst
    (fun z => (z.2.2.1 : ℝ)) (fun z => (priorityDeparture2 z.1 z.2.1 : ℝ))
    ((ha2.comp (ha.comp ht)).integrable_comp_of_integrable h2)
    (priority_integrable_bound μ fun z => departure2_bound z.1 z.2.1) next2_real
  have hbal3 := priority_coordinate_balance P π A2 A3 hinv Prod.snd
    (fun z => (z.2.2.2 : ℝ)) (fun z => (priorityDeparture3 z.1 z.2.1 : ℝ))
    ((ha3.comp (ha.comp ht)).integrable_comp_of_integrable h3)
    (priority_integrable_bound μ fun z => departure3_bound z.1 z.2.1) next3_real
  constructor
  · rw [hbal2, prioritySlotMeasure, integral_fun_snd (fun a : PriorityFaceBits × PriorityFaceQueues => (a.2.1 : ℝ)),
      integral_fun_snd (fun a : PriorityFaceQueues => (a.1 : ℝ)),
      integral_fun_fst (fun n : ℕ => (n : ℝ))]
    simp [priorityArrivalMean, probReal_univ]
  · rw [hbal3, prioritySlotMeasure, integral_fun_snd (fun a : PriorityFaceBits × PriorityFaceQueues => (a.2.2 : ℝ)),
      integral_fun_snd (fun a : PriorityFaceQueues => (a.2 : ℝ)),
      integral_fun_snd (fun n : ℕ => (n : ℝ))]
    simp [priorityArrivalMean, probReal_univ]

private theorem priority_mean_departure2 (P : PriorityFaceAccess) (q : PriorityFaceQueues) :
    (∫ b, (priorityDeparture2 q b : ℝ) ∂priorityAccessMeasure P) =
      (P.clear : ℝ) * alohaQuadrant10.indicator 1 q +
        ((P.clear : ℝ) * (1 - (P.contend : ℝ))) * alohaQuadrant11.indicator 1 q := by
  unfold priorityAccessMeasure
  rw [integral_prod _ (priority_integrable_bound (priorityAccessMeasure P) (departure2_bound q))]
  simp_rw [priority_integral_bits]
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [priorityDeparture2, alohaQuadrant10, alohaQuadrant11, h2, h3,
      Nat.pos_iff_ne_zero, Set.indicator]

private theorem priority_mean_departure3 (P : PriorityFaceAccess) (q : PriorityFaceQueues) :
    (∫ b, (priorityDeparture3 q b : ℝ) ∂priorityAccessMeasure P) =
      ((P.clear : ℝ) * (P.contend : ℝ)) * alohaQuadrant01.indicator 1 q := by
  unfold priorityAccessMeasure
  rw [integral_prod _ (priority_integrable_bound (priorityAccessMeasure P) (departure3_bound q))]
  simp_rw [priority_integral_bits]
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [priorityDeparture3, alohaQuadrant01, h2, h3, Nat.pos_iff_ne_zero, Set.indicator]

/-- In the priority model the two exact rate equations are
λ₂ = q₁ π₁₀ + q₁(1-p₃) π₁₁ and λ₃ = q₁ p₃ π₀₁. -/
theorem priority_stationary_quadrant_rates (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure) :
    priorityArrivalMean A2 = (P.clear : ℝ) * π.toMeasure.real alohaQuadrant10 +
      ((P.clear : ℝ) * (1 - (P.contend : ℝ))) * π.toMeasure.real alohaQuadrant11 ∧
    priorityArrivalMean A3 =
      ((P.clear : ℝ) * (P.contend : ℝ)) * π.toMeasure.real alohaQuadrant01 := by
  let μ := prioritySlotMeasure P π A2 A3
  let ν := (priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)
  have hInt (S : Set PriorityFaceQueues) (c : ℝ) :
      Integrable (fun q => c * S.indicator 1 q) π.toMeasure :=
    ((integrable_const (1 : ℝ)).indicator .of_discrete).const_mul c
  obtain ⟨hbal2, hbal3⟩ := priority_invariant_departure_balance P π A2 A3 hinv h2 h3
  constructor
  · rw [← hbal2, prioritySlotMeasure,
      integral_prod _ (priority_integrable_bound μ fun z => departure2_bound z.1 z.2.1)]
    have hmean (q : PriorityFaceQueues) :
        (∫ z, (priorityDeparture2 q z.1 : ℝ) ∂ν) =
          (P.clear : ℝ) * alohaQuadrant10.indicator 1 q +
            ((P.clear : ℝ) * (1 - (P.contend : ℝ))) * alohaQuadrant11.indicator 1 q := by
      change (∫ z, (priorityDeparture2 q z.1 : ℝ)
        ∂(priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)) = _
      rw [integral_fun_fst (fun b : PriorityFaceBits => (priorityDeparture2 q b : ℝ)),
        probReal_univ, one_smul, priority_mean_departure2]
    change (∫ q, (∫ z, (priorityDeparture2 q z.1 : ℝ) ∂ν) ∂π.toMeasure) = _
    simp_rw [hmean]
    rw [integral_add (hInt _ _) (hInt _ _), integral_const_mul, integral_const_mul,
      integral_indicator_one .of_discrete, integral_indicator_one .of_discrete]
  · rw [← hbal3, prioritySlotMeasure,
      integral_prod _ (priority_integrable_bound μ fun z => departure3_bound z.1 z.2.1)]
    have hmean (q : PriorityFaceQueues) :
        (∫ z, (priorityDeparture3 q z.1 : ℝ) ∂ν) =
          ((P.clear : ℝ) * (P.contend : ℝ)) * alohaQuadrant01.indicator 1 q := by
      change (∫ z, (priorityDeparture3 q z.1 : ℝ)
        ∂(priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)) = _
      rw [integral_fun_fst (fun b : PriorityFaceBits => (priorityDeparture3 q b : ℝ)),
        probReal_univ, one_smul, priority_mean_departure3]
    change (∫ q, (∫ z, (priorityDeparture3 q z.1 : ℝ) ∂ν) ∂π.toMeasure) = _
    simp_rw [hmean]
    rw [integral_const_mul, integral_indicator_one .of_discrete]

open Lean Elab Command in
run_cmd do
  for n in [``priorityArrivalMean, ``priority_invariant_departure_balance,
      ``priority_stationary_quadrant_rates] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
