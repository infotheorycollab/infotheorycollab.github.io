import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQueueRateBalance
import Lean.Util.CollectAxioms

/-! Stationary rate balance using bounded queue truncations. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem aloha_slot_rate_for_coordinate (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (coord : ℕ × ℕ → ℕ) (A D : AlohaMomentSample → ℝ)
    (hA : Integrable A (alohaMomentMeasure P π A2 A3)) (hD : Integrable D (alohaMomentMeasure P π A2 A3))
    (hupdate : ∀ z, (coord (alohaNextQueues z) : ℝ) = (coord z.1.1 : ℝ) - D z + A z) :
    (∫ z, D z ∂alohaMomentMeasure P π A2 A3) = ∫ z, A z ∂alohaMomentMeasure P π A2 A3 := by
  let μ := alohaMomentMeasure P π A2 A3
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure).prod (A2.toMeasure.prod A3.toMeasure)))
  let Q := fun z : AlohaMomentSample => coord z.1.1
  let Qnext := fun z : AlohaMomentSample => coord (alohaNextQueues z)
  have hnext := aloha_slot_measure_map P π A2 A3
  have hpre : μ.map (fun z : AlohaMomentSample => z.1.1) = π.toMeasure := by
    have hserv : MeasurePreserving Prod.fst μ (alohaServiceMeasure P π) := measurePreserving_fst
    have hqueue : MeasurePreserving Prod.fst (alohaServiceMeasure P π) π.toMeasure := measurePreserving_fst
    exact (hqueue.comp hserv).map_eq
  have hstat : μ.map Qnext = μ.map Q := by
    have hc : Measurable coord := .of_discrete
    have hslot : Measurable alohaNextQueues := .of_discrete
    have hqueue : Measurable (fun z : AlohaMomentSample => z.1.1) := .of_discrete
    change μ.map (coord ∘ alohaNextQueues) = μ.map (coord ∘ fun z : AlohaMomentSample => z.1.1)
    rw [← Measure.map_map hc hslot, ← Measure.map_map hc hqueue, hpre]
    rw [show μ.map alohaNextQueues = π.toMeasure from hnext.trans (congrArg PMF.toMeasure hinv)]
  apply stationary_nat_queue_rate_balance μ Q Qnext A D
    Measurable.of_discrete Measurable.of_discrete hstat hA hD
  exact ae_of_all _ hupdate

/-- Invariance under the actual access-bit transition equates mean departures
and arrivals for both queues. Only the arrivals need finite means. -/
theorem aloha_invariant_arrival_departure_balance (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure) :
    (∫ z, alohaDepartureIndicator 1 z.1 ∂alohaMomentMeasure P π A2 A3) = ∫ n : ℕ, (n : ℝ) ∂A2.toMeasure ∧
    (∫ z, alohaDepartureIndicator 2 z.1 ∂alohaMomentMeasure P π A2 A3) = ∫ n : ℕ, (n : ℝ) ∂A3.toMeasure := by
  let μ := alohaMomentMeasure P π A2 A3
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((alohaServiceMeasure P π).prod (A2.toMeasure.prod A3.toMeasure)))
  have ha : MeasurePreserving Prod.snd μ (A2.toMeasure.prod A3.toMeasure) := measurePreserving_snd
  have ha2 : MeasurePreserving Prod.fst (A2.toMeasure.prod A3.toMeasure) A2.toMeasure := measurePreserving_fst
  have ha3 : MeasurePreserving Prod.snd (A2.toMeasure.prod A3.toMeasure) A3.toMeasure := measurePreserving_snd
  have hD (d : Fin 3) : Integrable (fun z => alohaDepartureIndicator d z.1) μ := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num
  have hbal2 := aloha_slot_rate_for_coordinate P π A2 A3 hinv Prod.fst
    (fun z => (z.2.1 : ℝ)) (fun z => alohaDepartureIndicator 1 z.1)
    ((ha2.comp ha).integrable_comp_of_integrable h2) (hD 1) (fun z => (aloha_next_queues_real z).1)
  have hbal3 := aloha_slot_rate_for_coordinate P π A2 A3 hinv Prod.snd
    (fun z => (z.2.2 : ℝ)) (fun z => alohaDepartureIndicator 2 z.1)
    ((ha3.comp ha).integrable_comp_of_integrable h3) (hD 2) (fun z => (aloha_next_queues_real z).2)
  constructor
  · rw [hbal2, alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => (a.1 : ℝ)),
      integral_fun_fst (fun a : ℕ => (a : ℝ))]
    simp [probReal_univ]
  · rw [hbal3, alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => (a.2 : ℝ)),
      integral_fun_snd (fun a : ℕ => (a : ℝ))]
    simp [probReal_univ]

/-- The queue occupancy sets used in the stationary rate balance. -/
def alohaQuadrant10 : Set (ℕ × ℕ) := {q | 0 < q.1 ∧ q.2 = 0}

def alohaQuadrant01 : Set (ℕ × ℕ) := {q | q.1 = 0 ∧ 0 < q.2}

def alohaQuadrant11 : Set (ℕ × ℕ) := {q | 0 < q.1 ∧ 0 < q.2}

/-- The mean departures from the two ordinary queues under the independent
access-bit law, expressed in terms of their stationary quadrant masses. -/
theorem aloha_quadrant_departure_means (P : Params3) (π : PMF (ℕ × ℕ)) :
    (∫ z, alohaDepartureIndicator 1 z ∂alohaServiceMeasure P π) =
      P.r2 * π.toMeasure.real alohaQuadrant10 + P.s2 * π.toMeasure.real alohaQuadrant11 ∧
    (∫ z, alohaDepartureIndicator 2 z ∂alohaServiceMeasure P π) =
      P.r3 * π.toMeasure.real alohaQuadrant01 + P.s3 * π.toMeasure.real alohaQuadrant11 := by
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  have hI (d : Fin 3) : Integrable (fun z => alohaDepartureIndicator d z) (alohaServiceMeasure P π) := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num
  have hmean (d : Fin 3) : (∫ z, alohaDepartureIndicator d z ∂alohaServiceMeasure P π) =
      ∫ q, (alohaDepartureLaw P q d).toReal ∂π.toMeasure := by
    simpa only [one_mul] using (aloha_weighted_departure_moment P π d (fun _ => 1)
      (by simpa only [one_mul] using hI d))
  have h2 (q : ℕ × ℕ) : (alohaDepartureLaw P q 1).toReal =
      P.r2 * alohaQuadrant10.indicator 1 q + P.s2 * alohaQuadrant11.indicator 1 q := by
    change (ENNReal.ofReal (alohaDepartureProb2 P q)).toReal = _
    by_cases hq2 : q.1 = 0 <;> by_cases hq3 : q.2 = 0 <;>
      simp [alohaDepartureProb2, alohaQuadrant10, alohaQuadrant11, hq2, hq3, Nat.pos_iff_ne_zero,
        Set.indicator_apply, ENNReal.toReal_ofReal, P.r2_pos.le, P.s2_pos.le]
  have h3 (q : ℕ × ℕ) : (alohaDepartureLaw P q 2).toReal =
      P.r3 * alohaQuadrant01.indicator 1 q + P.s3 * alohaQuadrant11.indicator 1 q := by
    change (ENNReal.ofReal (alohaDepartureProb3 P q)).toReal = _
    by_cases hq2 : q.1 = 0 <;> by_cases hq3 : q.2 = 0 <;>
      simp [alohaDepartureProb3, alohaQuadrant01, alohaQuadrant11, hq2, hq3, Nat.pos_iff_ne_zero,
        Set.indicator_apply, ENNReal.toReal_ofReal, P.r3_pos.le, P.s3_pos.le]
  have h10 : MeasurableSet alohaQuadrant10 := .of_discrete
  have h01 : MeasurableSet alohaQuadrant01 := .of_discrete
  have h11 : MeasurableSet alohaQuadrant11 := .of_discrete
  have hInt (S : Set (ℕ × ℕ)) (hS : MeasurableSet S) (a : ℝ) :
      Integrable (fun q => a * S.indicator 1 q) π.toMeasure :=
    ((integrable_const (1 : ℝ)).indicator hS).const_mul a
  constructor
  · rw [hmean 1]
    simp_rw [h2]
    rw [integral_add (hInt _ h10 _) (hInt _ h11 _), integral_const_mul, integral_const_mul,
      integral_indicator_one h10, integral_indicator_one h11]
  · rw [hmean 2]
    simp_rw [h3]
    rw [integral_add (hInt _ h01 _) (hInt _ h11 _), integral_const_mul, integral_const_mul,
      integral_indicator_one h01, integral_indicator_one h11]

/-- The stationary quadrant rate equations of the dominant two-queue subsystem,
with the quadrant probabilities computed from the invariant queue PMF. -/
theorem aloha_stationary_quadrant_rate_balance (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    P.a2 = P.p2 * (π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 ∧
    P.a3 = P.p3 * (π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 := by
  have hb := aloha_invariant_arrival_departure_balance P π A2 A3 hinv h2 h3
  have hd := aloha_quadrant_departure_means P π
  have hr2 : P.r2 * π.toMeasure.real alohaQuadrant10 + P.s2 * π.toMeasure.real alohaQuadrant11 = P.lam2 :=
    hd.1.symm.trans (by simpa [alohaMomentMeasure, integral_fun_fst, probReal_univ, hm2] using hb.1)
  have hr3 : P.r3 * π.toMeasure.real alohaQuadrant01 + P.s3 * π.toMeasure.real alohaQuadrant11 = P.lam3 :=
    hd.2.symm.trans (by simpa [alohaMomentMeasure, integral_fun_fst, probReal_univ, hm3] using hb.2)
  constructor
  · unfold Params3.a2
    apply (div_eq_iff P.q1_pos.ne').mpr
    unfold Params3.r2 Params3.s2 at hr2
    linear_combination -hr2
  · unfold Params3.a3
    apply (div_eq_iff P.q1_pos.ne').mpr
    unfold Params3.r3 Params3.s3 at hr3
    linear_combination -hr3

open Lean Elab Command in
run_cmd do
  for n in [``aloha_invariant_arrival_departure_balance, ``aloha_quadrant_departure_means,
      ``aloha_stationary_quadrant_rate_balance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
