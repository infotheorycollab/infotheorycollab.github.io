import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.QueueRateBalance
import Lean.Util.CollectAxioms

/-! Stationary rate balance allows temporal dependence in the arrivals.
The slot needs independent access bits and equal queue marginals before
and after the slot. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- Both quadrant balances hold for any joint law of incumbent queues,
current access bits, and arrivals with stationary queue marginals and the
specified independent access marginal. No queue-length moment is used. -/
theorem aloha_stationary_joint_quadrant_rate_balance_of_means (P : Params3) (π : PMF (ℕ × ℕ))
    (μ : Measure AlohaMomentSample) [IsProbabilityMeasure μ]
    (haccess : μ.map Prod.fst = alohaServiceMeasure P π)
    (hnext : μ.map alohaNextQueues = π.toMeasure)
    (h2 : Integrable (fun z => (z.2.1 : ℝ)) μ)
    (h3 : Integrable (fun z => (z.2.2 : ℝ)) μ)
    {lam2 lam3 : ℝ} (hm2 : (∫ z, (z.2.1 : ℝ) ∂μ) = lam2)
    (hm3 : (∫ z, (z.2.2 : ℝ) ∂μ) = lam3) :
    lam2 / P.q1 = P.p2 * (π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 ∧
    lam3 / P.q1 = P.p3 * (π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 := by
  have hsrv : MeasurePreserving Prod.fst μ (alohaServiceMeasure P π) :=
    ⟨Measurable.of_discrete, haccess⟩
  have hq : MeasurePreserving Prod.fst (alohaServiceMeasure P π) π.toMeasure := measurePreserving_fst
  have hpre : μ.map (fun z : AlohaMomentSample => z.1.1) = π.toMeasure :=
    (hq.comp hsrv).map_eq
  have hstat (coord : ℕ × ℕ → ℕ) :
      μ.map (fun z => coord (alohaNextQueues z)) = μ.map (fun z : AlohaMomentSample => coord z.1.1) := by
    change μ.map (coord ∘ alohaNextQueues) =
      μ.map (coord ∘ fun z : AlohaMomentSample => z.1.1)
    have hc : Measurable coord := .of_discrete
    have hs : Measurable alohaNextQueues := .of_discrete
    have hq' : Measurable (fun z : AlohaMomentSample => z.1.1) := .of_discrete
    rw [← Measure.map_map hc hs, ← Measure.map_map hc hq', hnext, hpre]
  have hD (d : Fin 3) : Integrable (fun z => alohaDepartureIndicator d z.1) μ := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num
  have hμD (d : Fin 3) :
      (∫ z, alohaDepartureIndicator d z.1 ∂μ) =
        ∫ w, alohaDepartureIndicator d w ∂alohaServiceMeasure P π := by
    rw [← haccess, integral_map measurable_fst.aemeasurable
      (Measurable.of_discrete : Measurable (alohaDepartureIndicator d)).aestronglyMeasurable]
  have hbal2 := stationary_nat_queue_rate_balance μ
    (fun z => z.1.1.1) (fun z => (alohaNextQueues z).1)
    (fun z => (z.2.1 : ℝ)) (fun z => alohaDepartureIndicator 1 z.1)
    Measurable.of_discrete Measurable.of_discrete (hstat Prod.fst) h2 (hD 1)
    (ae_of_all _ fun z => (aloha_next_queues_real z).1)
  have hbal3 := stationary_nat_queue_rate_balance μ
    (fun z => z.1.1.2) (fun z => (alohaNextQueues z).2)
    (fun z => (z.2.2 : ℝ)) (fun z => alohaDepartureIndicator 2 z.1)
    Measurable.of_discrete Measurable.of_discrete (hstat Prod.snd) h3 (hD 2)
    (ae_of_all _ fun z => (aloha_next_queues_real z).2)
  obtain ⟨hd2, hd3⟩ := aloha_quadrant_departure_means P π
  rw [hμD, hd2, hm2] at hbal2
  rw [hμD, hd3, hm3] at hbal3
  constructor
  · apply (div_eq_iff P.q1_pos.ne').mpr
    unfold Params3.r2 Params3.s2 at hbal2
    linear_combination -hbal2
  · apply (div_eq_iff P.q1_pos.ne').mpr
    unfold Params3.r3 Params3.s3 at hbal3
    linear_combination -hbal3

/-- The positive-rate parameter specialization of the stationary joint balance. -/
theorem aloha_stationary_joint_quadrant_rate_balance (P : Params3) (π : PMF (ℕ × ℕ))
    (μ : Measure AlohaMomentSample) [IsProbabilityMeasure μ]
    (haccess : μ.map Prod.fst = alohaServiceMeasure P π)
    (hnext : μ.map alohaNextQueues = π.toMeasure)
    (h2 : Integrable (fun z => (z.2.1 : ℝ)) μ)
    (h3 : Integrable (fun z => (z.2.2 : ℝ)) μ)
    (hm2 : (∫ z, (z.2.1 : ℝ) ∂μ) = P.lam2)
    (hm3 : (∫ z, (z.2.2 : ℝ) ∂μ) = P.lam3) :
    P.a2 = P.p2 * (π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 ∧
    P.a3 = P.p3 * (π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11 :=
  aloha_stationary_joint_quadrant_rate_balance_of_means P π μ haccess hnext h2 h3 hm2 hm3

open Lean Elab Command in
run_cmd do
  for n in [``aloha_stationary_joint_quadrant_rate_balance_of_means,
      ``aloha_stationary_joint_quadrant_rate_balance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
