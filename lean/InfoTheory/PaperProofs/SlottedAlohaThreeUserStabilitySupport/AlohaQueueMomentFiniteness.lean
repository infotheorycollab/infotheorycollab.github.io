import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryDriftMoment
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaCubicDrift
import Lean.Util.CollectAxioms

/-! In the region where both queues have arrival rates below their service
rates with a persistent opponent, finite third arrival moments imply finite
stationary second moments for the actual slot law. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private abbrev SlotNoise := (Bool × Bool × Bool) × (ℕ × ℕ)

private theorem departure_mean_given_queues (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (∫ b, alohaDepartureIndicator d (q, b) ∂(alohaAccessBitsLaw P).toMeasure) =
      (alohaDepartureLaw P q d).toReal := by
  let ρ := PMF.pure q
  let μ := alohaServiceMeasure P ρ
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (ρ.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  have hi : Integrable (fun z => alohaDepartureIndicator d z) μ := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num
  have he := aloha_weighted_departure_moment P ρ d (fun _ => 1)
    (by simpa only [one_mul] using hi)
  simp only [one_mul] at he
  have hρ : ρ.toMeasure = Measure.dirac q := PMF.toMeasure_pure q
  rw [alohaServiceMeasure, integral_prod _ hi, hρ, integral_dirac, integral_dirac] at he
  exact he

private theorem stationary_aloha_coordinate_square (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (coordinate arrival : ℕ × ℕ → ℕ) (d : Fin 3) {lam service : ℝ} (hgap : lam < service)
    (hthird : Integrable (fun a : ℕ × ℕ => (arrival a : ℝ)^3) (A2.toMeasure.prod A3.toMeasure))
    (hmean : (∫ a : ℕ × ℕ, (arrival a : ℝ) ∂A2.toMeasure.prod A3.toMeasure) = lam)
    (hfloor : ∀ q, 0 < coordinate q → service ≤ (alohaDepartureLaw P q d).toReal)
    (hupdate : ∀ z : AlohaMomentSample, (coordinate (alohaNextQueues z) : ℝ) =
      (coordinate z.1.1 : ℝ) - alohaDepartureIndicator d z.1 + arrival z.2) :
    Integrable (fun q => (coordinate q : ℝ)^2) π.toMeasure := by
  let ν : Measure SlotNoise := (alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure ((alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)))
  let step := fun z : (ℕ × ℕ) × SlotNoise => alohaNextQueues ((z.1, z.2.1), z.2.2)
  let third := ∫ u : SlotNoise, ((arrival u.2 : ℝ)+1)^3 ∂ν
  let second := ∫ u : SlotNoise, ((arrival u.2 : ℝ)+1)^2 ∂ν
  have hgap₀ : 0 < service-lam := sub_pos.mpr hgap
  have hC : 0 ≤ third + 9*second^2/(4*(service-lam)) := by
    have ht : 0 ≤ third := integral_nonneg fun z => by positivity
    positivity
  have hstat : (π.toMeasure.prod ν).map step = π.toMeasure := by
    have ha := measurePreserving_prodAssoc π.toMeasure (alohaAccessBitsLaw P).toMeasure
      (A2.toMeasure.prod A3.toMeasure)
    have hmap : (alohaMomentMeasure P π A2 A3).map MeasurableEquiv.prodAssoc = π.toMeasure.prod ν := ha.map_eq
    rw [← hmap, Measure.map_map Measurable.of_discrete MeasurableEquiv.prodAssoc.measurable]
    change (alohaMomentMeasure P π A2 A3).map alohaNextQueues = π.toMeasure
    rw [aloha_slot_measure_map, hinv]
  have hp : MeasurePreserving Prod.snd ν (A2.toMeasure.prod A3.toMeasure) := measurePreserving_snd
  have ha₃ : Integrable (fun z : SlotNoise => (arrival z.2 : ℝ)^3) ν :=
    hp.integrable_comp_of_integrable hthird
  have hμ : (∫ z : SlotNoise, (arrival z.2 : ℝ) ∂ν) = lam := by
    change (∫ z : SlotNoise, (arrival z.2 : ℝ)
      ∂(alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)) = lam
    rw [integral_fun_snd (fun a : ℕ × ℕ => (arrival a : ℝ)), probReal_univ, one_smul, hmean]
  have hcubic (q : ℕ × ℕ) :=
    aloha_cubic_conditional_drift ν (fun z => arrival z.2) ha₃ hgap hμ (coordinate q)
      (fun z => alohaDepartureIndicator d (q, z.1))
      (fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num)
      (fun hq => by
        change service ≤ ∫ z : SlotNoise, alohaDepartureIndicator d (q, z.1)
          ∂(alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)
        rw [integral_fun_fst (fun b => alohaDepartureIndicator d (q, b)),
          probReal_univ, one_smul, departure_mean_given_queues]
        exact hfloor q hq)
      (fun z => (hupdate ((q,z.1),z.2)) ▸ Nat.cast_nonneg (coordinate (alohaNextQueues ((q,z.1),z.2))))
  have hcast (q : ℕ × ℕ) (u : SlotNoise) :
      (coordinate (step (q,u)) : ℝ) = (coordinate q : ℝ) -
        alohaDepartureIndicator d (q,u.1) + arrival u.2 := hupdate ((q,u.1),u.2)
  have hwv (q : ℕ × ℕ) : (coordinate q)^2 ≤ (coordinate q)^3 := by
    by_cases h : coordinate q = 0
    · simp [h]
    · exact pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr h) (by decide)
  have h := stationary_integrable_of_drift π.toMeasure ν step
    (fun q => (coordinate q)^3) (fun q => (coordinate q)^2) hwv hC hgap₀ hstat
    (fun q => by simpa only [Nat.cast_pow, hcast] using (hcubic q).1)
    (fun q => by simpa only [Nat.cast_pow, hcast, third, second] using (hcubic q).2)
  simpa only [Nat.cast_pow] using h

/-- Finite third arrival moments give finite queue second moments in the
simultaneous persistent-opponent service region. -/
theorem aloha_stationary_square_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hload2 : P.lam2 < P.s2) (hload3 : P.lam3 < P.s3) :
    Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2) π.toMeasure ∧
      Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)^2) π.toMeasure := by
  have hpres2 : MeasurePreserving Prod.fst (A2.toMeasure.prod A3.toMeasure) A2.toMeasure := measurePreserving_fst
  have hpres3 : MeasurePreserving Prod.snd (A2.toMeasure.prod A3.toMeasure) A3.toMeasure := measurePreserving_snd
  constructor
  · apply stationary_aloha_coordinate_square P π A2 A3 hinv Prod.fst Prod.fst 1 hload2
      (hpres2.integrable_comp_of_integrable hA2) _ _ (fun z => (aloha_next_queues_real z).1)
    · rw [integral_fun_fst (fun n : ℕ => (n : ℝ)), probReal_univ, one_smul, hm2]
    · intro q hq
      change P.s2 ≤ (ENNReal.ofReal (alohaDepartureProb2 P q)).toReal
      have hr : P.s2 ≤ P.r2 := by
        unfold Params3.s2 Params3.r2
        nlinarith only [mul_nonneg (mul_nonneg P.q1_pos.le P.hp2_pos.le) P.hp3_pos.le]
      by_cases h : q.2 = 0
      · simpa [alohaDepartureProb2, hq.ne', h, ENNReal.toReal_ofReal P.r2_pos.le] using hr
      · simp [alohaDepartureProb2, hq.ne', h, ENNReal.toReal_ofReal P.s2_pos.le]
  · apply stationary_aloha_coordinate_square P π A2 A3 hinv Prod.snd Prod.snd 2 hload3
      (hpres3.integrable_comp_of_integrable hA3) _ _ (fun z => (aloha_next_queues_real z).2)
    · rw [integral_fun_snd (fun n : ℕ => (n : ℝ)), probReal_univ, one_smul, hm3]
    · intro q hq
      change P.s3 ≤ (ENNReal.ofReal (alohaDepartureProb3 P q)).toReal
      have hr : P.s3 ≤ P.r3 := by
        unfold Params3.s3 Params3.r3
        nlinarith only [mul_nonneg (mul_nonneg P.q1_pos.le P.hp3_pos.le) P.hp2_pos.le]
      by_cases h : q.1 = 0
      · simpa [alohaDepartureProb3, hq.ne', h, ENNReal.toReal_ofReal P.r3_pos.le] using hr
      · simp [alohaDepartureProb3, hq.ne', h, ENNReal.toReal_ofReal P.s3_pos.le]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_stationary_square_moments
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
