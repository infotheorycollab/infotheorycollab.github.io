import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryProp1JointLaw

/-! Antidiagonal emptiness for a stationary slot coupling, and the diagonal
generating function for the i.i.d. invariant transition. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem antidiagonal_from_quadrants (P : Params3) (π : PMF (ℕ × ℕ))
    (hanti : P.p2 + P.p3 = 1) {lam2 lam3 : ℝ}
    (hb2 : lam2 / P.q1 = P.p2 * (π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11)
    (hb3 : lam3 / P.q1 = P.p3 * (π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11) -
      P.p2 * P.p3 * π.toMeasure.real alohaQuadrant11) :
    (π (0,0)).toReal = 1 - lam2 / (P.q1 * P.p2) - lam3 / (P.q1 * (1-P.p2)) := by
  have hp3 : 1 - P.p2 = P.p3 := by linarith
  have h2 : (lam2 / P.q1) / P.p2 = π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11 -
      P.p3 * π.toMeasure.real alohaQuadrant11 := by
    apply (div_eq_iff P.hp2_pos.ne').mpr
    linear_combination hb2
  have h3 : (lam3 / P.q1) / P.p3 = π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11 -
      P.p2 * π.toMeasure.real alohaQuadrant11 := by
    apply (div_eq_iff P.hp3_pos.ne').mpr
    linear_combination hb3
  have hsum := aloha_quadrants_total π
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hsum
  rw [hp3, div_mul_eq_div_div, div_mul_eq_div_div]
  change (π (0,0)).toReal = 1 - (lam2 / P.q1) / P.p2 - (lam3 / P.q1) / P.p3
  rw [h2, h3]
  linear_combination hsum - π.toMeasure.real alohaQuadrant11 * hanti

/-- The antidiagonal formula needs only equal one-slot queue marginals and
independent access bits, and so applies to a stationary ergodic arrival law. -/
theorem aloha_antidiagonal_emptiness_of_means (P : Params3) (π : PMF (ℕ × ℕ))
    (μ : Measure AlohaMomentSample) [IsProbabilityMeasure μ] (hanti : P.p2 + P.p3 = 1)
    (haccess : μ.map Prod.fst = alohaServiceMeasure P π)
    (hnext : μ.map alohaNextQueues = π.toMeasure)
    (h2 : Integrable (fun z => (z.2.1 : ℝ)) μ)
    (h3 : Integrable (fun z => (z.2.2 : ℝ)) μ)
    {lam2 lam3 : ℝ} (hm2 : (∫ z, (z.2.1 : ℝ) ∂μ) = lam2)
    (hm3 : (∫ z, (z.2.2 : ℝ) ∂μ) = lam3) :
    (π (0,0)).toReal = 1 - lam2 / (P.q1 * P.p2) - lam3 / (P.q1 * (1-P.p2)) := by
  obtain ⟨hb2, hb3⟩ := aloha_stationary_joint_quadrant_rate_balance_of_means P π μ haccess hnext h2 h3 hm2 hm3
  exact antidiagonal_from_quadrants P π hanti hb2 hb3

/-- The antidiagonal formula needs only equal one-slot queue marginals and
independent access bits, and so applies to a stationary ergodic arrival law. -/
theorem aloha_antidiagonal_emptiness_joint (P : Params3) (π : PMF (ℕ × ℕ))
    (μ : Measure AlohaMomentSample) [IsProbabilityMeasure μ] (hanti : P.p2 + P.p3 = 1)
    (haccess : μ.map Prod.fst = alohaServiceMeasure P π)
    (hnext : μ.map alohaNextQueues = π.toMeasure)
    (h2 : Integrable (fun z => (z.2.1 : ℝ)) μ)
    (h3 : Integrable (fun z => (z.2.2 : ℝ)) μ)
    (hm2 : (∫ z, (z.2.1 : ℝ) ∂μ) = P.lam2)
    (hm3 : (∫ z, (z.2.2 : ℝ) ∂μ) = P.lam3) :
    (π (0,0)).toReal = 1 - P.lam2 / (P.q1 * P.p2) - P.lam3 / (P.q1 * (1-P.p2)) :=
  aloha_antidiagonal_emptiness_of_means P π μ hanti haccess hnext h2 h3 hm2 hm3

/-- At equal attempt probabilities one half, the strict joint rate bound
makes the invariant empty mass positive and the displayed PGF denominator nonzero. -/
theorem aloha_diagonal_pgf_of_stable_means (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    {lam2 lam3 : ℝ} (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = lam3)
    (hp2 : P.p2 = 1/2) (hp3 : P.p3 = 1/2) (hload : lam2 + lam3 < P.q1/2)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stationaryQueuePGF π x x =
      (P.q1 / 2 * (x⁻¹ - 1)) /
        (1 + P.q1 / 2 * (x⁻¹ - 1) - (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 x)⁻¹) *
        (π (0,0)).toReal := by
  have hanti : P.p2 + P.p3 = 1 := by rw [hp2, hp3]; norm_num
  obtain ⟨hbal2,hbal3⟩ := aloha_invariant_arrival_departure_balance P π A2 A3 hinv h2 h3
  obtain ⟨hd2,hd3⟩ := aloha_quadrant_departure_means P π
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  rw [alohaMomentMeasure, integral_fun_fst (alohaDepartureIndicator 1), probReal_univ,
    one_smul, hd2, hm2] at hbal2
  rw [alohaMomentMeasure, integral_fun_fst (alohaDepartureIndicator 2), probReal_univ,
    one_smul, hd3, hm3] at hbal3
  have hb2 : lam2/P.q1 = P.p2*(π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) -
      P.p2*P.p3*π.toMeasure.real alohaQuadrant11 := by
    apply (div_eq_iff P.q1_pos.ne').2
    unfold Params3.r2 Params3.s2 at hbal2
    linear_combination -hbal2
  have hb3 : lam3/P.q1 = P.p3*(π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11) -
      P.p2*P.p3*π.toMeasure.real alohaQuadrant11 := by
    apply (div_eq_iff P.q1_pos.ne').2
    unfold Params3.r3 Params3.s3 at hbal3
    linear_combination -hbal3
  have hmass := antidiagonal_from_quadrants P π hanti hb2 hb3
  have hπ00 : 0 < (π (0,0)).toReal := by
    rw [hmass, hp2, show 1 - (1/2 : ℝ) = 1/2 by norm_num]
    have hq : 0 < P.q1 * (1/2 : ℝ) := mul_pos P.q1_pos (by norm_num)
    have hlin : (lam2 + lam3)/(P.q1*(1/2 : ℝ)) < 1 :=
      (div_lt_iff₀ hq).2 (by linarith only [hload])
    rw [add_div] at hlin
    linarith only [hlin]
  exact exact_diagonal_pgf π A2 A3 hp2 hp3 hπ00 hx0 hx1
    (stationary_pgf_balance_from_access_bits P π A2 A3 hinv hx0 hx1.le hx0 hx1.le)

/-- At equal attempt probabilities one half, the strict joint rate bound
makes the invariant empty mass positive and the displayed PGF denominator nonzero. -/
theorem aloha_diagonal_pgf_of_stable_mass (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hp2 : P.p2 = 1/2) (hp3 : P.p3 = 1/2) (hload : P.lam2 + P.lam3 < P.q1/2)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stationaryQueuePGF π x x =
      (P.q1 / 2 * (x⁻¹ - 1)) /
        (1 + P.q1 / 2 * (x⁻¹ - 1) - (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 x)⁻¹) *
        (π (0,0)).toReal :=
  aloha_diagonal_pgf_of_stable_means P π A2 A3 hinv h2 h3 hm2 hm3 hp2 hp3 hload hx0 hx1

open Lean Elab Command in
run_cmd do
  for n in [``aloha_antidiagonal_emptiness_of_means, ``aloha_diagonal_pgf_of_stable_means,
      ``aloha_antidiagonal_emptiness_joint, ``aloha_diagonal_pgf_of_stable_mass] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
