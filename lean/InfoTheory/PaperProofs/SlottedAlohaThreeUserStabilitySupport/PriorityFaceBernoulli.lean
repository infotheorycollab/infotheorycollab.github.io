import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceStochasticOrder
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceCovariance

/-! The priority corner with deterministic clearance and Bernoulli arrivals. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem fast_invariant_bernoulli (P : PriorityFaceAccess)
    (hclear : (P.clear : ℝ) = 1) (A : PMF ℕ) (hA : ∀ᵐ n ∂A.toMeasure, n ≤ 1) :
    priorityFastInvariant P A A := by
  let μ := A.toMeasure.prod (priorityFastMeasure P A)
  have hc : P.clear = 1 := Subtype.ext hclear
  have hb : ∀ᵐ c ∂priorityBitMeasure P.clear, c = true := by
    simp [hc, priorityBitMeasure, ae_dirac_eq]
  have hf : MeasurePreserving Prod.fst μ A.toMeasure := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd μ (priorityFastMeasure P A) := measurePreserving_snd
  have hbit : MeasurePreserving Prod.fst (priorityFastMeasure P A) (priorityBitMeasure P.clear) :=
    measurePreserving_fst
  have ha : MeasurePreserving Prod.snd (priorityFastMeasure P A) A.toMeasure :=
    measurePreserving_snd
  have hn : ∀ᵐ z ∂μ, z.1 ≤ 1 := hf.quasiMeasurePreserving.tendsto_ae hA
  have hbc : ∀ᵐ z ∂μ, z.2.1 = true := (hbit.comp hs).quasiMeasurePreserving.tendsto_ae hb
  have he : (fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2)
      =ᵐ[μ] (fun z => z.2.2) := by
    filter_upwards [hn, hbc] with z hz hbz
    simp [priorityFastNext, hbz, Nat.sub_eq_zero_of_le hz]
  change μ.map _ = _
  exact (Measure.map_congr he).trans (ha.comp hs).map_eq

/-- With deterministic clearance and Bernoulli queue 2 arrivals, the
idle law's queue 2 busy probability equals the arrival probability. -/
theorem priority_bernoulli_idle_quadrant (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (hclear : (P.clear : ℝ) = 1) (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1)
    (hmean3 : 0 < priorityArrivalMean A3) :
    π.toMeasure.real alohaQuadrant10 = (1 - priorityRho3 π) * priorityArrivalMean A2 := by
  let f := fun n : ℕ => if 0 < n then (1 : ℝ) else 0
  have hf (n : ℕ) : 0 ≤ f n ∧ f n ≤ 1 := by by_cases h : 0 < n <;> simp [f, h]
  have hm : Monotone f := by
    intro m n h
    by_cases hm : 0 < m
    · simp [f, hm, hm.trans_le h]
    · simp [f, hm, (hf n).1]
  have hν := fast_invariant_bernoulli P hclear A2 hA2
  have halpha := priority_arrival_zero_lt_one A3 hmean3
  have hu := priority_idle_stochastically_le_fast P π A2 A3 A2 hinv hν halpha f hf hm
  have hl := priority_arrival_stochastically_le_idle P π A2 A3 hinv f hf hm
  have he := le_antisymm hu hl
  have htest : priorityIdleTest f = alohaQuadrant10.indicator 1 := by
    funext q
    by_cases hx : 0 < q.1 <;> by_cases hy : q.2 = 0 <;>
      simp [f, priorityIdleTest, alohaQuadrant10, Set.indicator, hx, hy]
  have hA : (∫ a, f a ∂A2.toMeasure) = priorityArrivalMean A2 := by
    apply integral_congr_ae
    filter_upwards [hA2] with n hn
    have hor : n = 0 ∨ n = 1 := by omega
    rcases hor with h | h <;> simp [f, h]
  unfold priorityIdleAverage at he
  rw [htest, integral_indicator_one .of_discrete, priority_idleMass_eq, hA] at he
  exact he

/-- The three stationary probabilities and covariance at the
Sidi–Segall corner, with arbitrary finite-mean queue 3 arrivals. -/
theorem priority_bernoulli_closed_forms (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (hclear : (P.clear : ℝ) = 1) (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3) :
    priorityRho3 π = (priorityArrivalMean A3 / (P.contend : ℝ)) /
      (1 - priorityArrivalMean A2 / (1 - (P.contend : ℝ))) ∧
    π.toMeasure.real alohaQuadrant11 =
      priorityArrivalMean A2 * priorityRho3 π / (1 - (P.contend : ℝ)) ∧
    π.toMeasure.real alohaQuadrant10 = priorityArrivalMean A2 * (1 - priorityRho3 π) ∧
    ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure =
      priorityRho3 π * (1 - priorityRho3 π) *
        (priorityArrivalMean A2 * (P.contend : ℝ) / (1 - (P.contend : ℝ))) := by
  have hi := priority_bernoulli_idle_quadrant P π A2 A3 hinv hclear hA2 hmean3
  obtain ⟨ha, hb⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  simp only [hclear, one_mul] at ha hb
  let p := (P.contend : ℝ)
  let r := priorityRho3 π
  let a := priorityArrivalMean A2
  let b := priorityArrivalMean A3
  let t := π.toMeasure.real alohaQuadrant10
  let u := π.toMeasure.real alohaQuadrant01
  let v := π.toMeasure.real alohaQuadrant11
  have hp : 0 < p := P.contend_pos
  have hbar : 0 < 1 - p := sub_pos.mpr P.contend_lt
  have ht : t = (1 - r) * a := hi
  have hra : a = t + (1 - p) * v := ha
  have hrb : b = p * u := hb
  have hv : v = a * r / (1 - p) := by
    apply (eq_div_iff hbar.ne').mpr
    linear_combination -hra - ht
  have hu : 0 < u := by
    have h : 0 < p * u := hrb ▸ hmean3
    exact pos_of_mul_pos_right h hp.le
  have hr : r = u + v := rfl
  have hden : 0 < 1 - a / (1 - p) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hbar).mpr
    have hrpos : 0 < r := add_pos_of_pos_of_nonneg hu measureReal_nonneg
    apply lt_of_mul_lt_mul_right ?_ hrpos.le
    have he := (eq_div_iff hbar.ne').mp hv
    have hmul := congrArg (fun y : ℝ => y * (1 - p)) hr
    nlinarith only [he, hmul, mul_pos hu hbar]
  have hrho : r = (b / p) / (1 - a / (1 - p)) := by
    apply (eq_div_iff hden.ne').mpr
    have hbdiv : b / p = u := (div_eq_iff hp.ne').mpr (by simpa [mul_comm] using hrb)
    rw [hbdiv]
    field_simp [hbar.ne']
    have he := (eq_div_iff hbar.ne').mp hv
    nlinarith only [hr, he, congrArg (fun y : ℝ => y * (1 - p)) hr]
  refine ⟨hrho, hv, by simpa [mul_comm] using ht, ?_⟩
  rw [priority_occupancy_covariance]
  change v - (t + v) * r = r * (1 - r) * (a * p / (1 - p))
  rw [ht, hv]
  field_simp [hbar.ne']
  ring

open Lean Elab Command in
run_cmd do
  for n in [``priority_bernoulli_idle_quadrant, ``priority_bernoulli_closed_forms] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
