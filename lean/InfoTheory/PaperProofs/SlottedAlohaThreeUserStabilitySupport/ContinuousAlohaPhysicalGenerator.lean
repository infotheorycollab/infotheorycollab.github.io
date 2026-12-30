import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalTick
import Lean.Util.CollectAxioms

/-! Actual contention transitions and the physical birth and death generator. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_departure_eq_one_iff {m : ℕ} (q : AlohaCTState m)
    (b : Bool × (Fin m → Bool)) (i : Fin m) :
    generalAlohaDeparture id i (q, b) = 1 ↔ b.1 = false ∧ ordinaryAlohaAttempts q b.2 = {i} := by
  by_cases h : b.1 = false ∧ ordinaryAlohaAttempts q b.2 = {i} <;> simp [generalAlohaDeparture, h]

private theorem ct_contention_test_at_mark {m : ℕ} (f : AlohaCTState m → ℝ)
    (q : AlohaCTState m) (b : Bool × (Fin m → Bool)) :
    f (alohaCTUpdate q (none, b)) = f q + ∑ i,
      (generalAlohaDeparture id i (q, b) : ℝ) * (f (alohaCTDeathPoint i q) - f q) := by
  classical
  by_cases h : ∃ i, generalAlohaDeparture id i (q, b) = 1
  · obtain ⟨i, hi⟩ := h
    have hb := (ct_departure_eq_one_iff q b i).mp hi
    have hother (j : Fin m) (hj : j ≠ i) : generalAlohaDeparture id j (q, b) = 0 := by
      have hne : ({i} : Finset (Fin m)) ≠ {j} := by simpa using Ne.symm hj
      simp [generalAlohaDeparture, hb.2, hne]
    have hupdate : alohaCTUpdate q (none, b) = alohaCTDeathPoint i q := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [alohaCTUpdate, alohaCTDeathPoint, hi]
      · simp [alohaCTUpdate, alohaCTDeathPoint, hj, hother j hj]
    rw [hupdate, Finset.sum_eq_single i (fun j _ hj => by simp [hother j hj]) (by simp), hi]
    simp only [Nat.cast_one, one_mul] <;> ring
  · have hnone (i : Fin m) : generalAlohaDeparture id i (q, b) = 0 := by
      have hb := fun hb : b.1 = false ∧ ordinaryAlohaAttempts q b.2 = {i} =>
        h ⟨i, (ct_departure_eq_one_iff q b i).mpr hb⟩
      exact ite_eq_right hb
    have hupdate : alohaCTUpdate q (none, b) = q := by
      funext j
      simp [alohaCTUpdate, hnone j]
    simp [hupdate, hnone]

private theorem ct_contention_departure_mass {m : ℕ} (p₁ : I) (p : Fin m → I)
    (q : AlohaCTState m) (i : Fin m) :
    ∑ b, ((generalAlohaBitLaw p₁ p).toPMF b).toReal *
      (generalAlohaDeparture id i (q, b) : ℝ) = alohaCTOrdinaryDeath p₁ p i q := by
  let μ := generalAlohaBitLaw p₁ p
  let D := μ.toPMF
  let F := fun b : Bool × (Fin m → Bool) => (generalAlohaDeparture id i (q, b) : ℝ)
  let S := {b : Bool × (Fin m → Bool) | generalAlohaDeparture id i (q, b) = 1}
  have hF : F = S.indicator (fun _ => (1 : ℝ)) := by
    funext b
    by_cases hb : b.1 = false ∧ ordinaryAlohaAttempts q b.2 = {i} <;>
      simp [F, S, Set.indicator, generalAlohaDeparture, hb]
  calc
    _ = ∫ b, F b ∂D.toMeasure := by rw [PMF.integral_eq_sum]; rfl
    _ = μ.real S := by
      rw [Measure.toPMF_toMeasure μ, hF, integral_indicator_const _ (show MeasurableSet S from .of_discrete)]
      simp
    _ = _ := aloha_ct_departure_rate p₁ p q i

/-- The contention operator has exactly the physical departure rates. -/
theorem aloha_ct_contention_test {m : ℕ} (p₁ : I) (p : Fin m → I)
    (f : AlohaCTState m → ℝ) (q : AlohaCTState m) :
    alohaCTContentionStep p₁ p f q = f q +
      ∑ i, alohaCTOrdinaryDeath p₁ p i q * (f (alohaCTDeathPoint i q) - f q) := by
  unfold alohaCTContentionStep harrisMarkStep
  simp_rw [ct_contention_test_at_mark, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, aloha_ct_contention_weights_sum, one_mul,
    Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ct_contention_departure_mass]

/-- The physical test expectation of a uniformized tick is its starting
value plus the exact birth-and-death generator divided by clock intensity. -/
theorem aloha_ct_physical_tick_generator {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (f : AlohaCTState m → ℝ) (q : AlohaCTState m) :
    let R := (alohaCTClockRate rates : ℝ)
    R * (harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate f q - f q) =
      ∑ i, ((rates i : ℝ) * (f (alohaCTBirthPoint i q) - f q) +
        alohaCTOrdinaryDeath p₁ p i q * (f (alohaCTDeathPoint i q) - f q)) := by
  intro R
  have hR : R = 1 + ∑ j, (rates j : ℝ) := by simp [R, alohaCTClockRate]
  have hR₀ : 0 < R := by rw [hR]; positivity
  rw [aloha_ct_physical_tick_decomposition, aloha_ct_contention_test]
  change R * (1 / R * (f q + (∑ i, alohaCTOrdinaryDeath p₁ p i q *
      (f (alohaCTDeathPoint i q) - f q))) + (∑ i, ((rates i : ℝ) / R) * f (alohaCTBirthPoint i q)) - f q) = _
  have hB : (∑ i, (rates i : ℝ) * (f (alohaCTBirthPoint i q) - f q)) =
      (∑ i, (rates i : ℝ) * f (alohaCTBirthPoint i q)) - (∑ i, (rates i : ℝ)) * f q := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, hB]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp [hR₀.ne']
  rw [hR]
  ring

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_contention_test, ``aloha_ct_physical_tick_generator] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
