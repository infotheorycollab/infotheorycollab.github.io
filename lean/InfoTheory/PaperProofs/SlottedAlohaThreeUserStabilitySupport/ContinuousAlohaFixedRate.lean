import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FKGCompletion
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgBusyLaw
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgUnimodality
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import Lean.Util.CollectAxioms

/-! The fixed-attempt-rate consequence of Anantharam's stationary product inequality. -/

open MeasureTheory Set Finset unitInterval
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- For three queues, two single-coordinate tilts and the un-tilted
association suffice for the product inequality. The coordinate `k`
is never used as a tilt. -/
theorem aloha_ct_three_product_from_two_tilts {x A B C u v : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (h₁ : A * C ≤ x * v) (h₂ : B * C ≤ x * u) (h₃ : u * v ≤ C) :
    A * B * C ≤ x ^ 2 := by
  have hmul := mul_le_mul h₂ h₁ (mul_nonneg hA hC.le) ((mul_nonneg hB hC.le).trans h₂)
  have hbound := mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)
  apply le_of_mul_le_mul_right _ hC
  nlinarith only [hmul, hbound]

private theorem ct_silence_busy {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) :
    alohaBusySilence (fun k => (p k : ℝ)) (alohaQueueBusy q) j = ordinaryAlohaSilence p q j := by
  by_cases h : q j = 0 <;> simp [alohaBusySilence, alohaQueueBusy, ordinaryAlohaSilence, h, Nat.pos_iff_ne_zero]

/-- Consider the rate-one contention-epoch embedding of the full system.
The silent extra access bit leaves exactly its physical slot law. Invariance,
finite mean embedded arrivals, and the published avoidance-product inequality
give an explicit throughput witness within the original fixed attempt bounds. -/
theorem aloha_ct_fixed_rate_of_avoidance_product {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Fin m → I)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    (hpos : 0 < alohaBusyMoment μ Q (fun j => (p j : ℝ)) univ)
    (hprod : let x := alohaBusyMoment μ Q (fun j => (p j : ℝ)) univ
      (∏ j, (x + ∫ ω, (A ω j : ℝ) ∂μ)) ≤ x ^ (m - 1)) :
    let rates := fun j => ∫ ω, (A ω j : ℝ) ∂μ
    ∃ q : Fin m → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ (p j : ℝ)) ∧
      (∀ j, alohaThroughput q j = rates j) ∧ rates ∈ hatLambda (fun j => (p j : ℝ)) ∧
      rates ∈ regionM m := by
  intro rates
  let p' : Fin m → ℝ := fun j => (p j : ℝ)
  let x := alohaBusyMoment μ Q p' univ
  have hp (j : Fin m) : 0 ≤ p' j ∧ p' j ≤ 1 := (p j).2
  have hx : 0 < x := hpos
  have hxfinite : x = ∑ b, alohaBusyMass μ Q b * ∏ j, alohaBusySilence p' b j :=
    aloha_busy_expectation μ hQ (fun b => ∏ j, alohaBusySilence p' b j)
  have hrate (j : Fin m) : rates j =
      ∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) * ∏ k ∈ univ.erase j, ordinaryAlohaSilence p (Q ω) k ∂μ := by
    have h := general_aloha_stationary_rate_balance μ 0 p Q A hQ hA hstat j (hint j)
    change rates j = (1 - (0 : ℝ)) * _ at h
    simpa only [sub_zero, one_mul] using h
  have hrfinite (j : Fin m) :
      rates j = ∑ b, alohaBusyMass μ Q b * ((1 - alohaBusySilence p' b j) *
        ∏ k ∈ univ.erase j, alohaBusySilence p' b k) := by
    let f := fun b => (1 - alohaBusySilence p' b j) * ∏ k ∈ univ.erase j, alohaBusySilence p' b k
    calc
      _ = _ := hrate j
      _ = ∫ ω, f (alohaQueueBusy (Q ω)) ∂μ := by simp only [f, p', ct_silence_busy]
      _ = _ := aloha_busy_expectation μ hQ f
  have hmom : x ≤ 1 ∧ (∀ j, 0 ≤ rates j) ∧ ∀ j, rates j ≤ p' j * (x + rates j) := by
    have h := thm6_avoidance_moments p' hp (alohaBusyMass μ Q)
      (aloha_busy_mass_probability μ hQ).1 (aloha_busy_mass_probability μ hQ).2
    simp only [hxfinite, hrfinite]
    exact ⟨h.1, h.2.2.2⟩
  obtain ⟨hx1, hrnonneg, hrbound⟩ := hmom
  obtain ⟨r, hxr, _, hroot⟩ := thm6_greatest_root_from_product hm rates hrnonneg hx hx1 hprod
  obtain ⟨hq, _, hqrate⟩ := aloha_load_root_attainment hrnonneg hroot.1.1 hroot.1.2
  let q : Fin m → ℝ := fun j => rates j / (r + rates j)
  have hqp (j : Fin m) : 0 ≤ q j ∧ q j ≤ p' j := by
    have hden : 0 < x + rates j := add_pos_of_pos_of_nonneg hx (hrnonneg j)
    refine ⟨(hq j).1, ?_⟩
    exact (div_le_div_of_nonneg_left (hrnonneg j) hden (by linarith only [hxr])).trans
      ((div_le_iff₀ hden).mpr (hrbound j))
  have hmem : rates ∈ hatLambda p' := ⟨hrnonneg, q, hqp, fun j => (hqrate j).ge⟩
  exact ⟨q, hqp, hqrate, hmem, hatLambda_subset_regionM hp hmem⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_three_product_from_two_tilts, ``aloha_ct_fixed_rate_of_avoidance_product] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
