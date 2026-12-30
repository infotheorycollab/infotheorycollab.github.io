import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgEmptyStart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgUnimodality
import Lean.Util.CollectAxioms

/-! The one-positive-rate axis of the general stationary collision identity. -/

open MeasureTheory Filter Set unitInterval
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- At most one user with positive arrival rate and no occupied zero-rate queue
imply the exact axis conclusion in the invariant dominant-user system.
The occupancy hypothesis is supplied by the empty-start limit theorem. -/
theorem general_aloha_collision_free_axis {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (hp₁pos : 0 < (p₁ : ℝ)) (hp₁lt : (p₁ : ℝ) < 1)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    (hone : ∀ i j, 0 < (∫ ω, (A ω i : ℝ) ∂μ) → 0 < (∫ ω, (A ω j : ℝ) ∂μ) → i = j)
    (hzero : ∀ j, (∫ ω, (A ω j : ℝ) ∂μ) = 0 → ∀ᵐ ω ∂μ, Q ω j = 0) :
    let a₀ := ∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ
    let a := fun j => (∫ ω, (A ω j : ℝ) ∂μ) / (1 - (p₁ : ℝ))
    a ∈ regionM m ∧ IsGreatest (alohaFeasibleIdle a) a₀ ∧ a₀ = 1 - ∑ j, a j := by
  intro a₀ a
  let M := generalAlohaSlotMeasure μ p₁ p
  have hrate (j : Fin m) : 0 ≤ ∫ ω, (A ω j : ℝ) ∂μ :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have hs (j : Fin m) : ∀ᵐ ω ∂μ, (∫ v, (A v j : ℝ) ∂μ) = 0 → Q ω j = 0 := by
    by_cases h : (∫ v, (A v j : ℝ) ∂μ) = 0
    · exact (hzero j h).mono fun _ hq _ => hq
    · exact ae_of_all _ fun _ hz => (h hz).elim
  have hqueues := eventually_all.mpr hs
  have hsample : ∀ᵐ z ∂M, ∀ j, (∫ v, (A v j : ℝ) ∂μ) = 0 → Q z.1 j = 0 :=
    (measurePreserving_fst (μ := μ) (ν := generalAlohaBitLaw p₁ p)).quasiMeasurePreserving.ae hqueues
  have hcollision : ∀ᵐ z ∂M, z ∉ generalAlohaOrdinaryCollision Q := by
    filter_upwards [hsample] with z hz
    have hactive (j : Fin m) (hj : j ∈ ordinaryAlohaAttempts (Q z.1) z.2.2) :
        0 < ∫ v, (A v j : ℝ) ∂μ := by
      have hjq : 0 < Q z.1 j := (Finset.mem_filter.mp hj).2.2
      exact lt_of_le_of_ne (hrate j) (fun he => hjq.ne' (hz j he.symm))
    have hcard : (ordinaryAlohaAttempts (Q z.1) z.2.2).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj => hone i j (hactive i hi) (hactive j hj)
    exact Nat.not_le_of_lt (hcard.trans_lt (by decide : 1 < 2))
  have hnull : M (generalAlohaOrdinaryCollision Q) = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp hcollision
  have hreal : M.real (generalAlohaOrdinaryCollision Q) = 0 := by
    simp [measureReal_def, hnull]
  have hbudget := (general_aloha_collision_identity μ p₁ p hp₁pos hp₁lt Q A hQ hA hstat hint).2.2
  change a₀ + ∑ j, a j = 1 - M.real (generalAlohaOrdinaryCollision Q) at hbudget
  rw [hreal, sub_zero] at hbudget
  have ha (j : Fin m) : 0 ≤ a j := div_nonneg (hrate j) (sub_nonneg.mpr hp₁lt.le)
  have ha₀ : 0 ≤ a₀ := by
    apply integral_nonneg
    intro ω
    apply Finset.prod_nonneg
    intro j _
    unfold ordinaryAlohaSilence
    split_ifs
    · exact zero_le_one
    · exact sub_nonneg.mpr (p j).2.2
  exact aloha_collision_free_axis_case hm ha
    (fun i j hi hj => hone i j ((div_pos_iff_of_pos_right (sub_pos.mpr hp₁lt)).mp hi)
      ((div_pos_iff_of_pos_right (sub_pos.mpr hp₁lt)).mp hj)) ha₀ hbudget

/-- In the invariant law reached from empty queues, zero-rate coordinates
cannot contribute to ordinary collisions. -/
theorem general_aloha_axis_from_empty {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m : ℕ} (hm : 0 < m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (p₁ : I) (p : Fin m → I)
    (hp₁pos : 0 < (p₁ : ℝ)) (hp₁lt : (p₁ : ℝ) < 1)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    (hone : ∀ i j, 0 < (∫ ω, (A ω i : ℝ) ∂μ) → 0 < (∫ ω, (A ω j : ℝ) ∂μ) → i = j)
    (Qt At Dt : ℕ → Ξ → Fin m → ℕ) (hQt : ∀ t, Measurable (Qt t))
    (hinit : ∀ᵐ z ∂ν, ∀ j, Qt 0 z j = 0)
    (hupdate : ∀ t, ∀ᵐ z ∂ν, ∀ j, Qt (t + 1) z j = Qt t z j - Dt t z j + At t z j)
    (hIt : ∀ t j, Integrable (fun z => (At t z j : ℝ)) ν)
    (hmean : ∀ t j, (∫ z, (At t z j : ℝ) ∂ν) = ∫ ω, (A ω j : ℝ) ∂μ)
    (hlim : Tendsto (fun t => alohaQueueLaw ν (Qt t)) atTop (𝓝 (alohaQueueLaw μ Q))) :
    let a₀ := ∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ
    let a := fun j => (∫ ω, (A ω j : ℝ) ∂μ) / (1 - (p₁ : ℝ))
    a ∈ regionM m ∧ IsGreatest (alohaFeasibleIdle a) a₀ ∧ a₀ = 1 - ∑ j, a j := by
  apply general_aloha_collision_free_axis hm μ p₁ p hp₁pos hp₁lt Q A hQ hA hstat hint hone
  intro j hj
  exact aloha_zero_arrivals_empty_in_limit ν μ Qt At Dt Q hQt hQ j (hinit.mono fun _ h => h j)
    (fun t => (hupdate t).mono fun _ h => h j) (fun t => hIt t j) (fun t => (hmean t j).trans hj) hlim

open Lean Elab Command in
run_cmd do
  for n in [``general_aloha_collision_free_axis, ``general_aloha_axis_from_empty] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
