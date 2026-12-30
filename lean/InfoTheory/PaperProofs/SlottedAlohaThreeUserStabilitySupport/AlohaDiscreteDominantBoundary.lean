import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantPriority
import Lean.Util.CollectAxioms

/-! The fixed-access enclosure for the physical discrete dominant boundary. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem hatLambda_swap_ordinary {x p : Fin 3 → ℝ} (h : x ∈ hatLambda p) :
    ![x 0, x 2, x 1] ∈ hatLambda ![p 0, p 2, p 1] := by
  obtain ⟨hx, q, hq, hbound⟩ := h
  refine ⟨?_, ![q 0, q 2, q 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx 0
    · exact hx 2
    · exact hx 1
  · intro i
    fin_cases i
    · exact hq 0
    · exact hq 2
    · exact hq 1
  · have he₀ : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he₁ : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he₂ : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    intro i
    fin_cases i
    · simpa [alohaThroughput, he₀, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), mul_comm]
        using hbound 0
    · simpa [alohaThroughput, he₁, he₂,
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
        using hbound 2
    · simpa [alohaThroughput, he₁, he₂,
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
        using hbound 1

/-- The physical discrete dominant system is enclosed by the fixed-access
independent region on every zero-rate axis and every access boundary face.
The ordinary queues start empty and the arrivals are sampled independently
from the specified discrete marginals in each slot. -/
theorem aloha_discrete_dominant_boundary_mem_hatLambda (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π))
    (hInt : ∀ j, Integrable (fun n : ℕ => (n : ℝ)) (A j).toMeasure)
    (hbd : (p₁ : ℝ) = 0 ∨ (p₁ : ℝ) = 1 ∨
      ∃ j, (p j : ℝ) = 0 ∨ (p j : ℝ) = 1 ∨ priorityArrivalMean (A j) = 0)
    {lam : ℝ} (hn : 0 ≤ lam)
    (hs : lam < alohaDiscreteDominantService
      (alohaDiscreteDominantQueueBatch A (π : Measure AlohaDiscreteDominantQueues).toPMF) p₁ p Prod.fst) :
    priorityArrivalVector lam (A 0) (A 1) ∈ hatLambda (alohaDiscreteDominantAccessVector p₁ p) := by
  let ν := (π : Measure AlohaDiscreteDominantQueues).toPMF
  let μ := alohaDiscreteDominantQueueBatch A ν
  have hstat := aloha_discrete_dominant_stationary_of_weak A p₁ p π hWeak
  have hpm : ν.toMeasure = (π : Measure AlohaDiscreteDominantQueues) := Measure.toPMF_toMeasure _
  have hz (j : Fin 2) (hj : priorityArrivalMean (A j) = 0) : ∀ᵐ q ∂ν.toMeasure, q j = 0 := by
    rw [hpm]
    exact aloha_discrete_dominant_zero_rate_empty A p₁ p π hWeak j (hInt j) hj
  have hm (j : Fin 2) : (∫ z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues,
      (z.2 j : ℝ) ∂μ) = priorityArrivalMean (A j) := by
    have he := aloha_discrete_dominant_arrival_eval A ν j
    change (∫ z, (z.2 j : ℝ) ∂μ) = ∫ n : ℕ, (n : ℝ) ∂(A j).toMeasure
    rw [← he.map_eq]
    exact (integral_map_of_stronglyMeasurable he.measurable
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).stronglyMeasurable).symm
  have hint (j : Fin 2) : Integrable (fun z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues =>
      (z.2 j : ℝ)) μ := by
    have he := aloha_discrete_dominant_arrival_eval A ν j
    have hf := hInt j
    rw [← he.map_eq] at hf
    exact hf.comp_measurable he.measurable
  have hvector : alohaDiscreteDominantArrivalVector μ lam Prod.snd = priorityArrivalVector lam (A 0) (A 1) := by
    funext j
    fin_cases j
    · rfl
    · exact hm 0
    · exact hm 1
  by_cases h₁₀ : (p₁ : ℝ) = 0
  · exact (aloha_discrete_dominant_zero_impossible μ p₁ p Prod.fst h₁₀ hn hs).elim
  by_cases h₁₁ : (p₁ : ℝ) = 1
  · rw [← hvector]
    exact aloha_discrete_dominant_unit_mem_hatLambda μ p₁ p h₁₁ Prod.fst Prod.snd
      measurable_fst measurable_snd hstat hint hn hs.le
  have hp₁ : (p₁ : ℝ) < 1 := lt_of_le_of_ne p₁.2.2 h₁₁
  have hs₀ (j : Fin 2) (hj : priorityArrivalMean (A j) = 0) :
      ∀ᵐ z ∂μ, ordinaryAlohaSilence p z.1 j = 1 :=
    ((measurePreserving_fst (μ := ν.toMeasure) (ν := alohaDiscreteDominantBatch A)).quasiMeasurePreserving.ae
      (hz j hj)).mono fun z h => by
        change z.1 j = 0 at h
        simp [ordinaryAlohaSilence, h]
  by_cases ha₀ : priorityArrivalMean (A 0) = 0
  · rw [← hvector]
    exact aloha_discrete_dominant_silent_mem_hatLambda μ p₁ p Prod.fst Prod.snd
      measurable_fst measurable_snd hstat hint (Or.inl (hs₀ 0 ha₀)) hn hs.le
  by_cases ha₁ : priorityArrivalMean (A 1) = 0
  · rw [← hvector]
    exact aloha_discrete_dominant_silent_mem_hatLambda μ p₁ p Prod.fst Prod.snd
      measurable_fst measurable_snd hstat hint (Or.inr (hs₀ 1 ha₁)) hn hs.le
  have ha (j : Fin 2) : priorityArrivalMean (A j) ≠ 0 := by
    fin_cases j
    · exact ha₀
    · exact ha₁
  have hPos (j : Fin 2) : 0 < priorityArrivalMean (A j) :=
    lt_of_le_of_ne (integral_nonneg fun _ => Nat.cast_nonneg _) (ha j).symm
  have hp₀ (j : Fin 2) : (p j : ℝ) ≠ 0 := by
    intro hp
    have h := aloha_discrete_dominant_zero_access_rate μ p₁ p Prod.fst Prod.snd
      measurable_fst measurable_snd hstat j hp (hint j)
    exact ha j ((hm j).symm.trans h)
  have hp (j : Fin 2) : 0 < (p j : ℝ) := lt_of_le_of_ne (p j).2.1 (hp₀ j).symm
  have hunit : ∃ j, (p j : ℝ) = 1 := by
    rcases hbd with h | h | ⟨j, h | h | h⟩
    · exact (h₁₀ h).elim
    · exact (h₁₁ h).elim
    · exact (hp₀ j h).elim
    · exact ⟨j, h⟩
    · exact (ha j h).elim
  by_cases h₂ : (p 0 : ℝ) = 1
  · by_cases h₃ : (p 1 : ℝ) = 1
    · exact (aloha_discrete_dominant_two_unit_nonstationary μ p₁ p h₂ h₃ Prod.fst Prod.snd
        measurable_fst measurable_snd (aloha_discrete_dominant_joint_arrivals A ν hPos) hstat).elim
    · exact aloha_discrete_dominant_priority_transport A p₁ p ν 0 1 (by decide) hp₁ h₂ (hp 1)
        (lt_of_le_of_ne (p 1).2.2 h₃) hstat hn hs hInt hz
  · obtain ⟨j, hj⟩ := hunit
    have h₃ : (p 1 : ℝ) = 1 := by
      fin_cases j
      · exact (h₂ hj).elim
      · exact hj
    have h := aloha_discrete_dominant_priority_transport A p₁ p ν 1 0 (by decide) hp₁ h₃ (hp 0)
      (lt_of_le_of_ne (p 0).2.2 h₂) hstat hn hs hInt hz
    exact hatLambda_swap_ordinary h

open Lean Elab Command in
run_cmd do
  let n := ``aloha_discrete_dominant_boundary_mem_hatLambda
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
