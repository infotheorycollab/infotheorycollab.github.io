import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantInteriorSlot
import Lean.Util.CollectAxioms

/-! The physical dominant service equals the interior quadrant service. -/

open MeasureTheory Filter Set unitInterval

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The service threshold used in the physical weak-limit system is the
same stationary service that is compared to the independent threshold. -/
theorem aloha_discrete_dominant_interior_service (P : Params3) (A : Fin 2 → PMF ℕ)
    (p₁ : I) (p : Fin 2 → I) (h₁ : (p₁ : ℝ) = P.p1)
    (h₂ : (p 0 : ℝ) = P.p2) (h₃ : (p 1 : ℝ) = P.p3)
    (π : PMF AlohaDiscreteDominantQueues)
    (hinv : (π.map alohaDiscreteDominantPair).bind (alohaAccessBitSlotLaw P (A 0) (A 1)) =
      π.map alohaDiscreteDominantPair)
    (hI₂ : Integrable (fun n : ℕ => (n : ℝ)) (A 0).toMeasure)
    (hI₃ : Integrable (fun n : ℕ => (n : ℝ)) (A 1).toMeasure)
    (hm₂ : (∫ n : ℕ, (n : ℝ) ∂(A 0).toMeasure) = P.lam2)
    (hm₃ : (∫ n : ℕ, (n : ℝ) ∂(A 1).toMeasure) = P.lam3)
    (hB : P.Branch1 ∨ P.Branch2) :
    alohaDiscreteDominantService (alohaDiscreteDominantQueueBatch A π) p₁ p Prod.fst =
      (alohaStationaryQuadrantsOfInvariant P (π.map alohaDiscreteDominantPair) (A 0) (A 1)
        hinv hI₂ hI₃ hm₂ hm₃ hB).mu1 := by
  let μ := alohaDiscreteDominantQueueBatch A π
  let ρ := π.map alohaDiscreteDominantPair
  let F := fun q : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues =>
    alohaDiscreteDominantPair q.1
  let I₂ := ({q : ℕ × ℕ | 0 < q.1} : Set (ℕ × ℕ)).indicator (fun _ => (1 : ℝ))
  let I₃ := ({q : ℕ × ℕ | 0 < q.2} : Set (ℕ × ℕ)).indicator (fun _ => (1 : ℝ))
  let G := fun q => P.p1 * ((1 - P.p2 * I₂ q) * (1 - P.p3 * I₃ q))
  have hρ : μ.map F = ρ.toMeasure := by
    have hmp : MeasurePreserving alohaDiscreteDominantPair π.toMeasure ρ.toMeasure :=
      ⟨Measurable.of_discrete, PMF.toMeasure_map _ _ Measurable.of_discrete⟩
    exact (hmp.comp (measurePreserving_fst (μ := π.toMeasure) (ν := alohaDiscreteDominantBatch A))).map_eq
  have hG (q : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues) :
      G (F q) = (p₁ : ℝ) * (ordinaryAlohaSilence p q.1 0 * ordinaryAlohaSilence p q.1 1) := by
    by_cases hq₂ : q.1 0 = 0 <;> by_cases hq₃ : q.1 1 = 0 <;>
      simp [G, I₂, I₃, F, alohaDiscreteDominantPair, ordinaryAlohaSilence,
        h₁, h₂, h₃, hq₂, hq₃, Nat.pos_iff_ne_zero]
  have hQuad := (aloha_invariant_quadrant_statistics P ρ (A 0) (A 1) hinv hI₂ hI₃ hm₂ hm₃ hB).2
  change (∫ q, G q ∂ρ.toMeasure) = _ at hQuad
  rw [← hρ, integral_map_of_stronglyMeasurable Measurable.of_discrete
    (Measurable.of_discrete (f := G)).stronglyMeasurable] at hQuad
  change (p₁ : ℝ) * (∫ q, ordinaryAlohaSilence p q.1 0 * ordinaryAlohaSilence p q.1 1 ∂μ) = _
  rw [← integral_const_mul]
  exact (integral_congr_ae (Eventually.of_forall fun q => (hG q).symm)).trans hQuad

open Lean Elab Command in
run_cmd do
  let n := ``aloha_discrete_dominant_interior_service
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
