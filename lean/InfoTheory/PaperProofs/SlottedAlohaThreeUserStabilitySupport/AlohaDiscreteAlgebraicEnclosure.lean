import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaActualInterior
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantInteriorService
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MainThreeUser

/-! The fixed-access bound for the physical discrete dominant queues. -/

open MeasureTheory Filter Set unitInterval
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The classical strict two-queue branches, when the physical
dominant subsystem has positive ordinary rates. -/
def AlohaDiscreteAlgebraicBranchInput (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I) : Prop :=
  ∀ P : Params3,
    (p₁ : ℝ) = P.p1 → (p 0 : ℝ) = P.p2 → (p 1 : ℝ) = P.p3 →
    priorityArrivalMean (A 0) = P.lam2 → priorityArrivalMean (A 1) = P.lam3 →
    P.Branch1 ∨ P.Branch2

theorem aloha_discrete_algebraic_dominant_enclosure (law : ArrivalLaw)
    (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π))
    (hInt : ∀ j, Integrable (fun n : ℕ => (n : ℝ)) (A j).toMeasure)
    (hPGF : ∀ j (z : ℂ), ‖z‖ ≤ 1 →
      complexArrivalPgf (A j) z = arrivalPGF law (priorityArrivalMean (A j)) z)
    (hBranch : AlohaDiscreteAlgebraicBranchInput A p₁ p)
    {lam : ℝ} (hn : 0 ≤ lam)
    (hs : lam < alohaDiscreteDominantService
      (alohaDiscreteDominantQueueBatch A (π : Measure AlohaDiscreteDominantQueues).toPMF) p₁ p Prod.fst) :
    priorityArrivalVector lam (A 0) (A 1) ∈ hatLambda (alohaDiscreteDominantAccessVector p₁ p) := by
  by_cases hbd : (p₁ : ℝ) = 0 ∨ (p₁ : ℝ) = 1 ∨
      ∃ j, (p j : ℝ) = 0 ∨ (p j : ℝ) = 1 ∨ priorityArrivalMean (A j) = 0
  · exact aloha_discrete_dominant_boundary_mem_hatLambda A p₁ p π hWeak hInt hbd hn hs
  push_neg at hbd
  obtain ⟨h₁0, h₁1, hOrd⟩ := hbd
  have hpos (j : Fin 2) : 0 < priorityArrivalMean (A j) := lt_of_le_of_ne
    (integral_nonneg fun n : ℕ => Nat.cast_nonneg n) (hOrd j).2.2.symm
  let P : Params3 := {
    p1 := p₁
    p2 := p 0
    p3 := p 1
    lam2 := priorityArrivalMean (A 0)
    lam3 := priorityArrivalMean (A 1)
    hp1_nonneg := p₁.2.1
    hp1_lt := lt_of_le_of_ne p₁.2.2 h₁1
    hp2_pos := lt_of_le_of_ne (p 0).2.1 (hOrd 0).1.symm
    hp2_lt := lt_of_le_of_ne (p 0).2.2 (hOrd 0).2.1
    hp3_pos := lt_of_le_of_ne (p 1).2.1 (hOrd 1).1.symm
    hp3_lt := lt_of_le_of_ne (p 1).2.2 (hOrd 1).2.1
    hlam2_pos := hpos 0
    hlam3_pos := hpos 1 }
  have hp₁ : 0 < P.p1 := lt_of_le_of_ne P.hp1_nonneg h₁0.symm
  have hB := hBranch P rfl rfl rfl rfl rfl
  have hinv := aloha_discrete_dominant_interior_invariant P A p₁ p rfl rfl rfl π hWeak
  let ν := (π : Measure AlohaDiscreteDominantQueues).toPMF
  let S := alohaStationaryQuadrantsOfInvariant P (ν.map alohaDiscreteDominantPair) (A 0) (A 1)
      hinv (hInt 0) (hInt 1) rfl rfl hB
  have hservice : alohaDiscreteDominantService
      (alohaDiscreteDominantQueueBatch A ν) p₁ p Prod.fst = S.mu1 :=
    aloha_discrete_dominant_interior_service P A p₁ p rfl rfl rfl ν hinv (hInt 0) (hInt 1) rfl rfl hB
  have hh := aloha_actual_interior_covariance hB law (ν.map alohaDiscreteDominantPair) (A 0) (A 1)
    hinv (hPGF 0) (hPGF 1) (hInt 0) (hInt 1) rfl rfl
  have hμ : S.mu1 < P.mu1Ind := hh.2 hp₁
  have hSl : lam < S.mu1 := hservice ▸ hs
  exact mem_hatLambda3_of_mu1_le hB S hn (hSl.trans hμ).le

open Lean Elab Command in
run_cmd do
  let n := ``aloha_discrete_algebraic_dominant_enclosure
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
