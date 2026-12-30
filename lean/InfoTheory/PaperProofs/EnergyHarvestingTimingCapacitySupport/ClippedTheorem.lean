import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedProgramRealization
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCouplingInformation

/-! The printed clipped-availability theorem, for the measurable timing law. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Theorem 5. The actual clipped timing capacity is the unique positive zero
of the finite program, has the printed longest-path dual certificate, and
strictly dominates the physical capacity with the printed exponential error. -/
theorem theorem5_clippedAvailability {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    let b := clippedTimingCapacity q (N + 1)
    StrictAntiOn (PsiN q N) (Set.Ioi 0) ∧ ContinuousOn (PsiN q N) (Set.Ioi 0) ∧
    (0 < b ∧ PsiN q N b = 0 ∧ ∀ x, 0 < x → PsiN q N x = 0 → x = b) ∧
    (∀ (u : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j) →
      (∑ j ∈ Finset.Icc 1 (N + 1), u j = 1) → ∀ x, 0 < x →
        PsiN q N x ≤ dualW q N u x 0 ∧ (dualW q N u x 0 < 0 → b < x)) ∧
    0 < b - capNats q ∧ b - capNats q ≤ deltaN q N := by
  intro b
  obtain ⟨hAnti, hCont, hUnique, hDual, hStrict⟩ := theorem5_clipped_capacity_program hq0 hq1 hN
  obtain ⟨hEq, A, M, L, hL⟩ := clippedTimingCapacity_eq_clippedProgram_zero hq0 hq1 hN
  have hLoss := L.rate_sub_physicalCapacity_le_delta hq0 hq1
  rw [← hL, ← hEq] at hLoss
  exact ⟨hAnti, hCont, hUnique, hDual, sub_pos.mpr hStrict, hLoss⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem5_clippedAvailability
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem5_clippedAvailability depends on disallowed axioms: {extra}"
