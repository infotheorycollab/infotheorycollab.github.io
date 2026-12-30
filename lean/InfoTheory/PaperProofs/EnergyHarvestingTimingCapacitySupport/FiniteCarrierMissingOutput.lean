import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawOptimality
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonAttainment

/-! A finite carrier can supply only one first attempt above a fixed slot
per schedule. This leaves an output with only later incoming edges. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- If the number of slots in `(k,N]` exceeds the size of the schedule carrier,
one of those slots has output mass at most the survival probability at `k+1`. -/
theorem scheduleLaw_exists_small_output_of_finite_carrier {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] (S : Finset (Continuation 0))
    (hμ : μ (S : Set (Continuation 0))ᶜ = 0) {k N : ℕ} (hCard : S.card < N - k) :
    ∃ t ∈ Finset.Ioc k N, scheduleLawOutput q μ t ≤ xGrid q (k + 1) := by
  classical
  let index : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  obtain ⟨t, hkt, ht, hMissing⟩ := pigeonhole_non_first_after hCard
    (fun j => (index.symm j).val.firstAttempt (k + 1))
  let F := Continuation.flowOfMeasure q μ
  have hZero (i : ℕ) (hi : i ≤ k) : F.pi i t = 0 := by
    change (μ (Continuation.traverses i t)).toReal = 0
    have hSubset : Continuation.traverses i t ⊆ (S : Set (Continuation 0))ᶜ := by
      rintro C ⟨j, hj, hj'⟩ hC
      have h := hMissing (index ⟨C, hC⟩)
      simp only [Equiv.symm_apply_apply] at h
      exact h ((C.firstAttempt_eq_edge j (by omega) (by omega)).trans hj')
    rw [measure_mono_null hSubset hμ, ENNReal.toReal_zero]
  refine ⟨t, Finset.mem_Ioc.mpr ⟨by omega, ht⟩, ?_⟩
  rw [scheduleLawOutput_eq_flow]
  change (∑ i ∈ Finset.range t, F.pi i t * edgeWeight q i t) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range t, F.pi i t * xGrid q (k + 1) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ≤ k
      · simp [hZero i hi]
      · have hW : edgeWeight q i t ≤ xGrid q i := sub_le_self _ (xGrid_pos hq1 t).le
        have hx := (xGrid_strictAnti hq0 hq1).antitone (show k + 1 ≤ i by omega)
        exact mul_le_mul_of_nonneg_left (hW.trans hx) (F.nonneg i t)
    _ = F.rho t * xGrid q (k + 1) := by
      rw [← Finset.sum_mul, F.in_sum t (by omega)]
    _ ≤ xGrid q (k + 1) := mul_le_of_le_one_left (xGrid_pos hq1 _).le (F.rho_le_one t)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``scheduleLaw_exists_small_output_of_finite_carrier
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "scheduleLaw_exists_small_output_of_finite_carrier depends on disallowed axioms: {extra}"
