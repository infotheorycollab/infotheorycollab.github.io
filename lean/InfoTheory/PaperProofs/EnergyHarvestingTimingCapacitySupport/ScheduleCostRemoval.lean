import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawFlow

/-! Removing the schedules with any expensive edge costs at most the total
expected edge cost divided by the threshold. -/

noncomputable section

open scoped ENNReal
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

/-- Schedules containing some consecutive edge whose cost exceeds `τ`. -/
def overCost (A : ℕ → ℕ → ℝ) (τ : ℝ) : Set (Continuation 0) :=
  {C | ∃ k, τ < A (C.s k) (C.s (k + 1))}

theorem measurableSet_overCost (A : ℕ → ℕ → ℝ) (τ : ℝ) : MeasurableSet (overCost A τ) := by
  have hSet : overCost A τ = ⋃ k : ℕ, {C : Continuation 0 | τ < A (C.s k) (C.s (k + 1))} := by
    ext C
    simp only [overCost, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hSet]
  refine MeasurableSet.iUnion fun k => measurableSet_lt measurable_const ?_
  exact (measurable_of_countable (fun x : ℕ × ℕ => A x.1 x.2)).comp
    ((measurable_schedule_coordinate k).prodMk (measurable_schedule_coordinate (k + 1)))

theorem traverses_subset_overCost {A : ℕ → ℕ → ℝ} {τ : ℝ} {i j : ℕ} (h : τ < A i j) :
    traverses i j ⊆ overCost A τ := by
  rintro C ⟨k, h₁, h₂⟩
  exact ⟨k, by simpa only [h₁, h₂] using h⟩

/-- A finite expected edge cost bounds the probability that any edge cost
in the realized schedule exceeds a positive threshold. -/
theorem measure_overCost_le {q : ℝ} (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℝ) (hA : ∀ i j, i < j → 0 ≤ A i j) {τ : ℝ} (hτ : 0 < τ)
    (hs : Summable (fun j => ∑ i ∈ Finset.range j, (flowOfMeasure q μ).pi i j * A i j)) :
    (μ (overCost A τ)).toReal ≤ (∑' j, ∑ i ∈ Finset.range j, (flowOfMeasure q μ).pi i j * A i j) / τ := by
  let col (F : DAGFlow q) (j : ℕ) := ∑ i ∈ Finset.range j, F.pi i j * A i j
  let F := flowOfMeasure q μ
  let f (C : Continuation 0) (j : ℕ) := col (C.pathFlow q) j
  have hCol0 (D : DAGFlow q) (j : ℕ) : 0 ≤ col D j :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (D.nonneg i j) (hA i j (Finset.mem_range.mp hi)))
  have hInt (j : ℕ) : Integrable (fun C => f C j) μ := integrable_pathFlow_column q μ A j
  have hL : (∫⁻ C, ∑' j, ENNReal.ofReal (f C j) ∂μ) = ENNReal.ofReal (∑' j, col F j) := by
    rw [lintegral_tsum (fun j => (hInt j).aemeasurable.ennreal_ofReal)]
    have h (j : ℕ) : (∫⁻ C, ENNReal.ofReal (f C j) ∂μ) = ENNReal.ofReal (col F j) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hInt j) (Eventually.of_forall (fun C => hCol0 _ j))]
      exact congrArg ENNReal.ofReal (integral_pathFlow_column q μ A j)
    simp_rw [h]
    exact (ENNReal.ofReal_tsum_of_nonneg (hCol0 F) hs).symm
  have hDom (C : Continuation 0) : (overCost A τ).indicator (fun _ => ENNReal.ofReal τ) C ≤
      ∑' j, ENNReal.ofReal (f C j) := by
    by_cases hC : C ∈ overCost A τ
    · rw [Set.indicator_of_mem hC]
      obtain ⟨k, hk⟩ := hC
      let i := C.s k
      let j := C.s (k + 1)
      have hij : i < j := C.strictMono (Nat.lt_succ_self k)
      have hPi : (C.pathFlow q).pi i j = 1 := by
        simp only [pathFlow, show ∃ l, C.s l = i ∧ C.s (l + 1) = j from ⟨k, rfl, rfl⟩,
          ↓reduceIte]
      have hColumn : A i j ≤ f C j := by
        have hOne := Finset.single_le_sum (fun l hl => mul_nonneg ((C.pathFlow q).nonneg l j)
          (hA l j (Finset.mem_range.mp hl))) (Finset.mem_range.mpr hij)
        simpa only [hPi, one_mul] using hOne
      exact (ENNReal.ofReal_le_ofReal (hk.le.trans hColumn)).trans (le_tsum (fun k => ENNReal.ofReal (f C k)) j)
    · rw [Set.indicator_of_notMem hC]
      exact bot_le
  have h := lintegral_mono (μ := μ) hDom
  rw [lintegral_indicator_const (measurableSet_overCost A τ), hL] at h
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le,
    ENNReal.toReal_ofReal (tsum_nonneg (hCol0 F))] at hReal
  exact (le_div_iff₀ hτ).mpr (by simpa only [mul_comm τ] using hReal)

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``Continuation.measurableSet_overCost, ``Continuation.traverses_subset_overCost,
      ``Continuation.measure_overCost_le] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
