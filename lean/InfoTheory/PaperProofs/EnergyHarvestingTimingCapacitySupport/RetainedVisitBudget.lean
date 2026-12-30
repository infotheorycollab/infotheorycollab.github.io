import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonCrossingCutTail
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedScheduleOutput
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCostRemoval

/-! Realize the retained visit-mass induction for an actual restricted
schedule law. Free cut edges come directly from the crossing margin. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

/-- Removing all schedules with an edge above the threshold removes that
edge's entire retained mass. -/
theorem retainedLaw_expensive_edge_zero {q : ℝ} (μ : ProbabilityMeasure (Continuation 0))
    (A : ℕ → ℕ → ℝ) {τ : ℝ} {i j : ℕ} (hij : τ < A i j) :
    let S := (overCost A τ)ᶜ
    let w := ((μ : Measure (Continuation 0)) S).toReal
    w * (flowOfMeasure q (retainedLaw μ S : Measure (Continuation 0))).pi i j = 0 := by
  intro S w
  have hS : MeasurableSet S := (measurableSet_overCost A τ).compl
  change w * ((retainedLaw μ S : Measure (Continuation 0)) (traverses i j)).toReal = 0
  rw [retainedLaw_weighted_apply μ hS]
  have hEmpty : traverses i j ∩ S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun C h => h.2 (traverses_subset_overCost hij h.1)
  rw [hEmpty, measure_empty, ENNReal.toReal_zero]

/-- The retained visit-mass estimate for a probability measure over actual
schedules satisfying the output ratio cap through slot `N`. -/
theorem exists_retainedLaw_visit_bound {q s k lam c₃ C₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < capNats q) (hca : capNats q < aParam q) (hs : 0 < s)
    (hk : 0 < k) (hk1 : k < q / (1 - q)) (hlam : 0 < lam) (hlam1 : lam < capNats q / aParam q)
    (hθ : k / (q * (1 + k)) < lam ^ s) (hc₃ : 0 < c₃) (hC₂ : 0 < C₂) (j₀ : ℕ)
    (A : ℕ → ℕ → ℝ)
    (hCross : ∀ i h j l, i < h → h < j → j < l → tauMargin q j < max (A i l) (A h j)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (μ : ProbabilityMeasure (Continuation 0)) (N : ℕ) (τ : ℝ), τ ≤ tauMargin q N →
      let S := (overCost A τ)ᶜ
      let w := ((μ : Measure (Continuation 0)) S).toReal
      let R := flowOfMeasure q (retainedLaw μ S : Measure (Continuation 0))
      let p := R.toDistN hq0 hq1
      (∀ j : ℕ, j₀ ≤ j → j ≤ N →
        w * R.outP j + xGrid q j * (w * R.rho j) ≤ k * (w * p.surv j) ∧
        c₃ * Real.exp (-capNats q * (j : ℝ)) ≤ w * p.surv j ∧
        w * R.outP j + xGrid q j * (w * R.rho j) ≤ C₂ * Real.exp (-capNats q * (j : ℝ))) →
      ∀ j : ℕ, 1 ≤ j → j ≤ N → w * R.rho j ≤ B * (j : ℝ) ^ (-s) := by
  obtain ⟨B, hB, hDecay⟩ := retained_visit_decay hq0 hq1 hc hca hs hk hk1 hlam hlam1 hθ hc₃ hC₂ j₀
  refine ⟨B, hB, fun μ N τ hτ => ?_⟩
  intro S w R p hCap
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hw1 : w ≤ 1 := by
    change ((μ : Measure (Continuation 0)) S).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (μ : Measure (Continuation 0))))
  let pi (i j : ℕ) := w * R.pi i j
  let ρ (j : ℕ) := w * R.rho j
  let pp (j : ℕ) := w * R.outP j
  let tail (j : ℕ) := w * p.surv (j - 1)
  have hTail (j : ℕ) : tail (j + 1) = w * p.surv j := by simp [tail]
  have hEdgeGood (i j : ℕ) (h : 0 < pi i j) : A i j ≤ τ :=
    le_of_not_gt (fun hA => h.ne' (retainedLaw_expensive_edge_zero (q := q) μ A hA))
  have hCut (i j : ℕ) (hij : i < j) (hj : j ≤ N) (hi : 0 < pi i j) : ∀ h l, h < i → j < l → R.pi h l = 0 := by
    have hw : 0 < w := by
      by_contra! h
      exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h (R.nonneg i j))
    have hτj : τ ≤ tauMargin q j := by
      apply hτ.trans
      unfold tauMargin
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((xGrid_strictAnti hq0 hq1).antitone hj)
        (mul_nonneg (aParam_pos hq0 hq1).le (sq_nonneg q))) (by unfold rParam; linarith only [hq1])
    intro h l hhi hjl
    apply le_antisymm _ (R.nonneg h l)
    by_contra! hPos
    have hA := hEdgeGood h l (mul_pos hw hPos)
    have hB := hEdgeGood i j hi
    exact (not_lt_of_ge ((max_le hA hB).trans hτj)) (hCross h i j l hhi hij hjl)
  apply hDecay N pi ρ pp tail
  · exact fun i j => mul_nonneg hw0 (R.nonneg i j)
  · intro i j h
    simp only [pi, R.upper i j h, mul_zero]
  · exact fun j => ⟨mul_nonneg hw0 (R.rho_nonneg j), mul_le_of_le_one_right hw0 (R.rho_le_one j) |>.trans hw1⟩
  · intro j hj
    simp only [pi, ρ, ← Finset.mul_sum, R.in_sum j (by omega)]
  · intro j _
    unfold pp DAGFlow.outP
    simp only [pi, Finset.mul_sum, mul_assoc]
  · intro i j hij hj hi
    have h := (R.local_non_crossing_surv_bounds hq0 hq1 hij (hCut i j hij hj hi)).1
    rw [hTail]
    have hScaled := mul_le_mul_of_nonneg_left h hw0
    have hEq : w * ((R.rho i - R.pi i j) * xGrid q i +
        (∑ h ∈ Finset.Ico (i + 1) j, R.rho h * xGrid q h) + xGrid q j) =
        (ρ i - pi i j) * xGrid q i + (∑ h ∈ Finset.Ico (i + 1) j, ρ h * xGrid q h) + w * xGrid q j := by
      simp only [ρ, pi, mul_add, Finset.mul_sum, mul_assoc]
      ring
    rw [hEq] at hScaled
    have hx : w * xGrid q j ≤ xGrid q j / q := by
      apply (mul_le_of_le_one_left (xGrid_pos hq1 j).le hw1).trans
      rw [le_div_iff₀ hq0]
      exact mul_le_of_le_one_right (xGrid_pos hq1 j).le hq1.le
    exact hScaled.trans (add_le_add_right hx _)
  · intro i j hij hj hi
    rw [hTail]
    exact (mul_le_mul_of_nonneg_left (R.local_non_crossing_surv_bounds hq0 hq1 hij (hCut i j hij hj hi)).2 hw0).trans
      (mul_le_of_le_one_left (div_nonneg (xGrid_pos hq1 i).le hq0.le) hw1)
  · intro j hj hNj
    simpa only [pp, ρ, hTail] using hCap j hj hNj

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``Continuation.retainedLaw_expensive_edge_zero, ``Continuation.exists_retainedLaw_visit_bound] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
