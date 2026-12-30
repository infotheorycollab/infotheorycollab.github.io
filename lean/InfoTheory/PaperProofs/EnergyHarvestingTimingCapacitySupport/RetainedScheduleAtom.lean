import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonCrossingCutTail
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedScheduleOutput
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCostRemoval
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalSlotWindow

/-! Bound actual schedule atoms from the discarded mass, retained visit
bounds, and the remaining survival tail. -/

noncomputable section

open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A schedule atom is either discarded, visits the final window, or crosses
that window on one long edge. Each case has the required polynomial bound
in the cutoff size. -/
theorem schedule_atom_bound_of_retained_visits {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Continuation 0)) (A : ℕ → ℕ → ℝ) (τ : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {c s lam B K₁ K₂ : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (hB : 0 ≤ B) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hExp₁ : Real.exp (-aParam q * (N : ℝ)) ≤ (N : ℝ) ^ (-s))
    (hExp₂ : Real.exp (-(c - aParam q * lam) * (N : ℝ)) ≤ (N : ℝ) ^ (-s)) :
    let bad := Continuation.overCost A τ
    let w := ((μ : Measure (Continuation 0)) badᶜ).toReal
    let ν := Continuation.retainedLaw μ badᶜ
    let R := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
    ((μ : Measure (Continuation 0)) bad).toReal ≤ K₁ * Real.exp (-aParam q * (N : ℝ)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ N → w * R.rho j ≤ B * (j : ℝ) ^ (-s)) →
    w * (R.toDistN hq0 hq1).surv N ≤ K₂ * Real.exp (-c * (N : ℝ)) →
    ∀ J : Continuation 0,
      ((μ : Measure (Continuation 0)) {J}).toReal ≤ (K₁ + B * lam ^ (-s) + K₂) * (N : ℝ) ^ (-s) := by
  intro bad w ν R hBad hVisit hTail J
  let C := K₁ + B * lam ^ (-s) + K₂
  have hCut : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPow0 : 0 ≤ (N : ℝ) ^ (-s) := Real.rpow_nonneg hCut.le _
  have hScaledB : 0 ≤ B * lam ^ (-s) := mul_nonneg hB (Real.rpow_nonneg hlam.le _)
  have hC₁ : K₁ ≤ C := by unfold C; linarith only [hScaledB, hK₂]
  have hC₂ : B * lam ^ (-s) ≤ C := by unfold C; linarith only [hK₁, hK₂]
  have hC₃ : K₂ ≤ C := by unfold C; linarith only [hK₁, hScaledB]
  change ((μ : Measure (Continuation 0)) {J}).toReal ≤ C * (N : ℝ) ^ (-s)
  by_cases hJ : J ∈ bad
  · have h : ((μ : Measure (Continuation 0)) {J}).toReal ≤ ((μ : Measure (Continuation 0)) bad).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.singleton_subset_iff.mpr hJ))
    exact (h.trans hBad).trans ((mul_le_mul_of_nonneg_left hExp₁ hK₁).trans
      (mul_le_mul_of_nonneg_right hC₁ hPow0))
  have hGood : MeasurableSet badᶜ := (Continuation.measurableSet_overCost A τ).compl
  have hAtom (E : Set (Continuation 0)) (hE : J ∈ E) :
      ((μ : Measure (Continuation 0)) {J}).toReal ≤ w * ((ν : Measure (Continuation 0)) E).toReal := by
    rw [Continuation.retainedLaw_weighted_apply μ hGood]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.mpr ⟨hE, hJ⟩))
  let j₀ := Nat.ceil (lam * (N : ℝ))
  have hj₀ : 1 ≤ j₀ := Nat.lt_ceil.mpr (by simpa using mul_pos hlam hCut : (0 : ℝ) < lam * (N : ℝ))
  by_cases hWindow : ∃ j ∈ Finset.Icc j₀ N, J ∈ Continuation.visits j
  · obtain ⟨j, hj, hJj⟩ := hWindow
    have hjL : lam * (N : ℝ) ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
    have hp : (j : ℝ) ^ (-s) ≤ lam ^ (-s) * (N : ℝ) ^ (-s) :=
      (Real.rpow_le_rpow_of_nonpos (mul_pos hlam hCut) hjL (neg_nonpos.mpr hs.le)).trans_eq
        (Real.mul_rpow hlam.le hCut.le)
    calc
      _ ≤ w * R.rho j := hAtom (Continuation.visits j) hJj
      _ ≤ B * (j : ℝ) ^ (-s) := hVisit j (hj₀.trans (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2
      _ ≤ (B * lam ^ (-s)) * (N : ℝ) ^ (-s) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hB
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hPow0
  · obtain ⟨k, hPrev, hNext, _⟩ := J.exists_edge_firstAttempt (g := N + 1) (by omega)
    let i := J.s k
    let t := J.s (k + 1)
    have hi : i ≤ N := by simpa [i] using Nat.lt_succ_iff.mp hPrev
    have ht : N < t := hNext
    have hi' : i < j₀ := by
      by_contra! h
      exact hWindow ⟨i, Finset.mem_Icc.mpr ⟨h, hi⟩, k, rfl⟩
    have hiLam : (i : ℝ) < lam * (N : ℝ) := Nat.lt_ceil.mp hi'
    have hμi : ((μ : Measure (Continuation 0)) {J}).toReal ≤ w * R.pi i t :=
      hAtom (Continuation.traverses i t) ⟨k, rfl, rfl⟩
    have hEdge := R.edge_le_surv_of_crosses_cut hq0 hq1 hi ht
    have hLeft : ((μ : Measure (Continuation 0)) {J}).toReal * xGrid q i ≤
        K₂ * Real.exp (-c * (N : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hμi (xGrid_pos hq1 i).le).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hEdge ENNReal.toReal_nonneg).trans hTail
    have hXi : Real.exp (-aParam q * (lam * (N : ℝ))) ≤ xGrid q i := by
      rw [xGrid_eq_exp_aParam hq1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hiLam.le
        (neg_nonpos.mpr (aParam_pos hq0 hq1).le))
    have hProd : Real.exp (-(c - aParam q * lam) * (N : ℝ)) *
        Real.exp (-aParam q * (lam * (N : ℝ))) = Real.exp (-c * (N : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hRight : K₂ * Real.exp (-c * (N : ℝ)) ≤
        (K₂ * Real.exp (-(c - aParam q * lam) * (N : ℝ))) * xGrid q i := by
      rw [← hProd, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hXi (mul_nonneg hK₂ (Real.exp_pos _).le)
    have h := (mul_le_mul_iff_left₀ (xGrid_pos hq1 i)).mp (hLeft.trans hRight)
    exact h.trans ((mul_le_mul_of_nonneg_left hExp₂ hK₂).trans
      (mul_le_mul_of_nonneg_right hC₃ hPow0))

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``schedule_atom_bound_of_retained_visits
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "schedule_atom_bound_of_retained_visits depends on disallowed axioms: {extra}"
