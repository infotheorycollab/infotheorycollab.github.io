import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalHistoryError
import Mathlib.Probability.Martingale.Basic
import Lean.Util.CollectAxioms

/-! The natural filtration and centered cumulative sums on a finite recorded path. -/

noncomputable section

open MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The recorded history at time (n), frozen after the observation horizon. -/
def mprHistoryPrefix {N : ℕ} (L n : ℕ) (h : List (MprSlot N)) : List (MprSlot N) :=
  h.drop (L - n)

/-- The information available after (n) slots of a finite recorded path. -/
def mprHistoryFiltration (N L : ℕ) : Filtration ℕ (mprHistoryMeasurableSpace N) where
  seq n := MeasurableSpace.comap (mprHistoryPrefix L n) (mprHistoryMeasurableSpace N)
  mono' := by
    intro n k hnk
    have he : (L - k) + ((L - n) - (L - k)) = L - n := by omega
    have hfun : (mprHistoryPrefix L n : List (MprSlot N) → _) =
        List.drop ((L - n) - (L - k)) ∘ mprHistoryPrefix L k := by
      funext h
      simp [mprHistoryPrefix, he]
    change (mprHistoryMeasurableSpace N).comap (mprHistoryPrefix L n) ≤
      (mprHistoryMeasurableSpace N).comap (mprHistoryPrefix L k)
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_discrete : Measurable (List.drop ((L - n) - (L - k)) :
        List (MprSlot N) → List (MprSlot N))).comap_le
  le' n := (Measurable.of_discrete : Measurable (mprHistoryPrefix (N := N) L n)).comap_le

/-- The cumulative sum of increments evaluated on the path after each slot.
The process is constant after time (L). -/
def mprHistorySum {N : ℕ} (L : ℕ) (d : ℕ → List (MprSlot N) → ℝ) :
    ℕ → List (MprSlot N) → ℝ
  | 0 => 0
  | n + 1 => fun h => mprHistorySum L d n h +
      if n < L then d n (mprHistoryPrefix L (n + 1) h) else 0

/-- Centering on arbitrary events of the actual past gives a square-integrable
martingale on the recorded path. -/
theorem mprHistorySum_martingale {N : ℕ} (L : ℕ)
    (μ : Measure (List (MprSlot N))) [IsFiniteMeasure μ]
    (d : ℕ → List (MprSlot N) → ℝ)
    (hLp : ∀ n < L, MemLp (fun h => d n (mprHistoryPrefix L (n + 1) h)) 2 μ)
    (hZero : ∀ n < L, ∀ E : Set (List (MprSlot N)),
      ∫ h in mprHistoryPrefix L n ⁻¹' E, d n (mprHistoryPrefix L (n + 1) h) ∂μ = 0) :
    Martingale (mprHistorySum L d) (mprHistoryFiltration N L) μ ∧
      ∀ n, MemLp (mprHistorySum L d n) 2 μ := by
  let F := mprHistoryFiltration N L
  have hmeas : ∀ n, @Measurable _ _ (F n) inferInstance (mprHistorySum L d n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hP : @Measurable _ _ (F (n + 1)) (mprHistoryMeasurableSpace N)
          (mprHistoryPrefix L (n + 1)) := comap_measurable _
      by_cases h : n < L
      · simp only [mprHistorySum, if_pos h]
        change @Measurable _ _ (F (n + 1)) inferInstance
          (mprHistorySum L d n + d n ∘ mprHistoryPrefix L (n + 1))
        exact (ih.mono (F.mono (Nat.le_succ n)) le_rfl).add
          ((Measurable.of_discrete : Measurable (d n)).comp hP)
      · simpa only [mprHistorySum, if_neg h, add_zero] using
          ih.mono (F.mono (Nat.le_succ n)) le_rfl
  have hsq (n : ℕ) : MemLp (mprHistorySum L d n) 2 μ := by
    induction n with
    | zero => exact MemLp.zero
    | succ n ih =>
      by_cases h : n < L
      · simp only [mprHistorySum, if_pos h]
        change MemLp (mprHistorySum L d n + fun h => d n (mprHistoryPrefix L (n + 1) h)) 2 μ
        exact ih.add (hLp n h)
      · simpa only [mprHistorySum, if_neg h, add_zero] using ih
  have hI (n : ℕ) : Integrable (mprHistorySum L d n) μ := (hsq n).integrable (by norm_num)
  refine ⟨martingale_of_setIntegral_eq_succ (fun n => (hmeas n).stronglyMeasurable) hI ?_, hsq⟩
  intro n E hE
  by_cases hn : n < L
  · obtain ⟨E', -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
    simp only [mprHistorySum, if_pos hn]
    rw [integral_add (hI n).integrableOn ((hLp n hn).integrable (by norm_num)).integrableOn,
      hZero n hn E', add_zero]
  · simp only [mprHistorySum, if_neg hn, add_zero]

open Lean Elab Command in
run_cmd do
  for n in #[``mprHistorySum_martingale] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
