import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Dichotomy
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Direct
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeIndependence
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeRetention

/-! Operational statements for finite uniformizable bijective channels. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section
variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {Xp Yp : I → Type} [∀ i, Fintype (Xp i)] [∀ i, Fintype (Yp i)]
  [∀ i, Nonempty (Xp i)] [∀ i, Nonempty (Yp i)]
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i) (hu : Uniformizable φ ψ μ)

def boundedAux := {a | ∃ K : Z → Msg Zp → Fin (bound (Msg Zp) I) → ℝ,
  Valid K ∧ gains μ proj K = a}

theorem bounded_eq : boundedAux μ = auxSet μ :=
  Set.ext fun a ↦ (mem_tuples_iff μ proj a).symm

include hu
theorem exact_region :
    capacity φ ψ μ true = region (baseline μ) (common μ) (auxSet μ) ∧
    IsCompact (capacity φ ψ μ true) ∧ Convex ℝ (capacity φ ψ μ true) ∧
    capacity φ ψ μ true = region (baseline μ) (common μ) (boundedAux μ) := by
  rw [feedback_eq φ ψ μ (Direct.direct_coding μ φ ψ hu),bounded_eq]
  exact ⟨rfl,compact_region (isCompact_tuples μ proj),convex_region (convex_tuples μ proj),rfl⟩

variable [Nonempty I]

theorem nofeedback_cuts :
    capacity φ ψ μ false = poly (baseline μ) (common μ) ∧
    sumCap (capacity φ ψ μ false) = (∑ i, baseline μ i) + common μ ∧
    ∀ R ∈ capacity φ ψ μ true, (∀ i, R i ≤ baseline μ i + common μ) ∧
      (∑ i, R i) ≤ (∑ i, baseline μ i) + common μ + total μ := by
  rw [nofeedback_eq φ ψ μ (Direct.direct_coding μ φ ψ hu),(exact_region μ φ ψ hu).1]
  exact ⟨rfl,(poly_peak (baseline_nonneg μ) (common_nonneg μ)).csSup_eq,fun _ ↦ cuts μ⟩

theorem feedback_sum :
    sumCap (capacity φ ψ μ true) = (∑ i, baseline μ i) + common μ + total μ -
      relaxed (boundedAux μ) (total μ) (common μ) := by
  rw [(exact_region μ φ ψ hu).1,bounded_eq]
  exact sum_formula μ (common_nonneg μ)

theorem feedback_strict :
    sumCap (capacity φ ψ μ false) < sumCap (capacity φ ψ μ true) ↔
      0 < common μ ∧ ¬ conditionalProduct μ := by
  rw [(nofeedback_cuts μ φ ψ hu).2.1,(exact_region μ φ ψ hu).1,
    ← sub_pos,← T_base_positive_iff]
  exact strict_gain μ (common_nonneg μ)

theorem feedback_bounds (ht : 0 < total μ) :
    0 < total μ / ((Fintype.card I:ℝ)-1) ∧
    total μ / ((Fintype.card I:ℝ)-1) ≤ rmin μ ∧
    total μ * min 1 (common μ / rmin μ) ≤
      sumCap (capacity φ ψ μ true) - sumCap (capacity φ ψ μ false) ∧
    sumCap (capacity φ ψ μ true) - sumCap (capacity φ ψ μ false) ≤
      min (((Fintype.card I:ℝ)-1)*common μ) (total μ) := by
  rw [(nofeedback_cuts μ φ ψ hu).2.1,(exact_region μ φ ψ hu).1]
  exact sandwich μ (common_nonneg μ) ht

theorem feedback_threshold :
    sumCap (capacity φ ψ μ true) = (∑ i, baseline μ i) + common μ + total μ ↔
      wyner (boundedAux μ) (total μ) ≤ common μ := by
  rw [(exact_region μ φ ψ hu).1,bounded_eq,← threshold μ (common_nonneg μ),
    gainAt,sub_eq_iff_eq_add']

theorem feedback_algorithm [Nonempty Z] [∀ i, Nonempty (Zp i)]
    [DecidableEq Z] [∀ i, DecidableEq (Zp i)] [DecidableEq (∀ i, Zp i)]
    (p : Bundle Z Zp → ℚ) (hp : ∀ a, (p a:ℝ) = μ.pmf a) (ε : ℚ) (hε : 0 < ε) :
    let out := solve p proj ε
    (∀ j, ValidCell (out.2 j)) ∧ |(out.1 : ℝ) - sumCap (capacity φ ψ μ true)| ≤ ε ∧
      Metric.hausdorffDist (cellUnion out.2) (capacity φ ψ μ true) ≤ ε := by
  rw [(exact_region μ φ ψ hu).1]
  exact approximate_region μ p hp ε hε

end
end InfoTheory.PaperProofs.Dmbc
