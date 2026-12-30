import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.Order.BigOperators.Group.List
import Lean.Util.CollectAxioms

/-! The potential of the known and conditional cells in a genie state. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

/-- A genie state records one entry per known undelivered singleton and the
intensity of each cell known to contain at least one or at least two points.
Delivered cells and the fresh region contribute zero. -/
structure PotentialState where
  knownSingletons : ℕ
  atLeastOne : List ℝ
  atLeastTwo : List ℝ
  one_nonneg : ∀ x ∈ atLeastOne, 0 ≤ x
  two_nonneg : ∀ x ∈ atLeastTwo, 0 ≤ x

/-- The empty state has no known or conditional cells. -/
def PotentialState.empty : PotentialState :=
  ⟨0, [], [], by simp, by simp⟩

/-- The potential in the reduction theorem. -/
noncomputable def PotentialState.potential (S : PotentialState) (c : ℝ)
    (ψ₁ ψ₂ : ℝ → ℝ) : ℝ :=
  (1 - c) * S.knownSingletons + (S.atLeastOne.map ψ₁).sum + (S.atLeastTwo.map ψ₂).sum

@[simp]
theorem PotentialState.potential_empty (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    PotentialState.empty.potential c ψ₁ ψ₂ = 0 := by
  simp [PotentialState.empty, PotentialState.potential]

theorem PotentialState.potential_nonneg (S : PotentialState) {c : ℝ} (hc : c ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (h₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x) :
    0 ≤ S.potential c ψ₁ ψ₂ := by
  have hOne : 0 ≤ (S.atLeastOne.map ψ₁).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h₁ x (S.one_nonneg x hx)
  have hTwo : 0 ≤ (S.atLeastTwo.map ψ₂).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h₂ x (S.two_nonneg x hx)
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _)) hOne) hTwo

/-- A state determined by a measurable finite-range transcript has integrable
potential. No uniform bound over all possible horizons is required. -/
theorem potential_integrable_of_history {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (history : Ω → H)
    (hMeas : @Measurable Ω H _ ⊤ history)
    (hFinite : (Set.range history).Finite) (state : H → PotentialState)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    Integrable (fun ω => (state (history ω)).potential c ψ₁ ψ₂) μ := by
  let value : H → ℝ := fun h => (state h).potential c ψ₁ ψ₂
  have hv : @Measurable H ℝ ⊤ _ value := fun _ _ => trivial
  have hmag : (Set.range (fun ω => ‖value (history ω)‖)).Finite := by
    rw [Set.range_comp' (fun h => ‖value h‖) history]
    exact hFinite.image (fun h => ‖value h‖)
  obtain ⟨C, hC⟩ := hmag.bddAbove
  exact Integrable.of_bound (hv.comp hMeas).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC (Set.mem_range_self ω))

open Lean Elab Command in
run_cmd do
  for name in [``PotentialState.potential_empty, ``PotentialState.potential_nonneg,
      ``potential_integrable_of_history] do
    let extra := (← Lean.collectAxioms name).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
