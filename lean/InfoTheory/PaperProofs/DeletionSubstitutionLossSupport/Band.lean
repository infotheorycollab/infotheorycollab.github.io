import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Pairs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MeasureTheory Filter Topology
structure Regular (b : Test) (T B : ℝ) : Prop where
  measurable : Measurable b
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |b z| ≤ C
  support : ∀ z, z ∉ Set.Ico 0 T ×ˢ Set.Ico 0 B → b z = 0
  continuous : ∀ᵐ z ∂volume, ContinuousAt b z

variable {k : ℕ} {b : Test} {T B m C : ℝ}

theorem forward_band (h : Regular b T B) (hm : 0 < m) (H ρ : ℝ) (i j : Fin k)
    (hne : forward b H m ρ i j ≠ 0) :
    i.val < j.val ∧ j.val-i.val ≤ ⌊B*m⌋₊ := by
  unfold forward at hne
  split at hne
  next hij =>
    have hn : ((j.val:ℝ)-i.val)/m < B := by
      by_contra hl
      exact hne (by rw [h.support _ (fun h => hl h.2.2),mul_zero])
    refine ⟨hij,Nat.le_floor ?_⟩
    rw [Nat.cast_sub hij.le]
    exact ((div_lt_iff₀ hm).mp hn).le
  next => contradiction

theorem forward_bound (hc : ∀ z, |b z| ≤ C) (hC : 0 ≤ C) (H m ρ : ℝ) (i j : Fin k) :
    |forward b H m ρ i j| ≤ ρ^2*C := by
  unfold forward
  split
  · rw [abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_left (hc _) (sq_nonneg _)
  · rw [abs_zero]; positivity

theorem band_sum (g : Fin k → ℝ) (D : ℕ) (d : Fin k → ℕ)
    (hd : ∀ i, g i ≠ 0 → d i < D)
    (hi : ∀ i j, g i ≠ 0 → g j ≠ 0 → d i = d j → i = j)
    (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) :
    ∑ i, |g i| ≤ D*C := by
  classical
  let s := Finset.univ.filter (fun i => g i ≠ 0)
  have he : s.card ≤ D := by
    rw [← Finset.card_range D]
    apply Finset.card_le_card_of_injOn d
    · exact fun i h => Finset.mem_range.mpr (hd i (Finset.mem_filter.mp h).2)
    · exact fun i h j h' => hi i j (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2
  calc
    _ = ∑ i ∈ s, |g i| := by
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro i _ h
      have hz : g i = 0 := by simpa [s] using h
      simp [hz]
    _ ≤ ∑ _ ∈ s, C := Finset.sum_le_sum fun i _ => hg i
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr

theorem row_sum (h : Regular b T B) (hB : 0 < B) (hm : 0 < m) (H ρ : ℝ)
    (hC : 0 ≤ C) (hc : ∀ z, |b z| ≤ C) (i : Fin k) :
    ∑ j, |(pairForm k b H m ρ).c i j| ≤ 2*(B*m)*(ρ^2*C) := by
  let D := ⌊B*m⌋₊
  have hu : ∑ j, |forward b H m ρ i j| ≤ D*(ρ^2*C) :=
    band_sum _ D (fun j => j.val-i.val-1)
      (fun j hj => by have := forward_band h hm H ρ i j hj; unfold D; omega)
      (fun j l hj hl he => by
        have := forward_band h hm H ρ i j hj
        have := forward_band h hm H ρ i l hl
        ext
        omega) (by positivity) (forward_bound hc hC H m ρ i)
  have hv : ∑ j, |forward b H m ρ j i| ≤ D*(ρ^2*C) :=
    band_sum _ D (fun j => i.val-j.val-1)
      (fun j hj => by have := forward_band h hm H ρ j i hj; unfold D; omega)
      (fun j l hj hl he => by
        have := forward_band h hm H ρ j i hj
        have := forward_band h hm H ρ l i hl
        ext
        omega) (by positivity) (fun j => forward_bound hc hC H m ρ j i)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    abs_add_le (forward b H m ρ i j) (forward b H m ρ j i))).trans
  rw [Finset.sum_add_distrib]
  have hx : (D:ℝ)*(ρ^2*C) ≤ B*m*(ρ^2*C) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  linarith

run_cmd do
  for result in #[``forward_band, ``forward_bound, ``band_sum, ``row_sum] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
