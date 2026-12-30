import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Subset-sum regions and common-rate splitting for the generalized Dueck channel. -/
open Finset
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section

variable {I : Type*} [Fintype I]

def poly (b : I → ℝ) (d : ℝ) : Set (I → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, R i ≤ d + ∑ i ∈ S, b i}

def region (B : I → ℝ) (c : ℝ) (A : Set (ℝ × (I → ℝ))) : Set (I → ℝ) :=
  {R | ∃ a ∈ A, a.1 ≤ c ∧ R ∈ poly (B + a.2) (c - a.1)}

def sumCap (S : Set (I → ℝ)) := sSup ((fun R ↦ ∑ i, R i) '' S)

theorem split {b R : I → ℝ} {d : ℝ} (hd : 0 ≤ d) (hR : ∀ i, 0 ≤ R i) :
    R ∈ poly b d ↔ ∃ s : I → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i) ≤ d ∧ ∀ i, R i ≤ b i + s i := by
  classical
  constructor
  · intro h
    let S := univ.filter fun i ↦ b i < R i
    refine ⟨fun i ↦ max 0 (R i - b i), fun i ↦ le_max_left _ _, ?_, fun i ↦ ?_⟩
    · have eq : (∑ i, max 0 (R i - b i)) = ∑ i ∈ S, (R i - b i) := by
        unfold S
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split
        · exact max_eq_right (by linarith)
        · exact max_eq_left (by linarith)
      rw [eq, sum_sub_distrib]
      by_cases hs : S.Nonempty
      · linarith [h.2 S hs]
      · simpa [not_nonempty_iff_eq_empty.mp hs] using hd
    · linarith [le_max_right (0:ℝ) (R i - b i)]
  · rintro ⟨s,hs,hsum,hr⟩
    refine ⟨hR, fun S _ ↦ ?_⟩
    have u := sum_le_sum (s := S) (fun i _ ↦ hr i)
    rw [sum_add_distrib] at u
    have v : ∑ i ∈ S, s i ≤ ∑ i, s i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ ↦ hs i)
    linarith

end
end InfoTheory.PaperProofs.Dmbc
