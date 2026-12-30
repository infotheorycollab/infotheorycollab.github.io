import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuadraticAgreement

/-! Proposition 3(2) with its published second-order input explicit, and the expansion in Corollary 1 from degree four onwards, before the strict lower bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Gevrey
open scoped Topology

variable {E : ℝ → ℝ}

theorem IsGapExpansion.from_four (h : IsGapExpansion E) (hk : BenchmarkAgreement)
    (m : ℕ) (hm : 4 ≤ m) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
      (∃ X, Source d X) ∧ ∀ X, Source d X → ∃ I : ℝ,
        Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
        |binaryDeletionCapacity d-I-
          ∑ j ∈ range (m-3), gapCoeff E (j+4)*d^(j+4)| ≤ D*d^(m+1) := by
  obtain ⟨D,r,hD,hr,he⟩ := h m
  refine ⟨D,r,hD,hr,fun d hd hu => ⟨(he d hd hu).1,fun X hx => ?_⟩⟩
  obtain ⟨I,hI,_,hb⟩ := (he d hd hu).2 X hx
  refine ⟨I,hI,?_⟩
  have hs : (∑ j ∈ range m, gapCoeff E (j+1)*d^(j+1)) =
      ∑ j ∈ range (m-3), gapCoeff E (j+4)*d^(j+4) := by
    conv => lhs; rw [show m = 3+(m-3) by omega,sum_range_add]
    have hz : (∑ j ∈ range 3, gapCoeff E (j+1)*d^(j+1)) = 0 := by
      simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd,h.first.1,h.second hk,
        h.cubic_zero hk,zero_mul,zero_add]
    rw [hz,zero_add]
    exact sum_congr rfl (fun j _ => by rw [show 3+j+1 = j+4 by omega])
  rwa [hs] at hb

theorem quartic_gap (hk : BenchmarkAgreement) :
    ∃ E, IsGapExpansion E ∧
      bitCoeff Spectral.finitePressure 1000 3 = rightCoeff E 3 ∧
      0 ≤ gapNats E 4 ∧
      ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
        (∃ X, Source d X) ∧ ∀ X, Source d X → ∃ I : ℝ,
          Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
          |(binaryDeletionCapacity d-I)*log 2-gapNats E 4*d^4| ≤ D*d^5 := by
  obtain ⟨E,h,_⟩ := gap_expansion
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨D,r,hD,hr,he⟩ := h.fourth hk
  refine ⟨E,h,sub_eq_zero.mp (h.cubic_zero hk),mul_nonneg (h.fourth_nonneg hk) hl.le,
    D*log 2,r,by positivity,hr,fun d hd hu => ⟨(he d hd hu).1,fun X hx => ?_⟩⟩
  obtain ⟨I,hI,hb⟩ := (he d hd hu).2 X hx
  refine ⟨I,hI,?_⟩
  rw [gapNats,mul_right_comm (gapCoeff E 4),← sub_mul,abs_mul,abs_of_pos hl,
    mul_right_comm D]
  exact mul_le_mul_of_nonneg_right hb hl.le

open Lean in
run_cmd do
  for nm in #[``IsGapExpansion.from_four,``quartic_gap] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
