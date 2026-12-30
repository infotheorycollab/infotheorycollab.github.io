import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WindowOdd

/-! The published quadratic agreement is isolated as an explicit input. The pressure comparison then gives equality through the cubic term. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

/-- The consequence of Kanoria and Montanari, IEEE Trans. Inf. Theory (2013),
Theorem I.1, needed for the comparison. Both rates are measured in bits.
This proposition is an external input to the low-order identification. -/
def BenchmarkAgreement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
    ∀ X, Source d X → ∀ I : ℝ,
      Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) →
      binaryDeletionCapacity d - I ≤ ε*d^2

variable {E : ℝ → ℝ}

theorem IsGapExpansion.second (h : IsGapExpansion E) (hk : BenchmarkAgreement) :
    gapCoeff E 2 = 0 := by
  obtain ⟨h1,h2,_⟩ := h.first
  by_contra hn
  have hp := lt_of_le_of_ne h2 (Ne.symm hn)
  obtain ⟨D,r,hD,hr,he⟩ := h 2
  obtain ⟨s,hs,hu⟩ := hk (gapCoeff E 2/2) (half_pos hp)
  let d := min (min r s) (gapCoeff E 2/(4*D))
  have hd : 0 < d := by unfold d; positivity
  have ht : d ≤ min r s := min_le_left _ _
  have hw : d*(4*D) ≤ gapCoeff E 2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨⟨X,hx⟩,hy⟩ := he d hd (le_min_iff.mp ht).1
  obtain ⟨I,hI,_,hb⟩ := hy X hx
  have hc := hu d hd (le_min_iff.mp ht).2 X hx I hI
  simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd,h1,zero_mul,zero_add] at hb
  linarith [(abs_le.mp hb).1,mul_le_mul_of_nonneg_right hw (sq_nonneg d),
    mul_pos hp (pow_pos hd 2)]

theorem IsGapExpansion.cubic_zero (h : IsGapExpansion E) (hk : BenchmarkAgreement) :
    gapCoeff E 3 = 0 := h.first.2.2 (h.second hk)

theorem IsGapExpansion.fourth (h : IsGapExpansion E) (hk : BenchmarkAgreement) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
      (∃ X, Source d X) ∧ ∀ X, Source d X → ∃ I : ℝ,
        Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
        |binaryDeletionCapacity d-I-gapCoeff E 4*d^4| ≤ D*d^5 := by
  obtain ⟨D,r,hD,hr,he⟩ := h 4
  refine ⟨D,r,hD,hr,fun d hd hu => ⟨(he d hd hu).1,fun X hx => ?_⟩⟩
  obtain ⟨I,hI,_,hb⟩ := (he d hd hu).2 X hx
  refine ⟨I,hI,?_⟩
  simpa only [sum_range_succ,sum_range_zero,Nat.reduceAdd,h.first.1,
    h.second hk,h.cubic_zero hk,zero_mul,zero_add] using hb

theorem IsGapExpansion.fourth_nonneg (h : IsGapExpansion E) (hk : BenchmarkAgreement) :
    0 ≤ gapCoeff E 4 := by
  by_contra! hn
  obtain ⟨D,r,hD,hr,he⟩ := h.fourth hk
  let d := min (min r (1/2)) (-gapCoeff E 4/(2*D))
  have hd : 0 < d := lt_min (lt_min hr (by norm_num)) (div_pos (neg_pos.mpr hn) (by positivity))
  have ht : d ≤ min r (1/2) := min_le_left _ _
  have hw : d*(2*D) ≤ -gapCoeff E 4 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨⟨X,hx⟩,hy⟩ := he d hd (le_min_iff.mp ht).1
  obtain ⟨I,hI,hb⟩ := hy X hx
  have hu := X.capacity_upper hd.le (by linarith [(le_min_iff.mp ht).2]) hI
  linarith [(abs_le.mp hb).2,mul_le_mul_of_nonneg_right hw (pow_pos hd 4).le,
    mul_neg_of_neg_of_pos hn (pow_pos hd 4)]

open Lean in
run_cmd do
  for nm in #[``IsGapExpansion.second,``IsGapExpansion.cubic_zero,``IsGapExpansion.fourth,``IsGapExpansion.fourth_nonneg] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
