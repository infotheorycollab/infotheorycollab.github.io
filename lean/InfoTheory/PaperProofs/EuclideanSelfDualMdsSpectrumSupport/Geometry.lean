module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Barriers

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Real

/-- The external section criterion is the degree-zero case of Abel–Jacobi:
when the sum is the class of the degree-k divisor, a nonzero section
vanishes on all k points. The Hasse estimate is the second geometric input.
Neither assumption involves MDS codes. -/
theorem elliptic_bound {G V K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Field K] [Fintype K] [DecidableEq K] [Zero V] {k : ℕ}
    (eval : V → G → K) (g : G) {T : Finset G} (hk : 1 ≤ k) (hn : T.card = 2*k)
    (sectionCriterion : ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x = g →
      ∃ f : V, f ≠ 0 ∧ ∀ x ∈ S, eval f x = 0)
    (hasse : (Fintype.card G : ℝ) ≤
      Fintype.card K + 1 + 2 * √(Fintype.card K))
    (mds : ∀ f : V, f ≠ 0 → k+1 ≤ (T.filter fun x => eval f x ≠ 0).card) :
    (2*k : ℝ) < (Fintype.card G : ℝ)/2 + 4 * log (Fintype.card G) ∧
    (Fintype.card G : ℝ)/2 + 4 * log (Fintype.card G) ≤
      (Fintype.card K + 1 + 2*√(Fintype.card K))/2 +
        4*log (Fintype.card K + 1 + 2*√(Fintype.card K)) := by
  refine elliptic_group_bound hk hn (g := g) ?_ _ hasse
  intro S hS he
  obtain ⟨f,hf,hz⟩ := sectionCriterion S hS he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  have hw : k+1 ≤ (T \ S).card := (mds f hf).trans (card_le_card fun x hx =>
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h => (mem_filter.mp hx).2 (hz x h)⟩)
  rw [card_sdiff_of_subset hs] at hw
  omega

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
