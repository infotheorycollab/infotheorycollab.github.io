import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoDependency
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSupportOverlap

/-! Counting the overlapping supports in the Chen–Stein neighborhoods. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Candidate neighbors are bounded by the affected supports times the fixed
number of involutions available on each support. -/
theorem lengthTwoNeighbor_card_le {n m : ℕ} (hm : 2 ≤ m) (a : lengthTwoCandidates n m) :
    (lengthTwoNeighbor a).card ≤
      (m.choose 2 * (n - 2).choose (m - 2)) * (lengthTwoInvolutionCandidates (Fin m) m).card := by
  let U := (Finset.univ : Finset (Fin n))
  let A := a.1.1.1
  have hA : A.card = m := (Finset.mem_powersetCard.mp a.1.1.2).2
  let S := (U.powersetCard m).filter fun B => 2 ≤ (A ∩ B).card
  let G := lengthTwoInvolutionCandidates (Fin m) m
  let f (b : lengthTwoCandidates n m) : Finset (Fin n) × Equiv.Perm (Fin m) := (b.1.1.1, b.1.2)
  have hcount : (lengthTwoNeighbor a).card ≤ (S ×ˢ G).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b hb
      have hNbr : b = a ∨ 2 ≤ (A ∩ b.1.1.1).card := (Finset.mem_filter.mp hb).2
      have hInter : 2 ≤ (A ∩ b.1.1.1).card := by
        rcases hNbr with hEq | h
        · rw [hEq]
          change 2 ≤ (A ∩ A).card
          rwa [Finset.inter_self, hA]
        · exact h
      have hg : b.1.2 ∈ G := (Finset.mem_product.mp b.2).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨b.1.1.2, hInter⟩, hg⟩
    · intro b _ c _ heq
      have hFirst := congrArg (fun p : Finset (Fin n) × Equiv.Perm (Fin m) => p.1) heq
      have hSecond := congrArg (fun p : Finset (Fin n) × Equiv.Perm (Fin m) => p.2) heq
      exact Subtype.ext (Prod.ext (Subtype.ext hFirst) hSecond)
  have hS : S.card ≤ m.choose 2 * (n - 2).choose (m - 2) := by
    simpa only [S, U, hA, Finset.card_univ, Fintype.card_fin] using
      card_powersetCard_inter_ge_le U A (Finset.subset_univ A) hm
  rw [Finset.card_product] at hcount
  exact hcount.trans (Nat.mul_le_mul_right G.card hS)

/-- An explicit bound on the first Chen–Stein sum for the length-two count. -/
theorem lengthTwo_b1_le {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∑ a : lengthTwoCandidates n m, ∑ b ∈ lengthTwoNeighbor a,
      randomTournamentProb n (lengthTwoCandidateEvent a.1) *
        randomTournamentProb n (lengthTwoCandidateEvent b.1)) ≤
      lengthTwoMu n m ^ 2 * ((m.choose 2 : ℝ) ^ 2 / (n.choose 2 : ℝ)) := by
  let N := (lengthTwoCandidates n m).card
  let P := (2 : ℝ) ^ (-(lengthTwoR m : ℤ))
  let G := (lengthTwoInvolutionCandidates (Fin m) m).card
  let ratio := (m.choose 2 : ℝ) ^ 2 / (n.choose 2 : ℝ)
  have hP (a : lengthTwoCandidates n m) : randomTournamentProb n (lengthTwoCandidateEvent a.1) = P :=
    lengthTwoCandidate_prob a.2
  have hTotal : N = n.choose m * G := by
    unfold N G lengthTwoCandidates lengthTwoSupports
    rw [Finset.card_product, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hMu : (N : ℝ) * P = lengthTwoMu n m := by
    rw [← lengthTwoZ_expectation n m, lengthTwoZ_expectation_eq_sum]
    simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, N]
  have hChoose : (n.choose m : ℝ) * (m.choose 2 : ℝ) =
      (n.choose 2 : ℝ) * ((n - 2).choose (m - 2) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) hm)
  have hDen : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hm.trans hmn)
  have hRatio (a : lengthTwoCandidates n m) : ((lengthTwoNeighbor a).card : ℝ) ≤ (N : ℝ) * ratio := by
    have hCount : ((lengthTwoNeighbor a).card : ℝ) ≤
        (m.choose 2 : ℝ) * ((n - 2).choose (m - 2) : ℝ) * (G : ℝ) := by
      exact_mod_cast lengthTwoNeighbor_card_le hm a
    refine hCount.trans_eq ?_
    have hFraction : ((n - 2).choose (m - 2) : ℝ) =
        (n.choose m : ℝ) * (m.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
      apply (eq_div_iff hDen.ne').mpr
      simpa only [mul_comm] using hChoose.symm
    rw [hFraction, hTotal, Nat.cast_mul]
    unfold ratio
    ring
  rw [show lengthTwoMu n m = (N : ℝ) * P from hMu.symm]
  change _ ≤ ((N : ℝ) * P) ^ 2 * ratio
  simp only [hP, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ _a : lengthTwoCandidates n m, ((N : ℝ) * ratio) * (P * P) := by
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hRatio a) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, N]
      ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
