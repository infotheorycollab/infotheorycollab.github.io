import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAgreementFiber
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoDependency
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapScale

/-! Count involution candidates grouped by the exact support overlap. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Candidate neighbors with exact overlap `b`, excluding the fixed candidate. -/
def lengthTwoDistinctOverlapFiber {n m : ℕ} (a : lengthTwoCandidates n m) (b : ℕ) :
    Finset (lengthTwoCandidates n m) :=
  ((lengthTwoNeighbor a).erase a).filter fun c => (a.val.1.val ∩ c.val.1.val).card = b

theorem lengthTwoDistinctOverlapFiber_card_le {n m : ℕ} (a : lengthTwoCandidates n m)
    {b : ℕ} (hb : b ≤ m) :
    (lengthTwoDistinctOverlapFiber a b).card ≤
      (m.choose b * (n - b).choose (m - b)) * (lengthTwoInvolutionCandidates (Fin m) m).card := by
  let U := (Finset.univ : Finset (Fin n))
  let A := a.val.1.val
  have hA : A.card = m := (Finset.mem_powersetCard.mp a.val.1.property).2
  let S := (U.powersetCard m).filter fun B => b ≤ (A ∩ B).card
  let G := lengthTwoInvolutionCandidates (Fin m) m
  let f (c : lengthTwoCandidates n m) : Finset (Fin n) × Equiv.Perm (Fin m) := (c.val.1.val, c.val.2)
  have hcount : (lengthTwoDistinctOverlapFiber a b).card ≤ (S ×ˢ G).card := by
    apply Finset.card_le_card_of_injOn f
    · intro c hc
      have hInter := (Finset.mem_filter.mp hc).2
      have hg : c.val.2 ∈ G := (Finset.mem_product.mp c.property).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨c.val.1.property, hInter.ge⟩, hg⟩
    · intro c _ d _ h
      have ha : c.val.1.val = d.val.1.val := congrArg Prod.fst h
      have hg := congrArg (fun p : Finset (Fin n) × Equiv.Perm (Fin m) => p.2) h
      change c.val.2 = d.val.2 at hg
      exact Subtype.ext (Prod.ext (Subtype.ext ha) hg)
  have hS : S.card ≤ m.choose b * (n - b).choose (m - b) := by
    simpa only [S, U, hA, Finset.card_univ, Fintype.card_fin] using
      card_powersetCard_inter_ge_le U A (Finset.subset_univ A) hb
  rw [Finset.card_product] at hcount
  exact hcount.trans (Nat.mul_le_mul_right G.card hS)

/-- The proportion in one overlap fiber is bounded by the corresponding
ratio for a uniformly chosen support. -/
theorem lengthTwoDistinctOverlapFiber_card_le_ratio {n m : ℕ}
    (a : lengthTwoCandidates n m) (hm : m ≤ n) {b : ℕ} (hb : b ≤ m) :
    ((lengthTwoDistinctOverlapFiber a b).card : ℝ) ≤
      ((lengthTwoCandidates n m).card : ℝ) * ((m.choose b : ℝ) ^ 2 / (n.choose b : ℝ)) := by
  have hCount := lengthTwoDistinctOverlapFiber_card_le a hb
  have hTot : (lengthTwoCandidates n m).card = n.choose m * (lengthTwoInvolutionCandidates (Fin m) m).card := by
    rw [lengthTwoCandidates, Finset.card_product, Finset.card_attach, lengthTwoSupports,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hChoose : (n.choose m : ℝ) * (m.choose b : ℝ) =
      (n.choose b : ℝ) * ((n - b).choose (m - b) : ℝ) := by exact_mod_cast Nat.choose_mul (n := n) hb
  have hDen : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos (hb.trans hm)
  have hFraction : ((n - b).choose (m - b) : ℝ) =
      (n.choose m : ℝ) * (m.choose b : ℝ) / (n.choose b : ℝ) := by
    apply (eq_div_iff hDen.ne').mpr
    simpa only [mul_comm] using hChoose.symm
  refine (by exact_mod_cast hCount : ((lengthTwoDistinctOverlapFiber a b).card : ℝ) ≤
    (m.choose b : ℝ) * ((n - b).choose (m - b) : ℝ) * ((lengthTwoInvolutionCandidates (Fin m) m).card : ℝ)).trans_eq ?_
  rw [hFraction, hTot, Nat.cast_mul]
  ring

/-- The exact mean is the number of candidates times their common success probability. -/
theorem lengthTwoMu_eq_card_div (n m : ℕ) :
    lengthTwoMu n m = ((lengthTwoCandidates n m).card : ℝ) / (2 : ℝ) ^ lengthTwoR m := by
  have hP (a : lengthTwoCandidates n m) :
      randomTournamentProb n (lengthTwoCandidateEvent a.val) = (2 : ℝ) ^ (-(lengthTwoR m : ℤ)) :=
    lengthTwoCandidate_prob a.property
  rw [← lengthTwoZ_expectation n m, lengthTwoZ_expectation_eq_sum]
  simp only [hP, zpow_neg, zpow_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv]

/-- Candidates agreeing at every vertex of either support are identical. -/
theorem lengthTwoAgreement_full_unique {n m : ℕ}
    (a b : lengthTwoCandidates n m) (h : m ≤ (lengthTwoAgreement a.val b.val).card) : a = b := by
  let D := lengthTwoAgreement a.val b.val
  have hA : a.val.1.val.card = m := (Finset.mem_powersetCard.mp a.val.1.property).2
  have hB : b.val.1.val.card = m := (Finset.mem_powersetCard.mp b.val.1.property).2
  have hSub := lengthTwoAgreement_subset_inter a.val b.val
  have hDa : D = a.val.1.val := Finset.eq_of_subset_of_card_le (hSub.trans Finset.inter_subset_left) (by rw [hA]; exact h)
  have hDb : D = b.val.1.val := Finset.eq_of_subset_of_card_le (hSub.trans Finset.inter_subset_right) (by rw [hB]; exact h)
  have hSupport : a.val.1 = b.val.1 := Subtype.ext (hDa.symm.trans hDb)
  apply Subtype.ext
  refine Prod.ext hSupport (lengthTwoCandidateAction_eq_of_on_support a.val.1 _ _ ?_)
  intro u hu
  have hAct := (Finset.mem_filter.mp (show u ∈ D from hDa.symm ▸ hu)).2
  have hRight : (a.val.1, b.val.2) = b.val := Prod.ext hSupport rfl
  rw [hRight]
  exact hAct

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
