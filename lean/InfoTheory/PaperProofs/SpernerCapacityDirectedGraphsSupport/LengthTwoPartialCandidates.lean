import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoReverseMatching
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPoissonMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Final

/-! Enumerate exactly the partial bijections underlying length-two codes. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

abbrev LengthTwoPartialCandidate (n m : ℕ) :=
  lengthTwoSupports n m × lengthTwoSupports n m × Equiv.Perm (Fin m)

def lengthTwoPartialEvent {n m : ℕ} (a : LengthTwoPartialCandidate n m) (ω : TournamentBits n) : Prop :=
  let T := tournamentOfBits n ω
  let i := lengthTwoSupportEmbedding a.1
  let j := lengthTwoSupportEmbedding a.2.1
  ∀ x y, T.edge (i x) (i y) ↔ T.edge (j (a.2.2 y)) (j (a.2.2 x))

def lengthTwoNonInvolutive {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Prop :=
  a.1 ≠ a.2.1 ∨ ¬ Function.Involutive a.2.2

/-- An order-m code gives a candidate consisting of its two ordered
supports and the permutation from their coordinate matching. -/
theorem lengthTwoPartialCandidate_exists_of_code {n m : ℕ} (ω : TournamentBits n)
    {C : Finset (Fin 2 → Fin n)} (hC : IsSpernerCode (tournamentOfBits n ω) 2 C) (hm : C.card = m) :
    ∃ a : LengthTwoPartialCandidate n m, lengthTwoPartialEvent a ω := by
  let deq : DecidableEq (Fin n) := fun x y => Classical.propDecidable (x = y)
  let A := @Finset.image _ _ deq (fun x : Fin 2 → Fin n => x 0) C
  let B := @Finset.image _ _ deq (fun x : Fin 2 → Fin n => x 1) C
  obtain ⟨e, hA, hB, hE, _⟩ := lengthTwo_code_image_equivalence (isTournament_tournamentOfBits n ω) hC
  let a : lengthTwoSupports n m :=
    ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA.trans hm⟩⟩
  let b : lengthTwoSupports n m :=
    ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB.trans hm⟩⟩
  let eA := A.orderIsoOfFin (hA.trans hm)
  let eB := B.orderIsoOfFin (hB.trans hm)
  let g := (eA.toEquiv.trans e).trans eB.toEquiv.symm
  refine ⟨(a, b, g), fun x y => ?_⟩
  have hMap (z : Fin m) : (eB (g z)).val = (e (eA z)).val := by simp [g]
  change
    (tournamentOfBits n ω).edge (eA x).val (eA y).val ↔
      (tournamentOfBits n ω).edge (eB (g y)).val (eB (g x)).val
  rw [hMap, hMap]
  exact hE (eA x) (eA y)

theorem lengthTwoInvolutionCandidate_of_properties {V : Type*} [Fintype V] {m : ℕ}
    (hV : Fintype.card V = m) (g : Equiv.Perm V)
    (hg : Function.Involutive g) (hFixed : ∀ x y, g x = x → g y = y → x = y) :
    g ∈ lengthTwoInvolutionCandidates V m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : g ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    simpa [pow_two] using hg x
  have hCycle := Equiv.Perm.cycleType_of_pow_prime_eq_one hP
  have hCard : Fintype.card (Function.fixedPoints g) ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun x y => Subtype.ext (hFixed x y x.property y.property))
  rw [Equiv.Perm.card_fixedPoints, hV] at hCard
  have hSum := Equiv.Perm.sum_cycleType_le g
  rw [hV] at hSum
  have hE : g.cycleType.sum = 2 * g.cycleType.card := by
    conv_lhs => rw [hCycle]
    simp [mul_comm]
  have hCount : g.cycleType.card = m / 2 := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCycle.trans (congrArg (fun t => Multiset.replicate t 2) hCount)⟩

/-- Successful partial bijections with one invariant support and involutive
action give precisely the required fixed-point count. -/
theorem lengthTwoZ_pos_of_partial_involution {n m : ℕ} (a : LengthTwoPartialCandidate n m)
    (ω : TournamentBits n) (hRev : lengthTwoPartialEvent a ω) (hInv : ¬ lengthTwoNonInvolutive a) :
    0 < lengthTwoZ n m ω := by
  obtain ⟨A, B, g⟩ := a
  have hSame : A = B := not_ne_iff.mp (fun h => hInv (Or.inl h))
  subst B
  let T := tournamentOfBits n ω
  let i := lengthTwoSupportEmbedding A
  have hT := isTournament_tournamentOfBits n ω
  have hFixed (x y : Fin m) (hx : g x = x) (hy : g y = y) : x = y := by
    by_contra hne
    have hEdges := hRev x y
    change T.edge (i x) (i y) ↔ T.edge (i (g y)) (i (g x)) at hEdges
    rw [hx, hy] at hEdges
    have hDistinct : i x ≠ i y := fun h => hne (i.injective h)
    exact (hT.2 _ _ hDistinct).elim
      (fun h => hT.1 _ _ h (hEdges.mp h))
      (fun h => hT.1 _ _ (hEdges.mpr h) h)
  have hg : g ∈ lengthTwoInvolutionCandidates (Fin m) m :=
    lengthTwoInvolutionCandidate_of_properties (Fintype.card_fin m) g (not_not.mp (fun h => hInv (Or.inr h))) hFixed
  refine Finset.card_pos.mpr ⟨(A, g), Finset.mem_filter.mpr ⟨?_, hRev⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hg⟩

private theorem lengthTwo_code_exists_of_le {n m : ℕ} (T : DiGraph (Fin n)) (hm : 1 ≤ m)
    (h : m ≤ spernerMaxCode T 2) :
    ∃ C : Finset (Fin 2 → Fin n), IsSpernerCode T 2 C ∧ C.card = m := by
  let score (C : Finset (Fin 2 → Fin n)) := if IsSpernerCode T 2 C then C.card else 0
  have hM : m ≤ Finset.univ.sup score := by simpa [spernerMaxCode, score] using h
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty score
  have hScore : m ≤ score C := hC ▸ hM
  have hS : IsSpernerCode T 2 C := by
    by_contra hNo
    have hZero : score C = 0 := ite_eq_right hNo
    omega
  have hCard : m ≤ C.card := by simpa [score, hS] using hScore
  obtain ⟨D, hD, hSize⟩ := Finset.exists_subset_card_eq hCard
  exact ⟨D, fun x hx y hy hxy => hS x (hD hx) y (hD hy) hxy, hSize⟩

theorem lengthTwo_witness_cases {n m : ℕ} (ω : TournamentBits n) (hm : 1 ≤ m)
    (h : m ≤ spernerMaxCode (tournamentOfBits n ω) 2) :
    0 < lengthTwoZ n m ω ∨ ∃ a : LengthTwoPartialCandidate n m, lengthTwoNonInvolutive a ∧ lengthTwoPartialEvent a ω := by
  obtain ⟨C, hC, hSize⟩ := lengthTwo_code_exists_of_le _ hm h
  obtain ⟨a, hA⟩ := lengthTwoPartialCandidate_exists_of_code ω hC hSize
  by_cases ha : lengthTwoNonInvolutive a
  · exact Or.inr ⟨a, ha, hA⟩
  · exact Or.inl (lengthTwoZ_pos_of_partial_involution a ω hA ha)

/-- The exact sum of success probabilities of non-involutive partial
bijections. These are the remaining terms in the upper-bound union. -/
def lengthTwoNonInvolutiveSum (n m : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : LengthTwoPartialCandidate n m => lengthTwoNonInvolutive a),
    randomTournamentProb n (lengthTwoPartialEvent a)

theorem lengthTwo_no_involution_witness_prob_le {n m : ℕ} (hm : 1 ≤ m) :
    randomTournamentProb n (fun ω => m ≤ spernerMaxCode (tournamentOfBits n ω) 2 ∧ lengthTwoZ n m ω = 0) ≤
      lengthTwoNonInvolutiveSum n m := by
  unfold lengthTwoNonInvolutiveSum
  apply probability_le_sum_of_cover
  intro ω hω
  rcases lengthTwo_witness_cases ω hm hω.1 with h | ⟨a, ha, hRev⟩
  · omega
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hRev⟩

theorem lengthTwo_positive_count_prob_le_mean (n m : ℕ) :
    randomTournamentProb n (fun ω => 0 < lengthTwoZ n m ω) ≤ lengthTwoMu n m := by
  rw [← lengthTwoZ_expectation n m]
  unfold randomTournamentProb randomTournamentExpect
  apply div_le_div_of_nonneg_right _ (by positivity)
  let P (ω : TournamentBits n) := 0 < lengthTwoZ n m ω
  letI : DecidablePred P := fun ω => Classical.propDecidable (P ω)
  change ((Finset.univ.filter P).card : ℝ) ≤ ∑ ω : TournamentBits n, (lengthTwoZ n m ω : ℝ)
  have hCount : (∑ ω : TournamentBits n, if P ω then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by rw [Finset.sum_boole]
  rw [← hCount]
  apply Finset.sum_le_sum
  intro ω _
  split
  · exact_mod_cast (show 1 ≤ lengthTwoZ n m ω from ‹0 < lengthTwoZ n m ω›)
  · positivity

theorem lengthTwo_upper_tail_prob_le {n m : ℕ} (hm : 1 ≤ m) :
    randomTournamentProb n (fun ω => m ≤ spernerMaxCode (tournamentOfBits n ω) 2) ≤
      lengthTwoMu n m + lengthTwoNonInvolutiveSum n m := by
  have h := threshold_prob_le_sum_of_two
    (P := fun ω => m ≤ spernerMaxCode (tournamentOfBits n ω) 2)
    (Q := fun ω => 0 < lengthTwoZ n m ω)
    (R := fun ω => m ≤ spernerMaxCode (tournamentOfBits n ω) 2 ∧ lengthTwoZ n m ω = 0)
    (by
      intro ω hW
      by_cases hZ : 0 < lengthTwoZ n m ω
      · exact Or.inl hZ
      · exact Or.inr ⟨hW, Nat.eq_zero_of_not_pos hZ⟩)
  exact h.trans (add_le_add (lengthTwo_positive_count_prob_le_mean n m) (lengthTwo_no_involution_witness_prob_le hm))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
