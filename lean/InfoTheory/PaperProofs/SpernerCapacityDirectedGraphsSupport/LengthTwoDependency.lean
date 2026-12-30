import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.BitEventIndependence
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPoissonMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs

/-! The dependency neighborhoods for the length-two Chen–Stein estimate. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The tournament bits belonging to an induced subtournament. -/
def lengthTwoEdgeSupport {n : ℕ} (U : Finset (Fin n)) :
    Set {e : Fin n × Fin n // e.1 < e.2} :=
  {e | e.1.1 ∈ U ∧ e.1.2 ∈ U}

private theorem lengthTwoCandidate_supported {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ω ω' : TournamentBits n)
    (h : Set.EqOn ω ω' (lengthTwoEdgeSupport a.1.1)) :
    lengthTwoCandidateEvent a ω ↔ lengthTwoCandidateEvent a ω' := by
  let i := lengthTwoSupportEmbedding a.1
  have hm (x : Fin m) : i x ∈ a.1.1 :=
    Finset.orderEmbOfFin_mem a.1.1 (Finset.mem_powersetCard.mp a.1.2).2 x
  have hEdge (x y : Fin m) : (tournamentOfBits n ω).edge (i x) (i y) ↔
      (tournamentOfBits n ω').edge (i x) (i y) := by
    by_cases hx : i x = i y
    · exact ⟨fun hx' => False.elim ((tournamentOfBits n ω).irrefl _ (hx ▸ hx')),
        fun hx' => False.elim ((tournamentOfBits n ω').irrefl _ (hx ▸ hx'))⟩
    · have he : edgeBit (i x) (i y) hx ∈ lengthTwoEdgeSupport a.1.1 := by
        unfold edgeBit lengthTwoEdgeSupport
        split_ifs
        · exact ⟨hm x, hm y⟩
        · exact ⟨hm y, hm x⟩
      rw [tournamentOfBits_edge_iff_edgeBit ω hx, tournamentOfBits_edge_iff_edgeBit ω' hx, h he]
  change (∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
    (tournamentOfBits n ω).edge (i (a.2 y)) (i (a.2 x))) ↔
    (∀ x y, (tournamentOfBits n ω').edge (i x) (i y) ↔
      (tournamentOfBits n ω').edge (i (a.2 y)) (i (a.2 x)))
  simp only [hEdge]

/-- Candidate indicators can share tournament bits only when their supports
intersect in at least two vertices. The diagonal is included for all sizes. -/
def lengthTwoNeighbor {n m : ℕ} (α : lengthTwoCandidates n m) : Finset (lengthTwoCandidates n m) :=
  Finset.univ.filter (fun β : lengthTwoCandidates n m =>
    β = α ∨ 2 ≤ (α.1.1.1 ∩ β.1.1.1).card)

/-- The candidate event is independent of every event determined by the
entire family outside its support-overlap neighborhood. -/
theorem lengthTwoNeighbor_independent {n m : ℕ} (α : lengthTwoCandidates n m)
    (E : TournamentBits n → Prop)
    (hE : ∀ ω ω', (∀ β ∉ lengthTwoNeighbor α,
      (lengthTwoCandidateEvent β.1 ω ↔ lengthTwoCandidateEvent β.1 ω')) → (E ω ↔ E ω')) :
    randomTournamentProb n (fun ω => lengthTwoCandidateEvent α.1 ω ∧ E ω) =
      randomTournamentProb n (lengthTwoCandidateEvent α.1) * randomTournamentProb n E := by
  rw [randomTournamentProb_eq_boolProb, randomTournamentProb_eq_boolProb, randomTournamentProb_eq_boolProb]
  apply boolProb_independent_of_complementary_supports (lengthTwoEdgeSupport α.1.1.1)
  · exact lengthTwoCandidate_supported α.1
  · intro ω ω' h
    apply hE
    intro β hβ
    have hsmall : (α.1.1.1 ∩ β.1.1.1).card ≤ 1 := by
      by_contra! hlarge
      exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩)
    apply lengthTwoCandidate_supported β.1
    intro e he
    apply h
    intro ha
    exact (ne_of_lt e.2) ((Finset.card_le_one_iff.mp hsmall)
      (Finset.mem_inter.mpr ⟨ha.1, he.1⟩) (Finset.mem_inter.mpr ⟨ha.2, he.2⟩))

/-- The published Chen–Stein estimate for the exact length-two count and
its printed Poisson mean, with the two overlap sums exposed. -/
theorem lengthTwoZ_tv_le (hCS : ChenSteinInput) {n m : ℕ} :
    let I := lengthTwoCandidates n m
    let A (a : I) := lengthTwoCandidateEvent a.1
    let b1 := ∑ a : I, ∑ b ∈ lengthTwoNeighbor a, randomTournamentProb n (A a) * randomTournamentProb n (A b)
    let b2 := ∑ a : I, ∑ b ∈ (lengthTwoNeighbor a).erase a,
      randomTournamentProb n (fun ω => A a ω ∧ A b ω)
    tvDistPoisson n (lengthTwoZ n m) (lengthTwoMu n m) ≤ b1 + b2 := by
  intro I A b1 b2
  have hself (α : I) : α ∈ lengthTwoNeighbor α :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  exact lengthTwoZ_tv_le_of_dependency_bounds hCS lengthTwoNeighbor b1 b2 hself
    lengthTwoNeighbor_independent le_rfl le_rfl

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
