import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoInvolutionCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRestriction
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Overlapping

/-! Exact candidate counts and the expectation in the length-two Poisson limit. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The possible support sets of a candidate in the length-two count. -/
def lengthTwoSupports (n m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard m

/-- The increasing embedding of a support into the ambient alphabet. -/
def lengthTwoSupportEmbedding {n m : ℕ} (S : lengthTwoSupports n m) : Fin m ↪o Fin n :=
  S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2

/-- The event that a candidate reverses every arc on its support. -/
def lengthTwoCandidateEvent {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ω : TournamentBits n) : Prop :=
  let i := lengthTwoSupportEmbedding a.1
  ∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
    (tournamentOfBits n ω).edge (i (a.2 y)) (i (a.2 x))

/-- All candidate involutions on supports of the given size. -/
def lengthTwoCandidates (n m : ℕ) : Finset (lengthTwoSupports n m × Equiv.Perm (Fin m)) :=
  (lengthTwoSupports n m).attach ×ˢ lengthTwoInvolutionCandidates (Fin m) m

/-- Every candidate has the same probability of reversing its induced tournament. -/
theorem lengthTwoCandidate_prob {n m : ℕ} {a : lengthTwoSupports n m × Equiv.Perm (Fin m)}
    (ha : a ∈ lengthTwoCandidates n m) :
    randomTournamentProb n (lengthTwoCandidateEvent a) = (2 : ℝ) ^ (-(lengthTwoR m : ℤ)) := by
  have hg := (Finset.mem_product.mp ha).2
  obtain ⟨hI, hF⟩ := lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) hg
  rw [randomTournamentProb_eq_boolProb]
  exact support_edgeReversal_probability (lengthTwoSupportEmbedding a.1) a.2 hI hF

/-- The number of arc-reversing candidate involutions on m-vertex subsets. -/
def lengthTwoZ (n m : ℕ) (ω : TournamentBits n) : ℕ :=
  ((lengthTwoCandidates n m).filter (fun a => lengthTwoCandidateEvent a ω)).card

private theorem mean_count_eq_sum_probability {n : ℕ} {A : Type*} (s : Finset A)
    (P : A → TournamentBits n → Prop) :
    randomTournamentExpect n (fun ω => (s.filter (fun a => P a ω)).card) =
      ∑ a ∈ s, randomTournamentProb n (P a) := by
  unfold randomTournamentExpect randomTournamentProb
  rw [← Finset.sum_div]
  congr 1
  have hS (ω : TournamentBits n) : ((s.filter (fun a => P a ω)).card : ℝ) =
      ∑ a ∈ s, if P a ω then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have hT (a : A) : ((Finset.univ.filter (P a)).card : ℝ) =
      ∑ ω : TournamentBits n, if P a ω then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  simp only [hS, hT]
  exact Finset.sum_comm

/-- The expectation of the exact candidate count is the mean printed in Theorem 1. -/
theorem lengthTwoZ_expectation (n m : ℕ) :
    randomTournamentExpect n (fun ω => lengthTwoZ n m ω) = lengthTwoMu n m := by
  unfold lengthTwoMu
  rw [Real.rpow_neg_natCast]
  let A := (lengthTwoSupports n m).attach ×ˢ lengthTwoInvolutionCandidates (Fin m) m
  change randomTournamentExpect n (fun ω => (A.filter (fun a => lengthTwoCandidateEvent a ω)).card) = _
  rw [mean_count_eq_sum_probability A lengthTwoCandidateEvent]
  have hP (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ A) :
      randomTournamentProb n (lengthTwoCandidateEvent a) = (2 : ℝ) ^ (-(lengthTwoR m : ℤ)) := by
    exact lengthTwoCandidate_prob ha
  rw [Finset.sum_congr rfl hP, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_attach]
  congr 1
  have hden : 0 < (2 : ℝ) ^ (m / 2) * (Nat.factorial (m / 2) : ℝ) :=
    mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast Nat.factorial_pos (m / 2))
  apply (eq_div_iff hden.ne').mpr
  rw [lengthTwoSupports, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  have hcount : ((lengthTwoInvolutionCandidates (Fin m) m).card : ℝ) * ((2 : ℝ) ^ (m / 2) * (Nat.factorial (m / 2) : ℝ)) =
      (Nat.factorial m : ℝ) := by
    exact_mod_cast lengthTwoInvolutionCandidates_count (Fintype.card_fin m)
  rw [hcount, mul_comm]

/-- Rewrite the printed count as a sum indexed by the candidate subtype. -/
theorem lengthTwoZ_card_subtype (n m : ℕ) (ω : TournamentBits n) :
    lengthTwoZ n m ω =
      (Finset.univ.filter (fun a : lengthTwoCandidates n m => lengthTwoCandidateEvent a.1 ω)).card := by
  unfold lengthTwoZ
  refine Finset.card_bij
    (fun a ha => (⟨a, (Finset.mem_filter.mp ha).1⟩ : lengthTwoCandidates n m)) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro a ha b hb hab
    exact congrArg Subtype.val hab
  · intro a ha
    exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩

/-- The exact expected count is also the sum of the candidate probabilities. -/
theorem lengthTwoZ_expectation_eq_sum (n m : ℕ) :
    randomTournamentExpect n (fun ω => lengthTwoZ n m ω) =
      ∑ a : lengthTwoCandidates n m, randomTournamentProb n (lengthTwoCandidateEvent a.1) := by
  let f (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) :=
    randomTournamentProb n (lengthTwoCandidateEvent a)
  unfold lengthTwoZ
  exact (mean_count_eq_sum_probability (lengthTwoCandidates n m) lengthTwoCandidateEvent).trans
    (Finset.sum_coe_sort (lengthTwoCandidates n m) f).symm


/-- The cited Chen–Stein estimate applied to the actual count of candidate
involutions and its exact mean. -/
theorem lengthTwoZ_tv_le_of_dependency_bounds (hCS : ChenSteinInput) {n m : ℕ}
    (B : lengthTwoCandidates n m → Finset (lengthTwoCandidates n m)) (b₁ b₂ : ℝ)
    (hself : ∀ a, a ∈ B a)
    (hindep : ∀ a (E : TournamentBits n → Prop),
      (∀ ω₁ ω₂, (∀ b ∉ B a, (lengthTwoCandidateEvent b.1 ω₁ ↔ lengthTwoCandidateEvent b.1 ω₂)) →
        (E ω₁ ↔ E ω₂)) →
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.1 ω ∧ E ω) =
        randomTournamentProb n (lengthTwoCandidateEvent a.1) * randomTournamentProb n E)
    (hb₁ : ∑ a : lengthTwoCandidates n m, ∑ b ∈ B a,
      randomTournamentProb n (lengthTwoCandidateEvent a.1) *
        randomTournamentProb n (lengthTwoCandidateEvent b.1) ≤ b₁)
    (hb₂ : ∑ a : lengthTwoCandidates n m, ∑ b ∈ (B a).erase a,
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.1 ω ∧ lengthTwoCandidateEvent b.1 ω) ≤ b₂) :
    tvDistPoisson n (lengthTwoZ n m) (lengthTwoMu n m) ≤ b₁ + b₂ := by
  let A (a : lengthTwoCandidates n m) := lengthTwoCandidateEvent a.1
  have hMean : (∑ a, randomTournamentProb n (A a)) = lengthTwoMu n m :=
    (lengthTwoZ_expectation_eq_sum n m).symm.trans (lengthTwoZ_expectation n m)
  have hCount : lengthTwoZ n m = (fun ω => (Finset.univ.filter (fun a => A a ω)).card) :=
    funext (lengthTwoZ_card_subtype n m)
  have hErase (a : lengthTwoCandidates n m) :
      @Finset.erase _ (fun x y => Classical.propDecidable (x = y)) (B a) a = (B a).erase a := by
    ext b
    simp only [Finset.mem_erase]
  have hb₂' : (∑ a, ∑ b ∈ @Finset.erase _ (fun x y => Classical.propDecidable (x = y)) (B a) a,
      randomTournamentProb n (fun ω => A a ω ∧ A b ω)) ≤ b₂ := by
    simpa only [hErase] using hb₂
  calc
    _ = tvDistPoisson n (fun ω => (Finset.univ.filter (fun a => A a ω)).card)
        (∑ a, randomTournamentProb n (A a)) := congrArg₂ (tvDistPoisson n) hCount hMean.symm
    _ ≤ _ := thm1_chen_stein_poisson_step hCS A B b₁ b₂ hself hindep hb₁ hb₂'

private theorem card_le_maxSelfConverseOrder {V : Type*} [Fintype V] (T : DiGraph V)
    (S : Finset V) (h : ∃ e : S ≃ S,
      IsDiGraphIso (inducedSubdigraph T S) (revDiGraph (inducedSubdigraph T S)) e) :
    S.card ≤ maxSelfConverseOrder T := by
  let f (U : Finset V) := if ∃ e : U ≃ U,
    IsDiGraphIso (inducedSubdigraph T U) (revDiGraph (inducedSubdigraph T U)) e then U.card else 0
  have hf : f S = S.card := if_pos h
  change S.card ≤ Finset.univ.sup f
  rw [← hf]
  exact Finset.le_sup (f := f) (Finset.mem_univ S)

/-- A successful candidate witnesses a self-converse subtournament of its
support size. -/
theorem lengthTwoZ_pos_le_maxSelfConverseOrder {n m : ℕ} (ω : TournamentBits n)
    (hZ : 0 < lengthTwoZ n m ω) :
    m ≤ maxSelfConverseOrder (tournamentOfBits n ω) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hZ
  have hEvent := (Finset.mem_filter.mp ha).2
  let T := tournamentOfBits n ω
  let S := a.1.1
  have hS : S.card = m := (Finset.mem_powersetCard.mp a.1.2).2
  let i := S.orderIsoOfFin hS
  let e : S ≃ S := i.toEquiv.symm.trans (a.2.trans i.toEquiv)
  have hIso : IsDiGraphIso (inducedSubdigraph T S)
      (revDiGraph (inducedSubdigraph T S)) e := by
    intro u v
    obtain ⟨x, rfl⟩ := i.surjective u
    obtain ⟨y, rfl⟩ := i.surjective v
    have hmap (z : Fin m) : e (i z) = i (a.2 z) := by simp [e]
    simpa only [hmap, inducedSubdigraph, revDiGraph, i, Finset.coe_orderIsoOfFin_apply, lengthTwoSupportEmbedding, S] using
      (show T.edge (lengthTwoSupportEmbedding a.1 x) (lengthTwoSupportEmbedding a.1 y) ↔
          T.edge (lengthTwoSupportEmbedding a.1 (a.2 y)) (lengthTwoSupportEmbedding a.1 (a.2 x))
        from hEvent x y)
  rw [← hS]
  exact card_le_maxSelfConverseOrder T S ⟨e, hIso⟩

/-- Every successful order-m candidate also witnesses an order-m length-two code. -/
theorem lengthTwoZ_pos_le_spernerMaxCode {n m : ℕ} (ω : TournamentBits n)
    (hZ : 0 < lengthTwoZ n m ω) :
    m ≤ spernerMaxCode (tournamentOfBits n ω) 2 :=
  (lengthTwoZ_pos_le_maxSelfConverseOrder ω hZ).trans
    (maxSelfConverseOrder_le_W2 _ (isTournament_tournamentOfBits n ω))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
