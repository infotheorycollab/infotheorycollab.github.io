import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingGeometry
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityMatchingCycleCount

/-! The joint probability bound for the actual length-two candidate events. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

attribute [local instance] candidateEdgeLinearOrder

local instance (priority := 3000) matchingEdgeDecidableEq (n : ℕ) : DecidableEq (LengthTwoEdge n) :=
  fun a b => Classical.propDecidable (a = b)

private theorem orderedSupport_edges_lex_mono {n m : ℕ} (i : Fin m ↪o Fin n)
    {p q : LengthTwoEdge m} (hpq : toLex p.val < toLex q.val) :
    toLex ((orderedSupport_edges i) p).val < toLex ((orderedSupport_edges i) q).val := by
  rw [Prod.Lex.toLex_lt_toLex] at hpq ⊢
  rcases hpq with h | ⟨he, hlt⟩
  · exact Or.inl (i.strictMono h)
  · exact Or.inr ⟨congrArg i he, i.strictMono hlt⟩

private theorem involutionMatchingTests_card {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (sign : X → Bool) :
    (involutionMatchingTests σ sign).card = Fintype.card {x : X // x < σ x} := by
  unfold involutionMatchingTests
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact (Fintype.card_of_subtype _ (by simp)).symm

private theorem embedParityTests_card {X Y : Type*} (e : X ↪ Y) (tests : Finset (X × X × Bool)) :
    (embedParityTests e tests).card = tests.card := by
  unfold embedParityTests
  apply Finset.card_image_of_injective
  intro a b h
  exact Prod.ext (e.injective (congrArg Prod.fst h)) <|
    Prod.ext (e.injective (congrArg (fun c => c.2.1) h)) (congrArg (fun c => c.2.2) h)

theorem lengthTwoCandidateMatchingTests_card {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) :
    (lengthTwoCandidateMatchingTests a ha).card = lengthTwoR m := by
  have h := lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) (Finset.mem_product.mp ha).2
  unfold lengthTwoCandidateMatchingTests
  rw [embedParityTests_card, involutionMatchingTests_card]
  simpa only [Fintype.card_fin] using edgeInvolution_strict_representative_count a.2 h.1 h.2

theorem lengthTwoCandidateMatchingTests_order {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) :
    ∀ c ∈ lengthTwoCandidateMatchingTests a ha, toLex c.1.val < toLex c.2.1.val := by
  intro c hc
  let i := lengthTwoSupportEmbedding a.1
  obtain ⟨b, hb, rfl⟩ := (mem_embedParityTests (orderedSupport_edges i) _ c).mp hc
  obtain ⟨p, hp, rfl⟩ := (@mem_involutionMatchingTests (LengthTwoEdge m) _ (candidateEdgeLinearOrder m) _ _ b).mp hb
  exact orderedSupport_edges_lex_mono i hp

theorem lengthTwoCandidate_joint_prob_le_of_shared_counts {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    (shared : Finset (LengthTwoEdge n)) (B D : ℕ)
    (hShared : ∀ q ∈ parityDoublySaturatedComponents (lengthTwoCandidateMatchingTests a ha)
      (lengthTwoCandidateMatchingTests b hb),
      parityComponentVertices (lengthTwoCandidateMatchingTests a ha ∪ lengthTwoCandidateMatchingTests b hb) q ⊆ shared)
    (hVolume : shared.card ≤ 2 * B)
    (hCommon : (lengthTwoCandidateMatchingTests a ha ∩ lengthTwoCandidateMatchingTests b hb).card ≤ D) :
    randomTournamentProb n (fun ω => lengthTwoCandidateEvent a ω ∧ lengthTwoCandidateEvent b ω) ≤
      (2 : ℝ) ^ (((B : ℝ) + D) / 2) / (2 : ℝ) ^ (2 * lengthTwoR m) := by
  let A := lengthTwoCandidateMatchingTests a ha
  let Z := lengthTwoCandidateMatchingTests b hb
  let S := parityDoublySaturatedComponents A Z
  have hA := lengthTwoCandidateMatchingTests_isMatching a ha
  have hZ := lengthTwoCandidateMatchingTests_isMatching b hb
  rw [randomTournamentProb_eq_boolProb]
  have hEvent : (fun ω => lengthTwoCandidateEvent a ω ∧ lengthTwoCandidateEvent b ω) =
      fun ω => satisfiesParity A ω ∧ satisfiesParity Z ω :=
    funext fun ω => propext (and_congr (lengthTwoCandidateEvent_iff_satisfiesMatching a ha ω)
      (lengthTwoCandidateEvent_iff_satisfiesMatching b hb ω))
  rw [hEvent]
  by_cases h : ∃ ω, satisfiesParity A ω ∧ satisfiesParity Z ω
  · obtain ⟨ω, hωA, hωZ⟩ := h
    have hLocal := parityMatching_saturated_count_le A Z shared hShared
    have hParallel := @parityMatching_twoCycles_le_common (LengthTwoEdge n) _
      (candidateEdgeLinearOrder n).toPreorder A Z hA hZ (lengthTwoCandidateMatchingTests_order a ha)
      (lengthTwoCandidateMatchingTests_order b hb) ω hωA hωZ
    have hCount : 2 * S.card ≤ B + D := by
      change 4 * S.card ≤ shared.card +
        2 * (S.filter (fun q => (parityComponentVertices (A ∪ Z) q).card = 2)).card at hLocal
      change (S.filter (fun q => (parityComponentVertices (A ∪ Z) q).card = 2)).card ≤ (A ∩ Z).card at hParallel
      change (A ∩ Z).card ≤ D at hCommon
      omega
    have hReal : (S.card : ℝ) ≤ ((B : ℝ) + D) / 2 := by
      have hCast : (2 : ℝ) * S.card ≤ (B : ℝ) + D := by exact_mod_cast hCount
      linarith only [hCast]
    have hP := boolProb_satisfiesParity_pair_le A Z hA hZ
    change _ ≤ (2 : ℝ) ^ S.card / (2 : ℝ) ^ (A.card + Z.card) at hP
    have hCardA : A.card = lengthTwoR m := lengthTwoCandidateMatchingTests_card a ha
    have hCardZ : Z.card = lengthTwoR m := lengthTwoCandidateMatchingTests_card b hb
    rw [hCardA, hCardZ, ← two_mul] at hP
    refine hP.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hReal
  · unfold boolProb boolExpect
    simp [not_exists.mp h]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
