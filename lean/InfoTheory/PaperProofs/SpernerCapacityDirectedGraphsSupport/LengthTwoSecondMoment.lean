import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalPoisson
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Asymptotics

/-! Express the actual second moment using the same dependent-pair sum. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

set_option maxHeartbeats 400000 in
theorem lengthTwoZ_second_moment_eq (n m : ℕ) :
    randomTournamentExpect n (fun ω => (lengthTwoZ n m ω : ℝ) ^ 2) =
      ∑ a : lengthTwoCandidates n m, ∑ b : lengthTwoCandidates n m,
        randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent b.val ω) := by
  let I := lengthTwoCandidates n m
  let A (a : I) (ω : TournamentBits n) := lengthTwoCandidateEvent a.val ω
  let f (a : I) (ω : TournamentBits n) : ℝ := if A a ω then 1 else 0
  have hZ (ω) : (lengthTwoZ n m ω : ℝ) = ∑ a : I, f a ω := by
    rw [lengthTwoZ_card_subtype n m ω]
    symm
    unfold f A
    rw [Finset.sum_boole]
  have hProb (a b : I) : randomTournamentProb n (fun ω => A a ω ∧ A b ω) =
      (∑ ω : TournamentBits n, f a ω * f b ω) / (Fintype.card (TournamentBits n) : ℝ) := by
    unfold randomTournamentProb
    congr 1
    calc
      _ = ∑ ω : TournamentBits n, if A a ω ∧ A b ω then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        apply congrArg (fun x : Finset (TournamentBits n) => (x.card : ℝ))
        ext ω
        simp only [Finset.mem_filter]
      _ = _ := Finset.sum_congr rfl fun ω _ => by
        by_cases ha : A a ω <;> by_cases hb : A b ω <;> simp [f, ha, hb]
  unfold randomTournamentExpect
  change _ = ∑ a : I, ∑ b : I, randomTournamentProb n (fun ω => A a ω ∧ A b ω)
  simp only [hZ, pow_two, Finset.sum_mul, Finset.mul_sum, hProb, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl fun ω _ => mul_comm _ _

theorem lengthTwoZ_second_moment_le (n m : ℕ) :
    randomTournamentExpect n (fun ω => (lengthTwoZ n m ω : ℝ) ^ 2) ≤
      lengthTwoMu n m ^ 2 + lengthTwoMu n m + lengthTwoB2 n m := by
  let I := lengthTwoCandidates n m
  let A (a : I) (ω : TournamentBits n) := lengthTwoCandidateEvent a.val ω
  let p (a : I) := randomTournamentProb n (A a)
  let j (a b : I) := randomTournamentProb n (fun ω => A a ω ∧ A b ω)
  let w (a b : I) := if b ∈ (lengthTwoNeighbor a).erase a then j a b else 0
  have hp (a : I) : 0 ≤ p a := by unfold p randomTournamentProb; positivity
  have hJoin (a b : I) : j a b ≤ p a * p b + (if b = a then p a else 0) + w a b := by
    by_cases h : b = a
    · subst b
      have hj : j a a = p a := by simp [j, p, and_self]
      simpa only [hj, ite_true, w, Finset.notMem_erase, ite_false, add_zero] using
        (le_add_of_nonneg_left (a := p a) (mul_nonneg (hp a) (hp a)))
    · by_cases hN : b ∈ lengthTwoNeighbor a
      · have hE : b ∈ (lengthTwoNeighbor a).erase a := Finset.mem_erase.mpr ⟨h, hN⟩
        simp only [h, ite_false, add_zero, w, hE, ite_true]
        exact le_add_of_nonneg_left (mul_nonneg (hp a) (hp b))
      · have hInd : j a b = p a * p b :=
          lengthTwoNeighbor_independent a (A b) (fun _ _ hAll => hAll b hN)
        have hE : b ∉ (lengthTwoNeighbor a).erase a := fun hh => hN (Finset.mem_of_mem_erase hh)
        simp only [hInd, w, h, hE, ite_false, add_zero, le_refl]
  have hMean : (∑ a : I, p a) = lengthTwoMu n m :=
    (lengthTwoZ_expectation_eq_sum n m).symm.trans (lengthTwoZ_expectation n m)
  have hDependent : (∑ a : I, ∑ b : I, w a b) = lengthTwoB2 n m := by
    unfold lengthTwoB2
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b : I, if b ∈ (lengthTwoNeighbor a).erase a then j a b else 0) =
      ∑ b ∈ (lengthTwoNeighbor a).erase a, j a b
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hDiagonal : (∑ a : I, ∑ b : I, if b = a then p a else 0) = lengthTwoMu n m := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hMean]
  have hProducts : (∑ a : I, ∑ b : I, p a * p b) = lengthTwoMu n m ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hMean, pow_two]
  rw [lengthTwoZ_second_moment_eq]
  change (∑ a : I, ∑ b : I, j a b) ≤ _
  calc
    _ ≤ ∑ a : I, ∑ b : I, (p a * p b + (if b = a then p a else 0) + w a b) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hJoin a b
    _ = _ := by simp only [Finset.sum_add_distrib, hProducts, hDiagonal, hDependent]

/-- Zero witnesses are controlled by the diagonal and distinct overlapping
terms in the actual second moment. -/
theorem lengthTwoZ_zero_prob_le {n m : ℕ} (hμ : 0 < lengthTwoMu n m) :
    randomTournamentProb n (fun ω => lengthTwoZ n m ω = 0) ≤
      (lengthTwoMu n m + lengthTwoB2 n m) / lengthTwoMu n m ^ 2 := by
  have hMean := lengthTwoZ_expectation n m
  have hP := paley_zygmund_zero_prob (fun ω => (lengthTwoZ n m ω : ℝ)) (fun _ => by positivity)
    (by simpa only [hMean] using hμ)
  simp only [Nat.cast_eq_zero, hMean] at hP
  refine hP.trans ?_
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity : lengthTwoMu n m ^ 2 ≠ 0), one_mul]
  linarith only [lengthTwoZ_second_moment_le n m]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
