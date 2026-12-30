import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalPoisson
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoFiniteFibers
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoLargeOverlapSum
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMiddleOverlapSum

/-! Bound the actual dependence sum using the three finite overlap regimes. -/

noncomputable section

open Filter
open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Partition each off-diagonal neighborhood by its overlap and agreement
before applying the estimates for the three ranges. -/
private theorem lengthTwo_pair_neighborhood_bound {n m : ℕ} (a : lengthTwoCandidates n m)
    (weight : lengthTwoCandidates n m → ℝ) (hWeight : ∀ c, 0 ≤ weight c) :
    let S := (Finset.range (m + 1)).filter (fun (b : ℕ) => 2 ≤ b ∧ (b : ℝ) ≤ (19 / 20 : ℝ) * m)
    let M := (Finset.range (m + 1)).filter (fun (b : ℕ) => (19 / 20 : ℝ) * m < (b : ℝ))
    let H := (Finset.range (m + 1)).filter (fun t => 1 ≤ t ∧ (9 / 10 : ℝ) * m < ((m - t : ℕ) : ℝ))
    (∑ c ∈ (lengthTwoNeighbor a).erase a, weight c) ≤
      (∑ b ∈ S, ∑ c ∈ lengthTwoDistinctOverlapFiber a b, weight c) +
      (∑ b ∈ M, ∑ c ∈ lengthTwoMiddleOverlapFiber a b, weight c) +
      ∑ t ∈ H, ∑ u ∈ Finset.range (t + 1), ∑ c ∈ lengthTwoDistinctAgreementFiber a (m - u) (m - t), weight c := by
  intro S M H
  let F := (lengthTwoNeighbor a).erase a
  let overlap (c : lengthTwoCandidates n m) := (a.val.1.val ∩ c.val.1.val).card
  let agreement (c : lengthTwoCandidates n m) := (lengthTwoAgreement a.val c.val).card
  let P (c : lengthTwoCandidates n m) := (overlap c : ℝ) ≤ (19 / 20 : ℝ) * m
  let Q (c : lengthTwoCandidates n m) := (agreement c : ℝ) ≤ (9 / 10 : ℝ) * m
  change (∑ c ∈ F, weight c) ≤ _
  have hb (c : lengthTwoCandidates n m) : overlap c ≤ m := by
    have h : overlap c ≤ a.val.1.val.card := Finset.card_le_card Finset.inter_subset_left
    exact h.trans_eq (Finset.mem_powersetCard.mp a.val.1.property).2
  have hd (c : lengthTwoCandidates n m) : agreement c ≤ overlap c :=
    Finset.card_le_card (lengthTwoAgreement_subset_inter a.val c.val)
  have hbMin (c : lengthTwoCandidates n m) (hc : c ∈ F) : 2 ≤ overlap c := by
    obtain ⟨hne, hN⟩ := Finset.mem_erase.mp hc
    exact ((Finset.mem_filter.mp hN).2).resolve_left hne
  have hdMax (c : lengthTwoCandidates n m) (hc : c ∈ F) : agreement c < m :=
    lt_of_not_ge fun h =>
      (Finset.mem_erase.mp hc).1 (lengthTwoAgreement_full_unique a c h).symm
  rw [lengthTwo_sum_three_regimes F P Q weight]
  apply add_le_add
  · apply add_le_add
    · apply lengthTwo_sum_le_fibers _ S overlap _ weight hWeight
      · intro c hc
        obtain ⟨hF, hP⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb c)), hbMin c hF, hP⟩
      · intro b _ c hc heq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, heq⟩
    · apply lengthTwo_sum_le_fibers _ M overlap _ weight hWeight
      · intro c hc
        have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb c)), lt_of_not_ge hP⟩
      · intro b _ c hc heq
        obtain ⟨hRest, hQ⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hRest).1, heq⟩, hQ⟩
  · apply lengthTwo_sum_le_nested_fibers _ H (fun t => Finset.range (t + 1))
      (fun c => m - agreement c) (fun c => m - overlap c)
      (fun t u => lengthTwoDistinctAgreementFiber a (m - u) (m - t)) weight hWeight
    · intro c hc
      obtain ⟨hRest, hnQ⟩ := Finset.mem_filter.mp hc
      have hm := hdMax c (Finset.mem_filter.mp hRest).1
      have heq : m - (m - agreement c) = agreement c := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by rw [heq]; exact lt_of_not_ge hnQ⟩
    · intro c _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_left (hd c) m))
    · intro c hc
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      have hbEq : overlap c = m - (m - overlap c) := by have h := hb c; omega
      have hdEq : agreement c = m - (m - agreement c) := by have h := (hd c).trans (hb c); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF, hbEq⟩, hdEq⟩

/-- The actual Chen–Stein dependence sum has the required uniform power savings
along every sequence within bounded distance of the real threshold. -/
theorem eventually_lengthTwo_b2_bound {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, lengthTwoB2 n (m n) ≤
      8 * (lengthTwoMu n (m n) ^ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) +
        lengthTwoMu n (m n) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  filter_upwards [eventually_lengthTwo_smallOverlap_actual_sum_le hm,
    eventually_lengthTwo_middleOverlap_actual_sum_le hm,
    eventually_lengthTwo_highAgreement_actual_sum_le hm] with n hS hM hH
  have h := Finset.sum_le_sum fun (a : lengthTwoCandidates n (m n)) (_ : a ∈ Finset.univ) =>
    lengthTwo_pair_neighborhood_bound a
      (fun c => randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω))
      (fun _ => by unfold randomTournamentProb; positivity)
  simp only [Finset.sum_add_distrib] at h
  let μ := lengthTwoMu n (m n)
  let r := (n : ℝ) ^ (-(1 / 20 : ℝ))
  let s := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hBound : lengthTwoB2 n (m n) ≤ μ ^ 2 * (2 * r) + μ ^ 2 * (2 * r) + 8 * μ * s :=
    h.trans (add_le_add (add_le_add hS hM) hH)
  have hNonneg : 0 ≤ μ ^ 2 * r := by positivity
  calc
    _ ≤ _ := hBound
    _ = 4 * (μ ^ 2 * r) + 8 * (μ * s) := by ring
    _ ≤ 8 * (μ ^ 2 * r) + 8 * (μ * s) :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hNonneg) le_rfl
    _ = _ := by ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
