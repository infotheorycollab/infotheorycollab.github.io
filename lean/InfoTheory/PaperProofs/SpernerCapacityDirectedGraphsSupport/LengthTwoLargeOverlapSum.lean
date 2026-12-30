import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCandidateOverlapCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRestrictedMatching
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAgreementTerm
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapFiberSum

/-! Bound distinct involution pairs with high agreement. -/

noncomputable section

open Filter
open scoped BigOperators Topology Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Distinct candidates of specified overlap and agreement size. -/
def lengthTwoDistinctAgreementFiber {n m : ℕ} (a : lengthTwoCandidates n m) (b d : ℕ) :
    Finset (lengthTwoCandidates n m) :=
  (lengthTwoDistinctOverlapFiber a b).filter fun c => (lengthTwoAgreement a.val c.val).card = d

theorem lengthTwoDistinctAgreementFiber_card_le {n m : ℕ} (a : lengthTwoCandidates n m)
    {b d : ℕ} (hb : b ≤ m) (hm : 1 ≤ m) :
    (lengthTwoDistinctAgreementFiber a b d).card ≤ n ^ (m - b) * m ^ (3 * (m - d)) := by
  have hCount : (lengthTwoDistinctAgreementFiber a b d).card ≤ (lengthTwoAgreementFiber a.val b d).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro c hc
      obtain ⟨hOverlap, hAgree⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨c.property, (Finset.mem_filter.mp hOverlap).2, hAgree⟩
    · exact Subtype.val_injective.injOn
  exact hCount.trans (lengthTwoAgreementFiber_card_le_powers a.val a.property hb hm)

/-- Full agreement forces the omitted diagonal. -/
theorem lengthTwoDistinctAgreementFiber_agreement_lt {n m b d : ℕ} (a : lengthTwoCandidates n m)
    {c : lengthTwoCandidates n m} (hc : c ∈ lengthTwoDistinctAgreementFiber a b d) : d < m := by
  obtain ⟨hFiber, hCard⟩ := Finset.mem_filter.mp hc
  have hNe := (Finset.mem_erase.mp (Finset.mem_filter.mp hFiber).1).1
  by_contra! h
  exact hNe (lengthTwoAgreement_full_unique a c (hCard.symm ▸ h)).symm

/-- The high-agreement fiber is bounded relative to the success
probability of the fixed first involution. -/
theorem eventually_lengthTwo_highAgreement_actual_term_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : lengthTwoCandidates n (m n)) (b d : ℕ),
      d ≤ b → b ≤ m n → (9 / 10 : ℝ) * (m n : ℝ) < (d : ℝ) →
      (∑ c ∈ lengthTwoDistinctAgreementFiber a b d,
        randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        (1 / (2 : ℝ) ^ lengthTwoR (m n)) * (2 * (n : ℝ) ^ (-((m n - d : ℕ) : ℝ) / 2)) := by
  filter_upwards [eventually_lengthTwo_highAgreement_term_le hm, eventually_lengthTwoCenteredOrder_size hm]
    with n hTerm hSize a b d hdb hb hd
  let F := lengthTwoDistinctAgreementFiber a b d
  let r := lengthTwoR (m n)
  let e := ((lengthTwoR b : ℝ) + lengthTwoR d) / 2
  let p := 1 / (2 : ℝ) ^ r
  let saving := (r : ℝ) - e
  have hJoint (c : lengthTwoCandidates n (m n)) (hc : c ∈ F) :
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω) ≤
        p * (2 : ℝ) ^ (-saving) := by
    obtain ⟨hFiber, hAgreement⟩ := Finset.mem_filter.mp hc
    have hOverlap := (Finset.mem_filter.mp hFiber).2
    have h := lengthTwoCandidate_joint_prob_le a.val c.val a.property c.property
    dsimp only at h
    rw [hOverlap, hAgreement] at h
    refine h.trans_eq ?_
    change (2 : ℝ) ^ e / (2 : ℝ) ^ (2 * r) = p * (2 : ℝ) ^ (-saving)
    unfold p saving
    rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, two_mul, pow_add]
    field_simp
  have hCard : (F.card : ℝ) ≤ (n : ℝ) ^ (m n - b) * (m n : ℝ) ^ (3 * (m n - d)) := by
    exact_mod_cast lengthTwoDistinctAgreementFiber_card_le a hb (le_trans (by decide) hSize.1)
  calc
    _ ≤ ∑ _c ∈ F, p * (2 : ℝ) ^ (-saving) := Finset.sum_le_sum hJoint
    _ = (F.card : ℝ) * (p * (2 : ℝ) ^ (-saving)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ (m n - b) * (m n : ℝ) ^ (3 * (m n - d))) * (p * (2 : ℝ) ^ (-saving)) :=
      mul_le_mul_of_nonneg_right hCard (by unfold p; positivity)
    _ = p * ((n : ℝ) ^ (m n - b) * (m n : ℝ) ^ (3 * (m n - d)) * (2 : ℝ) ^ (-saving)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hTerm b d hdb hb hd) (by unfold p; positivity)

/-- Summing over the lost agreement vertices and the smaller overlap
deficit costs at most `8 μ n^(-1/2)` in the actual joint probability sum. -/
theorem eventually_lengthTwo_highAgreement_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let I := (Finset.range (m n + 1)).filter (fun t => 1 ≤ t ∧ (9 / 10 : ℝ) * (m n : ℝ) < ((m n - t : ℕ) : ℝ))
      (∑ a : lengthTwoCandidates n (m n), ∑ t ∈ I, ∑ h ∈ Finset.range (t + 1),
        ∑ c ∈ lengthTwoDistinctAgreementFiber a (m n - h) (m n - t),
          randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        8 * lengthTwoMu n (m n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_highAgreement_actual_term_le hm, eventually_ge_atTop (1 : ℕ),
    hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hTerm hn hr I
  let r := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let p := 1 / (2 : ℝ) ^ lengthTwoR (m n)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hI (t : ℕ) (ht : t ∈ I) := Finset.mem_filter.mp ht
  have hGeom := lengthTwo_overlap_fiber_sum_le I (fun t => Finset.range (t + 1))
    (r := r) (by dsimp only [r]; positivity) hr (fun t ht => (hI t ht).2.1)
    (fun _ _ _ hh => Nat.le_of_lt_succ (Finset.mem_range.mp hh))
  have hSum (a : lengthTwoCandidates n (m n)) :
      (∑ t ∈ I, ∑ h ∈ Finset.range (t + 1),
        ∑ c ∈ lengthTwoDistinctAgreementFiber a (m n - h) (m n - t),
          randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        p * (8 * r) := by
    calc
      _ ≤ ∑ t ∈ I, ∑ h ∈ Finset.range (t + 1), p * (2 * r ^ t) := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨htRange, htPos, htHigh⟩ := hI t ht
        have htM := Nat.le_of_lt_succ (Finset.mem_range.mp htRange)
        apply Finset.sum_le_sum
        intro h hh
        have hhT := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
        have hApply := hTerm a (m n - h) (m n - t) (Nat.sub_le_sub_left hhT _) (Nat.sub_le _ _) htHigh
        have hPower : r ^ t = (n : ℝ) ^ (-(t : ℝ) / 2) := by
          unfold r
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          congr 1
          ring
        simpa only [Nat.sub_sub_self htM, ← hPower, p] using hApply
      _ = p * (∑ t ∈ I, ∑ h ∈ Finset.range (t + 1), 2 * r ^ t) := by simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGeom (by unfold p; positivity)
  calc
    _ ≤ ∑ _a : lengthTwoCandidates n (m n), p * (8 * r) := Finset.sum_le_sum fun a _ => hSum a
    _ = _ := by
      rw [lengthTwoMu_eq_card_div, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      unfold p r
      ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
