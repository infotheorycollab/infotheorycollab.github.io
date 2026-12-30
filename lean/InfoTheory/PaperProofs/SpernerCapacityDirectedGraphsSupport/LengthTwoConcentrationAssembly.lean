import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalPoisson
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoEndpointLimits
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Final

/-! Assemble the order bounds and the self-converse conclusion on the same event. -/

noncomputable section

open Filter
open scoped Classical Topology
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

def lengthTwoUpperOrder (n : ℕ) : ℕ := ⌊lengthTwoXn n + lengthTwoEtaN n⌋₊

theorem eventually_lengthTwo_critical_eq_upper :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      m = lengthTwoUpperOrder n := by
  filter_upwards [tendsto_lengthTwoEtaN_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n he m hm
  have hA := (abs_le.mp hm).1
  have hB := (abs_le.mp hm).2
  have hnm : (m : ℝ) ≤ lengthTwoXn n + lengthTwoEtaN n := by linarith only [hB]
  have hHigh : lengthTwoXn n + lengthTwoEtaN n < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hA, he]
  have hLow : m ≤ lengthTwoUpperOrder n := Nat.le_floor hnm
  have hNext : lengthTwoUpperOrder n < m + 1 := (Nat.floor_lt' (Nat.succ_ne_zero m)).mpr hHigh
  omega

theorem eventually_lengthTwo_two_endpoint_orders :
    ∀ᶠ n : ℕ in atTop,
      lengthTwoLowerOrder n ≤ lengthTwoUpperOrder n ∧
        lengthTwoUpperOrder n ≤ lengthTwoLowerOrder n + 1 ∧
        (lengthTwoLowerOrder n < lengthTwoUpperOrder n →
          |(lengthTwoUpperOrder n : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n) := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop 1,
    tendsto_lengthTwoEtaN_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_lengthTwoXn_div_log.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4))]
    with n hL hEta hOrder
  let x := lengthTwoXn n
  let e := lengthTwoEtaN n
  have hX : 3 * log2 (n : ℝ) < x := (lt_div_iff₀ (by linarith : 0 < log2 (n : ℝ))).mp hOrder
  have hE : 0 ≤ e := by unfold e lengthTwoEtaN; positivity
  change e < 1 / 2 at hEta
  let a := lengthTwoLowerOrder n
  let b := lengthTwoUpperOrder n
  have h₁ : a ≤ b := Nat.floor_mono (show x - e ≤ x + e by linarith only [hE])
  have ha : x - e < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ x + e := Nat.floor_le (show 0 ≤ x + e by linarith only [hX, hL, hE])
  have h₂ : b ≤ a + 1 := by
    have hLt : (b : ℝ) < (a : ℝ) + 2 := by linarith only [ha, hb, hEta]
    have hCast : b < a + 2 := by exact_mod_cast hLt
    omega
  refine ⟨h₁, h₂, fun h => abs_le.mpr ⟨?_, by linarith only [hb]⟩⟩
  have hAb : (a : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt h)
  linarith only [ha, hAb]

/-- The lower witness and the exclusion above the upper endpoint reduce
equality to one condition at the upper endpoint. -/
theorem lengthTwo_concentration_event {n : ℕ} (ω : TournamentBits n)
    (hEndpoints : lengthTwoUpperOrder n ≤ lengthTwoLowerOrder n + 1)
    (hLow : 0 < lengthTwoZ n (lengthTwoLowerOrder n) ω)
    (hHi : spernerMaxCode (tournamentOfBits n ω) 2 < lengthTwoUpperExcludedOrder n)
    (hMatch : lengthTwoLowerOrder n < lengthTwoUpperOrder n →
      spernerMaxCode (tournamentOfBits n ω) 2 = lengthTwoUpperOrder n →
        0 < lengthTwoZ n (lengthTwoUpperOrder n) ω) :
    let W := spernerMaxCode (tournamentOfBits n ω) 2
    let S := maxSelfConverseOrder (tournamentOfBits n ω)
    W = S ∧ (W = lengthTwoLowerOrder n ∨ W = lengthTwoUpperOrder n) := by
  intro W S
  have hSW : S ≤ W := maxSelfConverseOrder_le_W2 _ (isTournament_tournamentOfBits n ω)
  have hLower : lengthTwoLowerOrder n ≤ S := lengthTwoZ_pos_le_maxSelfConverseOrder ω hLow
  change W < lengthTwoUpperOrder n + 1 at hHi
  by_cases h : W = lengthTwoLowerOrder n
  · exact ⟨by omega, Or.inl h⟩
  · have h' : W = lengthTwoUpperOrder n := by omega
    have hStrict : lengthTwoLowerOrder n < lengthTwoUpperOrder n := by omega
    have hS : lengthTwoUpperOrder n ≤ S := lengthTwoZ_pos_le_maxSelfConverseOrder ω (hMatch hStrict h')
    exact ⟨by omega, Or.inr h'⟩

theorem lengthTwo_concentration_prob_of_bad_events {n : ℕ} {δ : ℝ}
    (hEnds : lengthTwoUpperOrder n ≤ lengthTwoLowerOrder n + 1)
    (hLow : randomTournamentProb n (fun ω => lengthTwoZ n (lengthTwoLowerOrder n) ω = 0) ≤ δ)
    (hHigh : randomTournamentProb n (fun ω =>
      lengthTwoUpperExcludedOrder n ≤ spernerMaxCode (tournamentOfBits n ω) 2) ≤ δ)
    (hNon : lengthTwoLowerOrder n < lengthTwoUpperOrder n →
      randomTournamentProb n (fun ω => spernerMaxCode (tournamentOfBits n ω) 2 = lengthTwoUpperOrder n ∧
        lengthTwoZ n (lengthTwoUpperOrder n) ω = 0) ≤ δ) :
    1 - 3 * δ ≤ randomTournamentProb n (fun ω =>
      let W := spernerMaxCode (tournamentOfBits n ω) 2
      let S := maxSelfConverseOrder (tournamentOfBits n ω)
      W = S ∧ (W = lengthTwoLowerOrder n ∨ W = lengthTwoUpperOrder n)) := by
  let W (ω : TournamentBits n) := spernerMaxCode (tournamentOfBits n ω) 2
  let P (ω : TournamentBits n) := 0 < lengthTwoZ n (lengthTwoLowerOrder n) ω
  let Q (ω : TournamentBits n) := W ω < lengthTwoUpperExcludedOrder n
  let R (ω : TournamentBits n) := lengthTwoLowerOrder n < lengthTwoUpperOrder n →
    W ω = lengthTwoUpperOrder n → 0 < lengthTwoZ n (lengthTwoUpperOrder n) ω
  have hδ : 0 ≤ δ := (show 0 ≤ randomTournamentProb n (fun ω => lengthTwoZ n (lengthTwoLowerOrder n) ω = 0) by
    unfold randomTournamentProb
    positivity).trans hLow
  have hP : randomTournamentProb n (fun ω => ¬ P ω) ≤ δ := by simpa [P] using hLow
  have hQ : randomTournamentProb n (fun ω => ¬ Q ω) ≤ δ := by simpa [Q] using hHigh
  have hR : randomTournamentProb n (fun ω => ¬ R ω) ≤ δ := by
    by_cases hStrict : lengthTwoLowerOrder n < lengthTwoUpperOrder n
    · simpa [R, W, hStrict] using hNon hStrict
    · have hZero : randomTournamentProb n (fun ω => ¬ R ω) = 0 := by simp [R, hStrict, randomTournamentProb]
      exact hZero ▸ hδ
  have hNot : randomTournamentProb n (fun ω => ¬ (P ω ∧ Q ω)) ≤ 2 * δ := by
    refine (threshold_prob_le_sum_of_two (fun _ h => not_and_or.mp h)).trans ?_
    linarith only [hP, hQ]
  have hAnd := randomTournamentProb_and_ge (fun ω => P ω ∧ Q ω) R hNot hR
  have hAll := threshold_prob_mono (P := fun ω => (P ω ∧ Q ω) ∧ R ω) (fun ω h =>
    lengthTwo_concentration_event ω hEnds h.1.1 h.1.2 h.2)
  linarith only [hAnd, hAll]

private theorem critical_order_error (U V W e ε R : ℝ)
    (hUV : U ≤ V + ε) (hVU : V ≤ U + ε) (hComp : V + W = 1) (hErr : |W - e| ≤ R) :
    |U - (1 - e)| ≤ ε + R := by
  obtain ⟨hLo, hHi⟩ := abs_le.mp hErr
  exact abs_le.mpr ⟨by linarith only [hVU, hComp, hLo, hHi],
    by linarith only [hUV, hComp, hLo, hHi]⟩

private theorem order_error_of_witness {Ω : Type*} (prob : (Ω → Prop) → ℝ)
    (hUnion : ∀ {P Q R : Ω → Prop}, (∀ ω, P ω → Q ω ∨ R ω) → prob P ≤ prob Q + prob R)
    (hCompl : ∀ P : Ω → Prop, prob P + prob (fun ω => ¬ P ω) = 1)
    (W Z : Ω → ℕ) (m : ℕ) (e ε R : ℝ)
    (hWitness : ∀ ω, 0 < Z ω → m ≤ W ω)
    (hTail : prob (fun ω => m < W ω) ≤ ε)
    (hNon : prob (fun ω => W ω = m ∧ Z ω = 0) ≤ ε)
    (hErr : |prob (fun ω => Z ω = 0) - e| ≤ R) :
    |prob (fun ω => W ω = m) - (1 - e)| ≤ ε + R := by
  let P (ω : Ω) := W ω = m
  let Q (ω : Ω) := 0 < Z ω
  have hCover₁ : ∀ ω, P ω → Q ω ∨ (W ω = m ∧ Z ω = 0) := by
    intro ω hP
    by_cases h : Q ω
    · exact Or.inl h
    · exact Or.inr ⟨hP, Nat.eq_zero_of_not_pos h⟩
  have hPQ : prob P ≤ prob Q + ε := (hUnion hCover₁).trans (add_le_add le_rfl hNon)
  have hCover₂ : ∀ ω, Q ω → P ω ∨ m < W ω := by
    intro ω hQ
    exact (eq_or_lt_of_le (hWitness ω hQ)).elim (fun h => Or.inl h.symm) Or.inr
  have hQP : prob Q ≤ prob P + ε := (hUnion hCover₂).trans (add_le_add le_rfl hTail)
  have hZero : (fun ω => ¬ Q ω) = fun ω => Z ω = 0 := by
    funext ω
    exact propext ⟨Nat.eq_zero_of_not_pos, fun h hQ => (Nat.ne_of_gt hQ) h⟩
  have hComp : prob Q + prob (fun ω => Z ω = 0) = 1 :=
    (congrArg (fun E => prob Q + prob E) hZero).symm.trans (hCompl Q)
  exact critical_order_error (prob P) (prob Q) (prob (fun ω => Z ω = 0)) e ε R hPQ hQP hComp hErr

/-- On the critical window, disagreement of the order-m event with the
positive-count event is controlled by the upper tail and the exclusion
of non-involutive witnesses. -/
theorem lengthTwo_order_error {n m : ℕ} {ε : ℝ}
    (hTail : randomTournamentProb n (fun ω => m < spernerMaxCode (tournamentOfBits n ω) 2) ≤ ε)
    (hNon : randomTournamentProb n (fun ω => spernerMaxCode (tournamentOfBits n ω) 2 = m ∧ lengthTwoZ n m ω = 0) ≤ ε) :
    |randomTournamentProb n (fun ω => spernerMaxCode (tournamentOfBits n ω) 2 = m) -
      (1 - Real.exp (-lengthTwoMu n m))| ≤
      ε + 2 * tvDistPoisson n (lengthTwoZ n m) (lengthTwoMu n m) :=
  order_error_of_witness (randomTournamentProb n) (@threshold_prob_le_sum_of_two n) (threshold_prob_add_compl (n := n))
    (fun ω => spernerMaxCode (tournamentOfBits n ω) 2) (lengthTwoZ n m) m
    (Real.exp (-lengthTwoMu n m)) ε (2 * tvDistPoisson n (lengthTwoZ n m) (lengthTwoMu n m))
    (fun ω h => lengthTwoZ_pos_le_spernerMaxCode ω h) hTail hNon (lengthTwoPoisson_zero_error n _ _)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
