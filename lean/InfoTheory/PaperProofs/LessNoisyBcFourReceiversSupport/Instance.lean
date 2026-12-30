import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Families
import InfoTheory.Bridge.ChannelAchievability

/-! The cited superposition inner bound holds, with a proof from the channel coding theorem, when
receivers 2, 3 and 4 observe nothing and the first channel is arbitrary. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The channel with one output letter. -/
def silent (X : Type) [Fintype X] : DMC X Unit where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

lemma prof_silent (v : X → ℝ) : prof (silent X) v = 0 := by
  simp [prof, out, silent, negPLogP, log2]

/-- One informative receiver. -/
def solo (A : DMC X Y) : BroadcastChannel4 X Y Unit Unit Unit :=
  indep A (silent X) (silent X) (silent X)

lemma solo_achievable (A : DMC X Y) (P : ProbDist X) {R : ℝ} (h0 : 0 ≤ R)
    (h : R < A.mutualInfo P) : IsBC4Achievable (solo A) R 0 0 0 := by
  classical
  refine ⟨h0, le_rfl, le_rfl, le_rfl, fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := dmc_achievable_lt_mutualInfo A P h0 h he
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨enc, dec, hd⟩ := hN n hn
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun m _ _ _ => enc m, dec, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  refine le_trans (le_of_eq ?_) hd
  unfold dmcAvgError
  rw [if_neg (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)).ne']
  simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← power_marg (solo A) A (fun y => y.1) (fun x y => ?_) (enc m) fun y => dec y ≠ m]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases k : dec (fun i => (y i).1) = m <;> simp [k]
  · simp [solo, indep, silent, Fintype.sum_prod_type]

/-- **Non-vacuity of the cited input.** -/
theorem superposition_solo (A : DMC X Y) : SuperpositionAchievable (solo A) := by
  intro _
  rw [supCoding_eq]
  obtain ⟨m1, m2, m3, m4⟩ := marg_indep A (silent X) (silent X) (silent X)
  rw [solo, m1, m2, m3, m4]
  apply closure_minimal _ isClosed_closure
  rintro r ⟨⟨r1, r2, r3, r4⟩, Q, K, L, M, _, _, _, _, T, hT, hs, h4, h3, h2, h1⟩
  have z2 : r.2.1 = 0 := le_antisymm (h2.trans (by simp [rate2, prof_silent])) r2
  have z3 : r.2.2.1 = 0 := le_antisymm (h3.trans (by simp [rate3, prof_silent])) r3
  have z4 : r.2.2.2 = 0 := le_antisymm (h4.trans (by simp [rate4, prof_silent])) r4
  let P : ProbDist X := ⟨∑ q, ∑ k, ∑ l, ∑ m, T q k l m,
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun m _ => hT q k l m, by
    simp only [mass_sum]; exact hs⟩
  have hI : r.1 ≤ A.mutualInfo P := by
    refine h1.trans ?_
    rw [← prof_joint]
    have := prof_sup A (Q × K × L × M) (fun a => T a.1 a.2.1 a.2.2.1 a.2.2.2) fun a => hT _ _ _ _
    unfold gap at this
    simp only [Fintype.sum_prod_type] at this
    unfold rate1
    change _ ≤ prof A (∑ q, ∑ k, ∑ l, ∑ m, T q k l m)
    linarith
  have hX : Nonempty X := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := P.sum_one
    simp at this
  apply Metric.mem_closure_iff.mpr
  intro ε he
  refine ⟨(max 0 (r.1 - ε/2), 0, 0, 0), ?_, ?_⟩
  · change IsBC4Achievable (solo A) (max 0 (r.1 - ε/2)) 0 0 0
    rcases le_total (r.1 - ε/2) 0 with k | k
    · rw [max_eq_left k]
      refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
      have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
      dsimp only
      rw [hM]
      refine ⟨fun _ _ _ _ _ => Classical.arbitrary X, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton]
      simp
      exact hδ.le
    · rw [max_eq_right k]
      exact solo_achievable A P k (by linarith)
  · have e : r = (r.1, 0, 0, 0) := by
      ext <;> simp [z2, z3, z4]
    rw [e, Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨?_, he⟩
    rw [Real.dist_eq, abs_lt]
    dsimp only
    constructor
    · rcases le_total (r.1 - ε/2) 0 with k | k
      · rw [max_eq_left k]; linarith
      · rw [max_eq_right k]; linarith
    · have := le_max_right 0 (r.1 - ε/2)
      linarith

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
