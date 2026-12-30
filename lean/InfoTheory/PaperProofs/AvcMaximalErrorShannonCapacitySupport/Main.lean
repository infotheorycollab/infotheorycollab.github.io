import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Achievability
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Converse
import InfoTheory.Known.Certificates.AvcDeterministicMaximalError

/-! # The capacity theorem and the strong converse -/

open scoped BigOperators Topology
open Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError
open InfoTheory.Known.Certificates.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

lemma achievable_bddAbove [Nonempty S] [Nonempty Y] (W : AVC S X Y) :
    BddAbove { R : ℝ | IsAvcDetMaxAchievable W R } :=
  ⟨_, fun _ h => rate_le_of_isAvcDetMaxAchievable W h⟩

/-- An achievable rate is supported at every error level and all large lengths. -/
lemma hasCode_of_achievable {W : AVC S X Y} {R R' ε : ℝ} (h : IsAvcDetMaxAchievable W R)
    (hR : R' ≤ R) (hε : 0 < ε) : ∀ᶠ n in atTop, HasCode W ε R' n := by
  obtain ⟨N, hN⟩ := h.2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨enc, dec, herr⟩ := hN n hn
  refine ⟨_, enc, dec, ?_, herr⟩
  have h1 : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  have h2 : (⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) ≤
      ((Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h3 : (1 : ℝ) ≤ ((Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have h4 := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))
  linarith

/-- **Capacity theorem.** The deterministic-code maximal-error capacity is the largest value of
`min(J_W(P), A(G_W, P))` over input laws `P`; the maximum is attained. -/
theorem capacity_isGreatest [Nonempty S] [Nonempty X] [Nonempty Y] (W : AVC S X Y) :
    IsGreatest (Set.range (ckValue W)) (avcDetMaxCapacity W) := by
  have hC0 := avcDetMaxCapacity_nonneg W
  have hupper : ∀ P, ckValue W P ≤ avcDetMaxCapacity W := by
    intro P
    refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
    rcases lt_or_ge R 0 with h | h
    · exact h.le.trans hC0
    · exact le_csSup (achievable_bddAbove W) (achievable_of_lt W P h hR)
  refine ⟨?_, by rintro _ ⟨P, rfl⟩; exact hupper P⟩
  obtain ⟨P, hP⟩ := converse W (ε := 1 / 4) (R := avcDetMaxCapacity W) (by norm_num) hC0 (by
    intro R' hR'
    obtain ⟨R, hR, hRR⟩ := exists_lt_of_lt_csSup ⟨0, isAvcDetMaxAchievable_zero W⟩ hR'
    exact (hasCode_of_achievable hR hRR.le (by norm_num)).frequently)
  exact ⟨P, le_antisymm (hupper P) hP⟩

/-- **Strong converse below error one half.** Above capacity, no code with maximal error
`ε < 1/2` exists at any large length. -/
theorem strong_converse [Nonempty S] [Nonempty X] [Nonempty Y] (W : AVC S X Y) {ε R : ℝ}
    (hε : ε < 1 / 2) (hR : avcDetMaxCapacity W < R) : ∀ᶠ n in atTop, ¬ HasCode W ε R n := by
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, HasCode W ε R n := by simpa [Filter.Frequently] using hcon
  have hC0 := avcDetMaxCapacity_nonneg W
  obtain ⟨P, hP⟩ := converse W hε (hC0.trans hR.le) (R := R) (by
    intro R' hR'
    refine hfreq.mono fun n hn => ?_
    obtain ⟨M, enc, dec, hM, herr⟩ := hn
    refine ⟨M, enc, dec, le_trans ?_ hM, herr⟩
    have : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
    linarith)
  exact absurd ((capacity_isGreatest W).2 ⟨P, rfl⟩) (not_le.mpr (hR.trans_le hP))

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
