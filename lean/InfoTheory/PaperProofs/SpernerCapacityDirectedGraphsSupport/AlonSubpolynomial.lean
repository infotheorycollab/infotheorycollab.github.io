import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SelfBounding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The subpolynomial-probability formulation of Alon's conjecture in Theorem 4. -/

noncomputable section

open scoped Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- For fixed `c`, the event in Alon's conjecture has probability at least
`n^(-δ)` eventually for each positive `δ`. -/
def AlonSubpolynomialProbability (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (-δ) ≤ randomTournamentProb n (fun ori =>
      expSpernerCapacity (tournamentOfBits n ori) ≤ c * log2 (n : ℝ))

private theorem randomTournamentProb_mono_event {n : ℕ} {A B : TournamentBits n → Prop}
    (h : ∀ ori, A ori → B ori) : randomTournamentProb n A ≤ randomTournamentProb n B := by
  unfold randomTournamentProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card
    (show Finset.univ.filter A ⊆ Finset.univ.filter B from
      fun ori hA => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h ori (Finset.mem_filter.mp hA).2⟩)

private theorem randomTournamentProb_add_compl {n : ℕ} (A : TournamentBits n → Prop) :
    randomTournamentProb n A + randomTournamentProb n (fun ori => ¬ A ori) = 1 := by
  have h := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ A
    (fun ori => Classical.propDecidable (A ori)) (fun ori => Classical.propDecidable (¬ A ori))
  unfold randomTournamentProb
  rw [← add_div, ← Nat.cast_add, h, Finset.card_univ,
    div_self (by positivity : (Fintype.card (TournamentBits n) : ℝ) ≠ 0)]

private theorem exp_neg_mul_log2_eq_rpow {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    Real.exp (-(a * log2 (n : ℝ))) = (n : ℝ) ^ (-(a / Real.log 2)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_def_of_pos hn0]
  unfold log2
  congr 1
  ring

/-- A subpolynomial lower probability bound boosts to a polynomial upper bound on
failure at every fixed larger threshold. -/
theorem thm4_part3_subpolynomial_boost (hBLM : BoucheronLugosiMassartInput)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hprob : AlonSubpolynomialProbability c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      randomTournamentProb n (fun ori =>
        (c + η) * log2 (n : ℝ) < expSpernerCapacity (tournamentOfBits n ori)) ≤
      (n : ℝ) ^ (-γ) := by
  let a := 4 / Real.exp 1
  let κ := (η / 2) ^ 2 / (2 * a * (c + η / 2))
  let kUpper := (η / 2) ^ 2 / (2 * a * (c + η / 2) + a * (η / 2))
  have hκ : 0 < κ := by dsimp [κ, a]; positivity
  have hkUpper : 0 < kUpper := by dsimp [kUpper, a]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ := κ / (2 * Real.log 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨kUpper / Real.log 2, div_pos hkUpper hlog, ?_⟩
  filter_upwards [hprob δ hδ, eventually_ge_atTop 2] with n hweak hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hstrict : Real.exp (-κ * log2 (n : ℝ)) < (n : ℝ) ^ (-δ) := by
    rw [neg_mul, exp_neg_mul_log2_eq_rpow hn]
    apply Real.rpow_lt_rpow_of_exponent_lt hn1
    dsimp [δ]
    rw [neg_lt_neg_iff]
    calc
      κ / (2 * Real.log 2) = (κ / Real.log 2) / 2 := by ring
      _ < κ / Real.log 2 := div_lt_self (div_pos hκ hlog) (by norm_num)
  have hboost := ((thm4_part3_alon_equivalence hBLM).1 c η hc hη n hn
    (hstrict.trans_le hweak)).2
  calc
    randomTournamentProb n (fun ori =>
        (c + η) * log2 (n : ℝ) < expSpernerCapacity (tournamentOfBits n ori))
      ≤ randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≥ (c + η) * log2 (n : ℝ)) :=
      randomTournamentProb_mono_event fun _ h => h.le
    _ ≤ Real.exp (-(kUpper * log2 (n : ℝ))) := by simpa only [kUpper, a, neg_mul] using hboost
    _ = (n : ℝ) ^ (-(kUpper / Real.log 2)) := exp_neg_mul_log2_eq_rpow hn _

/-- Alon's conjecture is equivalent to the existence of a fixed threshold constant
at which the event has a subpolynomial lower probability bound. -/
theorem thm4_part3_iff_subpolynomial (hBLM : BoucheronLugosiMassartInput) :
    Statement ↔ ∃ c : ℝ, 0 < c ∧ AlonSubpolynomialProbability c := by
  constructor
  · rintro ⟨c, hc, hstatement⟩
    refine ⟨c, hc, fun δ hδ => ?_⟩
    obtain ⟨N, _, hN⟩ := hstatement (1 / 2) (by norm_num)
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_ge_atTop N] with n hpow hn
    have h := hN n hn
    change 1 - (1 / 2 : ℝ) ≤ randomTournamentProb n (fun ori =>
      expSpernerCapacity (tournamentOfBits n ori) ≤ c * log2 (n : ℝ)) at h
    linarith
  · rintro ⟨c, hc, hweak⟩
    have ⟨γ, hγ, htail⟩ := thm4_part3_subpolynomial_boost hBLM hc one_pos hweak
    refine ⟨c + 1, by positivity, fun ε hε => ?_⟩
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
    have hbound : ∀ᶠ n : ℕ in atTop,
        1 - ε ≤ randomTournamentProb n (fun ori =>
          expSpernerCapacity (tournamentOfBits n ori) ≤ (c + 1) * log2 (n : ℝ)) := by
      filter_upwards [htail, htend.eventually_lt_const hε] with n htail' hpow
      have hsum := randomTournamentProb_add_compl (n := n) (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤ (c + 1) * log2 (n : ℝ))
      simp only [not_le] at hsum
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
    exact ⟨max 2 N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
