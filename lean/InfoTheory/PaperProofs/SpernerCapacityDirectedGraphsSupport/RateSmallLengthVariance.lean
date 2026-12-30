import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTournamentTails
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem5EfronStein

/-! The variance and Chebyshev step at lengths below the logarithmic cutoff. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

attribute [local instance] tournamentDeletedFintype

private theorem fixedLength_square_drops {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V)
    (hne : ∀ v : V, Nonempty {u : V // u ≠ v}) (k : ℕ) :
    let Δ (v : V) := spernerLogRate D (k + 1) - spernerLogRate (deleteVertex D v) (k + 1)
    let ratio := (spernerMaxCode D k : ℝ) / (spernerMaxCode D (k + 1) : ℝ)
    (∑ v, (Δ v) ^ 2 ≤ 4 / Real.exp 1) ∧
      ∀ q : ℝ, 0 < q → q ≤ Real.exp (-1) → ratio ≤ q →
        ∑ v, (Δ v) ^ 2 ≤ q * (1 - Real.log q) ^ 2 := by
  intro Δ ratio
  letI (v : V) : Nonempty {u : V // u ≠ v} := hne v
  have hk : 1 ≤ k + 1 := by omega
  obtain ⟨C, hC, hCne, hCmax⟩ := exists_positiveLength_optimalCode D hk
  let p (v : V) := codebookVertexFrequency C v
  have hp0 (v : V) : 0 ≤ p v := codebookVertexFrequency_nonneg C v
  have hpSum : ∑ v, p v = 1 := sum_codebookVertexFrequency hk C hCne
  have hp1 (v : V) : p v ≤ 1 := hpSum ▸ Finset.single_le_sum (fun u _ => hp0 u) (Finset.mem_univ v)
  have hdrop (v : V) : 0 ≤ Δ v ∧ Δ v ≤ binaryEntropyNat (p v) := by
    have h := zk_occurrence_mask_bound D v hk C hC hCne hCmax
    have hfreq := codebookVertexFrequency_eq_mask hk C hCne v
    dsimp only at hfreq h
    rw [← hfreq] at h
    exact ⟨h.1, h.2.1⟩
  constructor
  · have hlocal (v : V) : (Δ v) ^ 2 ≤ p v * (4 / Real.exp 1) := by
      have hlin := (hdrop v).2.trans (binaryEntropyNat_le_mul_one_sub_log (hp1 v))
      calc
        _ ≤ (p v * (1 - Real.log (p v))) ^ 2 := pow_le_pow_left₀ (hdrop v).1 hlin 2
        _ = p v * (p v * (1 - Real.log (p v)) ^ 2) := by ring
        _ ≤ _ := by
          by_cases hp : p v = 0
          · rw [hp]; simp
          · refine mul_le_mul_of_nonneg_left (mul_one_sub_log_sq_le_four_div_e ?_ ?_) (hp0 v)
            · exact lt_of_le_of_ne (hp0 v) (Ne.symm hp)
            · exact (hp1 v).trans (Real.one_le_exp (by norm_num))
    calc
      _ ≤ ∑ v, p v * (4 / Real.exp 1) := Finset.sum_le_sum (fun v _ => hlocal v)
      _ = _ := by rw [← Finset.sum_mul, hpSum, one_mul]
  · intro q hq hq' hratio
    exact (rate_drop_bounds_of_frequency_cap p Δ hq hq'
      (fun v => ⟨hp0 v, (codebookVertexFrequency_le_rate_ratio D C hC hCne hCmax v).trans hratio⟩)
      hpSum hdrop).2

private theorem expectation_le_of_bad_event {n : ℕ} (f : TournamentBits n → ℝ)
    (bad : TournamentBits n → Prop) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hoff : ∀ ω, ¬ bad ω → f ω ≤ a) (hon : ∀ ω, bad ω → f ω ≤ b) :
    randomTournamentExpect n f ≤ a + b * randomTournamentProb n bad := by
  unfold randomTournamentExpect randomTournamentProb
  have hcard : (Fintype.card (TournamentBits n) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc]
  have hsum : (∑ ω : TournamentBits n, f ω) ≤
      a * (Fintype.card (TournamentBits n) : ℝ) + b * ((Finset.univ.filter bad).card : ℝ) := by
    calc
      _ ≤ ∑ ω : TournamentBits n, (a + if bad ω then b else 0) := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases h : bad ω
        · rw [if_pos h]; linarith [hon ω h]
        · simpa [h] using hoff ω h
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_comm a, mul_comm b]
  have h := div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ (Fintype.card (TournamentBits n) : ℝ) by positivity)
  rwa [add_div, mul_div_cancel_right₀ _ hcard] at h

/-- A high-probability bound on the short-code ratio controls the lower-length
variance. The bad outcomes contribute at most `4/e` each before averaging. -/
theorem smallLength_tournamentRate_tail
    (hES : InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.EfronStein)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {q z : ℝ}
    (hq : 0 < q) (hq' : q ≤ Real.exp (-1)) (hz : 0 < z)
    (bad : TournamentBits n → Prop) (hgood : ∀ ω, ¬ bad ω →
      (spernerMaxCode (tournamentOfBits n ω) k : ℝ) /
        (spernerMaxCode (tournamentOfBits n ω) (k + 1) : ℝ) ≤ q) :
    let f (ω : TournamentBits n) := spernerLogRate (tournamentOfBits n ω) (k + 1)
    randomTournamentProb n (fun ω => |f ω - randomTournamentExpect n f| > z) ≤
      (q * (1 - Real.log q) ^ 2 + (4 / Real.exp 1) * randomTournamentProb n bad) / z ^ 2 := by
  intro f
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne (v : Fin n) : Nonempty {u : Fin n // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [tournamentDelete_card]; omega)
  let fv (v : Fin n) (ω : TournamentBits n) := spernerLogRate (deleteVertex (tournamentOfBits n ω) v) (k + 1)
  refine (chebyshev_randomTournament f hz).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg z))
  refine (efron_stein_vertex_blocks hES f fv (fun v ω₁ ω₂ h =>
    congrArg (fun D => spernerLogRate D (k + 1)) (tournament_delete_dependence v ω₁ ω₂ h))).trans ?_
  exact expectation_le_of_bad_event _ bad (mul_nonneg hq.le (sq_nonneg _)) (by positivity)
    (fun ω hω => (fixedLength_square_drops _ hne k).2 q hq hq' (hgood ω hω))
    (fun ω _ => (fixedLength_square_drops _ hne k).1)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
