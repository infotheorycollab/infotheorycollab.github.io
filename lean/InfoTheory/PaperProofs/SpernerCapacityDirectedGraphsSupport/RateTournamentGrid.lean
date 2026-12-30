import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateDiscretizationGrid
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateEnvelopeComparison

/-! The discretization endpoints for actual tournament rates and envelopes. -/

noncomputable section

open scoped BigOperators Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem spernerLogRate_nonneg_le_logCard {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) (k : ℕ) : 0 ≤ spernerLogRate D k ∧ spernerLogRate D k ≤ Real.log (Fintype.card V : ℝ) := by
  have hCard1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  by_cases hk : k = 0
  · subst k
    simp [spernerLogRate, Real.log_nonneg hCard1]
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have h1 : (1 : ℝ) ≤ spernerMaxCode D k := by exact_mod_cast one_le_spernerMaxCode D k
    have hW : spernerMaxCode D k ≤ Fintype.card V ^ k := by
      unfold spernerMaxCode
      rw [if_neg hk]
      apply Finset.sup_le
      intro C _
      split_ifs
      · simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ C
      · exact Nat.zero_le _
    have hlog := Real.log_le_log (zero_lt_one.trans_le h1)
      (show (spernerMaxCode D k : ℝ) ≤ (Fintype.card V : ℝ) ^ k by exact_mod_cast hW)
    rw [Real.log_pow] at hlog
    exact ⟨div_nonneg (Real.log_nonneg h1) hkR.le,
      (div_le_iff₀ hkR).mpr (hlog.trans_eq (mul_comm _ _))⟩

private theorem logEnvelope_monotone {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V) :
    Monotone (fun l => Real.log (spernerEnvelope D l)) := by
  intro l m hlm
  by_cases h : l = 0
  · subst l
    simpa [spernerEnvelope] using Real.log_nonneg (one_le_spernerEnvelope D m)
  · obtain ⟨i, hi, hil, heq⟩ := exists_spernerEnvelope_log_eq_rate D (Nat.pos_of_ne_zero h)
    change Real.log (spernerEnvelope D l) ≤ Real.log (spernerEnvelope D m)
    rw [heq]
    exact spernerLogRate_le_logEnvelope D hi (hil.trans hlm)

private theorem logEnvelope_nonneg_le_logCard {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) (k : ℕ) :
    0 ≤ Real.log (spernerEnvelope D k) ∧ Real.log (spernerEnvelope D k) ≤ Real.log (Fintype.card V : ℝ) := by
  refine ⟨Real.log_nonneg (one_le_spernerEnvelope D k), ?_⟩
  by_cases hk : k = 0
  · subst k
    have hCard1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    simpa [spernerEnvelope] using Real.log_nonneg hCard1
  · obtain ⟨i, _, _, heq⟩ := exists_spernerEnvelope_log_eq_rate D (Nat.pos_of_ne_zero hk)
    rw [heq]
    exact (spernerLogRate_nonneg_le_logCard D i).2

private theorem logEnvelope_tendsto {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V) :
    Tendsto (fun m : ℕ => Real.log (spernerEnvelope D m)) atTop (nhds (Real.log (expSpernerCapacity D))) :=
  (Real.continuousAt_log (Real.rpow_pos_of_pos (by norm_num) _).ne').tendsto.comp
    (tendsto_spernerEnvelope_expSpernerCapacity D)

private theorem logEnvelope_mean_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun m : ℕ => randomTournamentExpect n (fun ω => Real.log (spernerEnvelope (tournamentOfBits n ω) m)))
      atTop (nhds (randomTournamentExpect n (fun ω => Real.log (expSpernerCapacity (tournamentOfBits n ω))))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold randomTournamentExpect
  have hsum (S : Finset (TournamentBits n)) :
      Tendsto (fun m : ℕ => ∑ ω ∈ S, Real.log (spernerEnvelope (tournamentOfBits n ω) m)) atTop
        (nhds (∑ ω ∈ S, Real.log (expSpernerCapacity (tournamentOfBits n ω)))) := by
    induction S using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert ω S hω ih =>
      simp only [Finset.sum_insert hω]
      exact (logEnvelope_tendsto (tournamentOfBits n ω)).add ih
  exact (hsum Finset.univ).div_const _

/-- A polynomial-sized set of concrete tournament rate and envelope tests controls
all deviations at blocklengths at least `k₀`. -/
theorem thm5_tournament_endpoint_tests {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀) {z : ℝ} (hz : 0 < z) :
    let L := Real.log (n : ℝ)
    let Z (k : ℕ) (ω : TournamentBits n) := spernerLogRate (tournamentOfBits n ω) k
    let F (k : ℕ) (ω : TournamentBits n) := Real.log (spernerEnvelope (tournamentOfBits n ω) k)
    let FInf (ω : TournamentBits n) := Real.log (expSpernerCapacity (tournamentOfBits n ω))
    let I := Fin (⌊L / z⌋₊ + 1) ×
      (Bool ⊕ ((Fin (⌊(L / z) ^ 2⌋₊ + 1) × Fin (⌊L / z⌋₊ + 1)) × Bool))
    ∃ tests : I → TournamentBits n → ℝ,
      (∀ a, (∃ k, k₀ ≤ k ∧ tests a = Z k) ∨ (∃ l, k₀ ≤ l ∧ tests a = F l) ∨ tests a = FInf) ∧
      ∀ ω, (∀ a, |tests a ω - randomTournamentExpect n (tests a)| ≤ z) →
        ∀ k : ℕ, k₀ ≤ k → |Z k ω - randomTournamentExpect n (Z k)| ≤ 3 * z := by
  intro L Z F FInf I
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hZ (k ω) : 0 ≤ Z k ω ∧ Z k ω ≤ L := by
    simpa only [L, Z, Fintype.card_fin] using spernerLogRate_nonneg_le_logCard (tournamentOfBits n ω) k
  have hF (k ω) : 0 ≤ F k ω ∧ F k ω ≤ L := by
    simpa only [L, F, Fintype.card_fin] using logEnvelope_nonneg_le_logCard (tournamentOfBits n ω) k
  have hZmono (ω : TournamentBits n) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : (i : ℝ) * Z i ω ≤ (j : ℝ) * Z j ω := by
    have hiR : (0 : ℝ) < i := by exact_mod_cast hi
    have hjR : (0 : ℝ) < j := by exact_mod_cast hi.trans hij
    unfold Z spernerLogRate
    rw [mul_div_cancel₀ _ hiR.ne', mul_div_cancel₀ _ hjR.ne']
    have hW : (1 : ℝ) ≤ spernerMaxCode (tournamentOfBits n ω) i := by exact_mod_cast one_le_spernerMaxCode _ _
    exact Real.log_le_log (zero_lt_one.trans_le hW)
      (by exact_mod_cast spernerMaxCode_mono_len (tournamentOfBits n ω) hij)
  have htop ω k (hk : 1 ≤ k) : Z k ω ≤ FInf ω :=
    ge_of_tendsto (logEnvelope_tendsto (tournamentOfBits n ω)) (eventually_atTop.mpr
      ⟨k, fun _ hm => spernerLogRate_le_logEnvelope (tournamentOfBits n ω) hk hm⟩)
  exact rate_endpoint_grid hk₀ hL hz Z F FInf hZ hF (fun ω => logEnvelope_monotone (tournamentOfBits n ω))
    (logEnvelope_mean_tendsto (by omega)) hZmono (fun ω _ _ hk hkl => spernerLogRate_le_logEnvelope _ hk hkl)
    htop (fun ω l k hl hk htail => spernerLogRate_ge_logEnvelope_sub _ hk (hk₀.trans hl) hL hz (hF l ω).2 htail)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
