import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetBalancedUpper

/-! A rational balance bound that can be computed from the tournament. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def directionalDegree {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge] (v : Fin n) : ℕ :=
  max (Finset.univ.filter (T.edge v)).card (Finset.univ.filter (fun u => T.edge u v)).card

/-- Use the larger of one half and the observed maximum directional degree
divided by `n - 1`. -/
def rationalTournamentBalance {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge] : ℚ :=
  max (1 / 2) (((Finset.univ.sup (directionalDegree T) : ℕ) : ℚ) / ((n : ℚ) - 1))

theorem rationalTournamentBalance_spec {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge]
    (hn : 2 ≤ n) {p : ℝ} (hp : 1 / 2 ≤ p) (hBalance : tournamentDirectionalBound T p) :
    let r := (rationalTournamentBalance T : ℝ)
    1 / 2 ≤ r ∧ r ≤ p ∧ tournamentDirectionalBound T r := by
  let M := Finset.univ.sup (directionalDegree T)
  let q : ℚ := (M : ℚ) / ((n : ℚ) - 1)
  let r := (rationalTournamentBalance T : ℝ)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hMle (v : Fin n) : (directionalDegree T v : ℝ) ≤ p * ((n : ℝ) - 1) := by
    unfold directionalDegree
    rw [Nat.cast_max]
    have hOut := (hBalance v).1
    have hIn := (hBalance v).2
    rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin n)) (T.edge v)
      (fun u => Classical.propDecidable (T.edge v u))] at hOut
    rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin n)) (fun u => T.edge u v)
      (fun u => Classical.propDecidable (T.edge u v))] at hIn
    exact max_le hOut hIn
  have hnFin : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ hnFin (directionalDegree T)
  have hMbound : (M : ℝ) ≤ p * ((n : ℝ) - 1) := by dsimp only [M]; rw [hv]; exact hMle v
  have hq : (q : ℝ) = (M : ℝ) / ((n : ℝ) - 1) := by simp [q]
  have hqp : (q : ℝ) ≤ p := by rw [hq, div_le_iff₀ hn1]; exact hMbound
  have hHalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num [Rat.cast_div]
  have hr : r = max (1 / 2 : ℝ) (q : ℝ) := by
    rcases le_total (1 / 2 : ℚ) q with h | h
    · have hR : (1 / 2 : ℝ) ≤ (q : ℝ) := hHalf ▸ Rat.cast_le.mpr h
      rw [max_eq_right hR]
      change ((max (1 / 2 : ℚ) q : ℚ) : ℝ) = (q : ℝ)
      rw [max_eq_right h]
    · have hR : (q : ℝ) ≤ (1 / 2 : ℝ) := hHalf ▸ Rat.cast_le.mpr h
      rw [max_eq_left hR]
      change ((max (1 / 2 : ℚ) q : ℚ) : ℝ) = (1 / 2 : ℝ)
      rw [max_eq_left h]
      exact hHalf
  change 1 / 2 ≤ r ∧ r ≤ p ∧ tournamentDirectionalBound T r
  refine ⟨by rw [hr]; exact le_max_left _ _, by rw [hr]; exact max_le hp hqp, ?_⟩
  intro u
  have hu : directionalDegree T u ≤ M := Finset.le_sup (f := directionalDegree T) (Finset.mem_univ u)
  have hD : (directionalDegree T u : ℝ) ≤ r * ((n : ℝ) - 1) := by
    have hM' : (M : ℝ) ≤ r * ((n : ℝ) - 1) := by
      apply (div_le_iff₀ hn1).mp
      rw [← hq, hr]
      exact le_max_right _ _
    exact (by exact_mod_cast hu : (directionalDegree T u : ℝ) ≤ M).trans hM'
  unfold directionalDegree at hD
  rw [Nat.cast_max] at hD
  constructor
  · rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin n)) (T.edge u)
      (fun v => Classical.propDecidable (T.edge u v))]
    exact (le_max_left _ _).trans hD
  · rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin n)) (fun v => T.edge v u)
      (fun v => Classical.propDecidable (T.edge v u))]
    exact (le_max_right _ _).trans hD

/-- The rational balance can be computed with a numerator and denominator
at most twice the number of vertices. -/
theorem rationalTournamentBalance_small_fraction {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge]
    (hn : 2 ≤ n) :
    ∃ a b : ℕ, 0 < b ∧ a ≤ 2 * n ∧ b ≤ 2 * n ∧ rationalTournamentBalance T = (a : ℚ) / (b : ℚ) := by
  let M := Finset.univ.sup (directionalDegree T)
  let q : ℚ := (M : ℚ) / ((n : ℚ) - 1)
  change ∃ a b : ℕ, 0 < b ∧ a ≤ 2 * n ∧ b ≤ 2 * n ∧ max (1 / 2 : ℚ) q = (a : ℚ) / (b : ℚ)
  rcases le_total q (1 / 2 : ℚ) with h | h
  · exact ⟨1, 2, by omega, by omega, by omega, max_eq_left h⟩
  · have hM : M ≤ n := by
      apply Finset.sup_le
      intro v _
      unfold directionalDegree
      exact max_le ((Finset.card_filter_le _ _).trans_eq (by simp)) ((Finset.card_filter_le _ _).trans_eq (by simp))
    refine ⟨M, n - 1, by omega, by omega, by omega, ?_⟩
    rw [max_eq_right h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
