import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTournamentGrid

/-! Combining the finite cutoff and the endpoint grid in the all-length rate theorem. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Sum the finite-length failure bounds and the common endpoint bound, obtaining
simultaneous concentration at every positive integer blocklength. -/
theorem thm5_all_lengths_of_cutoff {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K)
    {z ε p : ℝ} (hz : 0 < z) (err : ℕ → ℝ)
    (hSmall : ∀ k : ℕ, 1 ≤ k → k < K →
      randomTournamentProb n (fun ω => |spernerLogRate (tournamentOfBits n ω) k -
        randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| > z) ≤ err k)
    (hLargeRate : ∀ k : ℕ, K ≤ k →
      randomTournamentProb n (fun ω => |spernerLogRate (tournamentOfBits n ω) k -
        randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| > z) ≤ p)
    (hLargeEnv : ∀ l : ℕ, K ≤ l →
      randomTournamentProb n (fun ω => |Real.log (spernerEnvelope (tournamentOfBits n ω) l) -
        randomTournamentExpect n (fun η => Real.log (spernerEnvelope (tournamentOfBits n η) l))| > z) ≤ p)
    (hInfiniteEnv : randomTournamentProb n (fun ω => |Real.log (expSpernerCapacity (tournamentOfBits n ω)) -
        randomTournamentExpect n (fun η => Real.log (expSpernerCapacity (tournamentOfBits n η)))| > z) ≤ p)
    (hErr₀ : 0 ≤ err 0)
    (hε : (∑ k : Fin K, err k) +
      (↑(⌊Real.log (n : ℝ) / z⌋₊ + 1) *
        (2 + 2 * ↑(⌊(Real.log (n : ℝ) / z) ^ 2⌋₊ + 1) * ↑(⌊Real.log (n : ℝ) / z⌋₊ + 1))) * p ≤ ε) :
    randomTournamentProb n (fun ω => ∀ k : ℕ, 1 ≤ k →
      |spernerLogRate (tournamentOfBits n ω) k -
        randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| ≤ 3 * z) ≥ 1 - ε := by
  let L := Real.log (n : ℝ)
  let I := Fin (⌊L / z⌋₊ + 1) ×
    (Bool ⊕ ((Fin (⌊(L / z) ^ 2⌋₊ + 1) × Fin (⌊L / z⌋₊ + 1)) × Bool))
  obtain ⟨tests, htype, hcover⟩ := thm5_tournament_endpoint_tests hn (by omega : 1 ≤ K) hz
  let Z (k : ℕ) (ω : TournamentBits n) := spernerLogRate (tournamentOfBits n ω) k
  let bad : Fin K ⊕ I → TournamentBits n → Prop := fun j ω => match j with
    | Sum.inl k => k.1 ≠ 0 ∧ |Z k ω - randomTournamentExpect n (Z k)| > z
    | Sum.inr j => |tests j ω - randomTournamentExpect n (tests j)| > z
  apply thm5_all_length_discretization_union hz bad
  · intro ω hω k hk
    by_cases hLarge : K ≤ k
    · exact hcover ω (fun j => le_of_not_gt (hω (Sum.inr j))) k hLarge
    · let i : Fin K := ⟨k, lt_of_not_ge hLarge⟩
      have hNZ : i.1 ≠ 0 := by change k ≠ 0; omega
      have h := le_of_not_gt (fun hgt : z < |Z k ω - randomTournamentExpect n (Z k)| =>
        hω (Sum.inl i) ⟨hNZ, hgt⟩)
      exact h.trans (by linarith)
  · rw [Fintype.sum_sum_type]
    refine le_trans (add_le_add ?_ ?_) hε
    · apply Finset.sum_le_sum
      intro k _
      by_cases hk : k.1 = 0
      · have h0 : randomTournamentProb n (bad (Sum.inl k)) = 0 := by
          unfold randomTournamentProb bad
          simp [hk]
        rw [h0, hk]
        exact hErr₀
      · change randomTournamentProb n (fun ω => k.1 ≠ 0 ∧ |Z k ω - randomTournamentExpect n (Z k)| > z) ≤ err k
        rw [show (fun ω => k.1 ≠ 0 ∧ |Z k ω - randomTournamentExpect n (Z k)| > z) =
            (fun ω => |Z k ω - randomTournamentExpect n (Z k)| > z) from
          funext fun _ => propext ⟨And.right, fun h => ⟨hk, h⟩⟩]
        exact hSmall k (by omega) k.isLt
    · have hterm (i : I) : randomTournamentProb n (bad (Sum.inr i)) ≤ p := by
        change randomTournamentProb n (fun ω => |tests i ω - randomTournamentExpect n (tests i)| > z) ≤ p
        rcases htype i with ⟨k, hk, htest⟩ | ⟨l, hl, htest⟩ | htest
        · rw [htest]; exact hLargeRate k hk
        · rw [htest]; exact hLargeEnv l hl
        · rw [htest]; exact hInfiniteEnv
      calc
        _ ≤ ∑ _i : I, p := Finset.sum_le_sum (fun i _ => hterm i)
        _ = _ := by
          simp only [I, L, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
          ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
