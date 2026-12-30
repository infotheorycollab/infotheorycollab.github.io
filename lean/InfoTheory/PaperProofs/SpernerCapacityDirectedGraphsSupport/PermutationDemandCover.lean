import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConcreteStage
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverCleanup

/-! The covering bound and its two full-alphabet consequences. -/

noncomputable section

open scoped Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Loopless directed demands have no more than two incident arcs per
other vertex. -/
theorem demandIncidentDegree_le_twice {n : ℕ} (H : DiGraph (Fin n)) (v : Fin n) :
    demandIncidentDegree H v ≤ 2 * (n - 1) := by
  have hBound (P : Fin n → Prop) (hP : ¬ P v) : (Finset.univ.filter P).card ≤ n - 1 := by
    have hSub : Finset.univ.filter P ⊆ (Finset.univ.erase v) := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hP (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hSub
  have h := Nat.add_le_add (hBound (H.edge v) (H.irrefl v)) (hBound (fun u => H.edge u v) (H.irrefl v))
  unfold demandIncidentDegree
  omega

/-- The actual directed-demand cover, with an absolute additive constant,
from the published permutation local lemma. -/
theorem directedDemandCover_of_permutationLLL (hLLL : HarrisSrinivasanLLLInput.{0}) :
    ∃ C > 0, DirectedDemandCoverBound C := by
  obtain ⟨D, hD⟩ := permConcreteStage hLLL
  let R := 2 * D + 1
  let C := (R : ℝ) + 1 + 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]
    have hPow : (1 : ℝ) < 2 ^ (1 / 8 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hLog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    positivity
  · intro n T H p hn hT hp hp' hBalance d hd hDeg
    let M := 2 * (n - 1)
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hSmall (G : DiGraph (Fin n)) (hG : ∀ v, demandIncidentDegree G v ≤ D) :
        ∃ l ≤ R, ∃ ψ : Fin l → Equiv.Perm (Fin n), PermCoversDemand T G l ψ :=
      ⟨R, le_rfl, permutationCover_boundedDemandDegree T G hT hG⟩
    have step := permCover_of_degree_reduction_bounded T hp hp' D R M hSmall
      (fun d G hLarge hdM hG => hD T G hn hLarge hdM hT hp hp' hBalance hG)
    let e := min d M
    have he : 1 ≤ e := Nat.le_min.mpr ⟨hd, hM⟩
    have heM : e ≤ M := min_le_right _ _
    have heD : e ≤ d := min_le_left _ _
    have hDegE (v : Fin n) : demandIncidentDegree H v ≤ e :=
      Nat.le_min.mpr ⟨hDeg v, demandIncidentDegree_le_twice H v⟩
    obtain ⟨k, π, hCover, hCount⟩ := step.2 e H he heM hDegE
    refine ⟨k, π, hCover, hCount.trans ?_⟩
    have hp0 : 0 < p := by linarith
    have hLog : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((le_div_iff₀ hp0).mpr (by linarith))
    change Real.log (e : ℝ) / Real.log (1 / p) + C ≤ Real.log (d : ℝ) / Real.log (1 / p) + C
    have hLogED : Real.log (e : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < e by omega)) (by exact_mod_cast heD)
    exact add_le_add (div_le_div_of_nonneg_right hLogED hLog) le_rfl


/-- The covering length and both full-alphabet conclusions, with the same
absolute covering constant controlling the deterministic and random bounds. -/
theorem directedDemandCover_and_fullAlphabet_threshold (hLLL : HarrisSrinivasanLLLInput.{0}) :
    ∃ C > 0, DirectedDemandCoverBound C ∧
      (∀ᶠ n : ℕ in atTop, ∀ T : DiGraph (Fin n), IsTournament T →
        (∀ v : Fin n, ((Finset.univ.filter (T.edge v)).card : ℝ) ≤
          ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) ∧
          ((Finset.univ.filter (fun u => T.edge u v)).card : ℝ) ≤
            ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ)) →
        ∃ k : ℕ, fullAlphabetLength T = (k : ℕ∞) ∧
          (k : ℝ) ≤ log2 (n : ℝ) + (C + 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 - ε ≤ randomTournamentProb n (fun ω =>
          let L := log2 (n : ℝ)
          ∃ k : ℕ, fullAlphabetLength (tournamentOfBits n ω) = (k : ℕ∞) ∧
            L - 3 * log2 L - 4 < (k : ℝ) ∧ (k : ℝ) ≤ L + (C + 3))) := by
  obtain ⟨C, hC, hCover⟩ := directedDemandCover_of_permutationLLL hLLL
  exact ⟨C, hC, hCover, thm3_part2_balanced_length hCover,
    fun _ hε => thm3_part2_random_length hCover hε⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
