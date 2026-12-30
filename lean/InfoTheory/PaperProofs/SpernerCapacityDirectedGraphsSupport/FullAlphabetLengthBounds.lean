import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetBalancedUpper
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetDirectionalBalance
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetLowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Consequences of the covering estimate for the full-alphabet length. -/

noncomputable section

open scoped BigOperators Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem fullAlphabetLength_le_of_cover {n k : ℕ} (hn : 2 ≤ n)
    (T : DiGraph (Fin n)) (π : Fin k → Equiv.Perm (Fin n))
    (hπ : PermCoversDemand T (completeBidirected n) k π) : fullAlphabetLength T ≤ (k : ℕ∞) := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; simp [u, v] at this
  obtain ⟨i, _⟩ := hπ u v huv
  obtain ⟨C, hC, hc⟩ := (fullAlphabet_iff_permCover T).mpr ⟨π, hπ⟩
  have hmax : injectiveSpernerMax T k = n := by
    apply le_antisymm
    · apply Finset.sup_le
      intro S _
      split_ifs with hS
      · have hinj := Finset.card_le_card_of_injOn (s := S) (t := Finset.univ)
          (fun w => w i) (fun _ _ => Finset.mem_univ _) (fun x hx y hy h => hS.2 i x hx y hy h)
        simpa using hinj
      · exact Nat.zero_le n
    · unfold injectiveSpernerMax
      have h := Finset.le_sup (f := fun C : Finset (Fin k → Fin n) =>
        if IsInjectiveSpernerCode T k C then C.card else 0) (Finset.mem_univ C)
      simpa only [hC, ite_true, hc] using h
  have hk : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)
  exact sInf_le ⟨k, hk, rfl, by simpa only [Fintype.card_fin] using hmax⟩

/-- The universal covering conclusion used to derive the full-alphabet
upper bounds in the second part of Theorem 3. -/
def DirectedDemandCoverBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (T H : DiGraph (Fin n)) (p : ℝ), 2 ≤ n → IsTournament T →
    1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
    ∀ d : ℕ, 1 ≤ d → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm (Fin n), PermCoversDemand T H k π ∧
        (k : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C

/-- The deterministic upper bound at the exact printed in-degree and
out-degree threshold. -/
theorem thm3_part2_balanced_length {C : ℝ} (hCover : DirectedDemandCoverBound C) :
    ∀ᶠ n : ℕ in atTop, ∀ T : DiGraph (Fin n), IsTournament T →
      (∀ v : Fin n, ((Finset.univ.filter (T.edge v)).card : ℝ) ≤
          ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) ∧
        ((Finset.univ.filter (fun u => T.edge u v)).card : ℝ) ≤
          ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ)) →
      ∃ k : ℕ, fullAlphabetLength T = (k : ℕ∞) ∧ (k : ℝ) ≤ log2 (n : ℝ) + (C + 3) := by
  filter_upwards [balanced_fullAlphabet_upper_of_cover hCover, eventually_ge_atTop (2 : ℕ)]
    with n h hn T hT hD
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hscale : (1 / 2 + (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1) =
      ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) := by
    field_simp [hn0] <;> ring
  have hD' : tournamentDirectionalBound T (1 / 2 + (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - 1)) := by
    intro v
    rw [hscale]
    exact hD v
  obtain ⟨k, π, hπ, hk⟩ := h T hT hD'
  have hlen := fullAlphabetLength_le_of_cover hn T π hπ
  have hfinite : fullAlphabetLength T ≠ ⊤ := ne_top_of_le_ne_top (by simp) hlen
  refine ⟨(fullAlphabetLength T).toNat, (ENat.natCast_toNat hfinite).symm, ?_⟩
  have hnat := ENat.toNat_le_of_le_natCast hlen
  exact (by exact_mod_cast hnat : ((fullAlphabetLength T).toNat : ℝ) ≤ k).trans hk

private theorem degree_failure_tendsto_zero :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) *
      Real.exp (-(2 * (n : ℝ) ^ (4 / 3 : ℝ) / ((n : ℝ) - 1)))) atTop (nhds 0) := by
  let a (n : ℕ) := (n : ℝ) ^ (1 / 3 : ℝ)
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hmajor : Tendsto (fun n : ℕ => 2 * (a n ^ (3 : ℝ) * Real.exp (-(2 : ℝ) * a n))) atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) 2 (by norm_num)).comp ha
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (2 : ℝ)
  apply squeeze_zero' (Eventually.of_forall (by intro n; positivity)) _ hmajor
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hA : a n ^ (3 : ℝ) = n := by
    dsimp [a]
    rw [← Real.rpow_mul hn0.le]
    norm_num
  have hA' : (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) * a n := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  rw [hA, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [hA']
  have h : 2 * a n ≤ 2 * ((n : ℝ) * a n) / ((n : ℝ) - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mpr
    nlinarith [show 0 ≤ a n by positivity]
  linarith

private theorem tournament_prob_complement {n : ℕ} (P : TournamentBits n → Prop) :
    randomTournamentProb n P + randomTournamentProb n (fun ω => ¬ P ω) = 1 := by
  have hc := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ P
    (fun ω => Classical.propDecidable (P ω)) (fun ω => Classical.propDecidable (¬ P ω))
  unfold randomTournamentProb
  rw [← add_div, ← Nat.cast_add, hc, Finset.card_univ, div_self (by positivity)]

/-- The high-probability lower and upper bounds of Theorem 3(2) follow from
the general directed-demand covering conclusion. -/
theorem thm3_part2_random_length {C ε : ℝ} (hCover : DirectedDemandCoverBound C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ randomTournamentProb n (fun ω =>
        let L := log2 (n : ℝ)
        ∃ k : ℕ, fullAlphabetLength (tournamentOfBits n ω) = (k : ℕ∞) ∧
          L - 3 * log2 L - 4 < (k : ℝ) ∧ (k : ℝ) ≤ L + (C + 3)) := by
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [thm3_part2_balanced_length hCover, thm3_part2_random_lower_real,
    eventually_ge_atTop (2 : ℕ),
    degree_failure_tendsto_zero.eventually_le_const (show 0 < ε / 2 by positivity),
    hexp.eventually_le_const (show 0 < ε / 2 by positivity)] with n hUpper hLower hn hbad he
  let L := log2 (n : ℝ)
  let P (ω : TournamentBits n) := ∀ k : ℕ, fullAlphabetLength (tournamentOfBits n ω) = (k : ℕ∞) →
    L - 3 * log2 L - 4 < (k : ℝ)
  let B (ω : TournamentBits n) := ∃ (v : Fin n) (b : Bool),
    ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) <
      ((Finset.univ.filter (fun u : Fin n => if b then
        (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v)).card : ℝ)
  let Good (ω : TournamentBits n) :=
    ∃ k : ℕ, fullAlphabetLength (tournamentOfBits n ω) = (k : ℕ∞) ∧
      L - 3 * log2 L - 4 < (k : ℝ) ∧ (k : ℝ) ≤ L + (C + 3)
  have hBP : randomTournamentProb n B ≤ ε / 2 :=
    (tournament_unbalanced_prob_le hn).trans hbad
  have hPP : randomTournamentProb n (fun ω => ¬ P ω) ≤ ε / 2 := by
    have h := tournament_prob_complement P
    change 1 - Real.exp (-(n : ℝ)) ≤ randomTournamentProb n P at hLower
    change Real.exp (-(n : ℝ)) ≤ ε / 2 at he
    linarith only [h, hLower, he]
  have hgood (ω : TournamentBits n) (hP : P ω) (hB : ¬ B ω) : Good ω := by
    have hd v b : ((Finset.univ.filter (fun u : Fin n => if (b : Bool) then
        (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v)).card : ℝ) ≤
          ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) :=
      le_of_not_gt (fun h => hB ⟨v, b, h⟩)
    obtain ⟨k, hk, hle⟩ := hUpper _ (isTournament_tournamentOfBits n ω) (fun v =>
      ⟨by simpa using hd v true, by simpa using hd v false⟩)
    exact ⟨k, hk, hP k hk, hle⟩
  have hUnion : randomTournamentProb n (fun ω => ¬ Good ω) ≤
      randomTournamentProb n B + randomTournamentProb n (fun ω => ¬ P ω) := by
    have h := probability_le_sum_of_cover (Finset.univ : Finset Bool) (fun ω => ¬ Good ω)
      (fun b ω => if b then B ω else ¬ P ω) (by
        intro ω hω
        by_cases hP : P ω
        · have hB : B ω := by by_contra hh; exact hω (hgood ω hP hh)
          exact ⟨true, Finset.mem_univ _, by simpa using hB⟩
        · exact ⟨false, Finset.mem_univ _, by simpa using hP⟩)
    simpa only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_comm] using h
  have hcomp := tournament_prob_complement Good
  change 1 - ε ≤ randomTournamentProb n Good
  linarith only [hcomp, hUnion, hBP, hPP]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
