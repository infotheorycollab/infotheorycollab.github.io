import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStages
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The balanced-tournament consequence of the directed-demand covering estimate. -/

noncomputable section

open scoped Classical
open Filter Asymptotics InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A tournament has both directional degrees at most `p (n - 1)` at each vertex. -/
def tournamentDirectionalBound {n : ℕ} (T : DiGraph (Fin n)) (p : ℝ) : Prop :=
  ∀ v : Fin n, ((Finset.univ.filter (T.edge v)).card : ℝ) ≤ p * (n - 1 : ℝ) ∧
    ((Finset.univ.filter (fun u => T.edge u v)).card : ℝ) ≤ p * (n - 1 : ℝ)

private theorem real_log_perm_ratio {p δ L : ℝ} (hδ : 0 ≤ δ)
    (hp : p = 1 / 2 + δ) (hsmall : δ ≤ Real.log 2 / 8) (hL : 0 ≤ L)
    (hsmallL : δ * L ≤ Real.log 2 ^ 2 / 4) :
    (L + Real.log 2) / Real.log (1 / p) ≤ L / Real.log 2 + 3 := by
  let a := Real.log 2
  let b := Real.log (1 / p)
  have ha : 0 < a := Real.log_pos one_lt_two
  have hp0 : 0 < p := by linarith
  have hlog : b = a - Real.log (1 + 2 * δ) := by
    dsimp [b, a]
    rw [one_div, Real.log_inv, hp, show (1 / 2 : ℝ) + δ = (1 + 2 * δ) / 2 by ring,
      Real.log_div (by positivity) two_ne_zero]
    ring
  have hlogUpper : Real.log (1 + 2 * δ) ≤ 2 * δ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * δ by positivity)
    linarith
  have hbLower : a / 2 ≤ b := by linarith only [hlog, hlogUpper, hsmall, ha]
  have hb : 0 < b := (by positivity : 0 < a / 2).trans_le hbLower
  have hdiff : L * (a - b) ≤ b * a := by
    calc
      _ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith only [hlog, hlogUpper]) hL
      _ ≤ (a / 2) * a := by nlinarith only [hsmallL]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbLower ha.le
  have hratio : L / b - L / a ≤ 1 := by
    rw [div_sub_div _ _ hb.ne' ha.ne', div_le_one (mul_pos hb ha)]
    simpa only [mul_sub, mul_comm L b] using hdiff
  have hconstant : a / b ≤ 2 := by rw [div_le_iff₀ hb]; linarith
  change (L + a) / b ≤ L / a + 3
  rw [add_div]
  linarith only [hratio, hconstant]

private theorem completeBidirected_incidentDegree {n : ℕ} (v : Fin n) :
    demandIncidentDegree (completeBidirected n) v = 2 * (n - 1) := by
  have hRight : Finset.univ.filter (fun u : Fin n => (completeBidirected n).edge u v) = Finset.univ.erase v := by
    ext u
    rw [Finset.mem_filter, Finset.mem_erase]
    simp [completeBidirected]
  have hLeft : Finset.univ.filter ((completeBidirected n).edge v) = Finset.univ.erase v := by
    ext u
    rw [Finset.mem_filter, Finset.mem_erase]
    simp [completeBidirected, ne_comm]
  unfold demandIncidentDegree
  rw [hLeft, hRight, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, two_mul]

/-- The directed-demand bound implies the printed `log₂ n + O(1)` deterministic
upper bound for every sufficiently large balanced tournament. -/
theorem balanced_fullAlphabet_upper_of_cover {C : ℝ}
    (hCover : ∀ (n : ℕ) (T H : DiGraph (Fin n)) (p : ℝ), 2 ≤ n → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      ∀ d : ℕ, 1 ≤ d → (∀ v, demandIncidentDegree H v ≤ d) →
        ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm (Fin n), PermCoversDemand T H k π ∧
          (k : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C) :
    ∀ᶠ n : ℕ in atTop, ∀ T : DiGraph (Fin n), IsTournament T →
      tournamentDirectionalBound T (1 / 2 + (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - 1)) →
        ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm (Fin n), PermCoversDemand T (completeBidirected n) k π ∧
          (k : ℝ) ≤ log2 (n : ℝ) + (C + 3) := by
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos one_lt_two
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).tendsto_div_nhds_zero
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogScale : Tendsto (fun n : ℕ => 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hlog.comp hN).const_mul (2 : ℝ)
  have hScale : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hN).const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hLogScale.eventually (Iic_mem_nhds (show 0 < a ^ 2 / 4 by positivity)),
    hScale.eventually (Iic_mem_nhds (show 0 < a / 8 by positivity))] with n hn hLogSmall hSmall T hT hdeg
  let δ := (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - 1)
  let p := 1 / 2 + δ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc
      δ ≤ (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) := by ring
      _ = _ := by
        rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (2 / 3 - 1 : ℝ) by
          rw [Real.rpow_sub hn0, Real.rpow_one]]
        norm_num
  have hδSmall : δ ≤ a / 8 := hδ.trans hSmall
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hδLog : δ * Real.log (n : ℝ) ≤ a ^ 2 / 4 := by
    apply (mul_le_mul_of_nonneg_right hδ hL0).trans
    simpa only [Real.rpow_neg hn0.le, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm] using hLogSmall
  have hp1 : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 3 / 4 := by dsimp [p, a] at *; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let d := 2 * (n - 1)
  have hd : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨k, π, hπ, hk⟩ := hCover n T (completeBidirected n) p hn hT hp1 hp2 hdeg d hd
    (fun v => by rw [completeBidirected_incidentDegree])
  refine ⟨k, π, hπ, ?_⟩
  have hD : (d : ℝ) ≤ 2 * (n : ℝ) := by dsimp [d]; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le n 1)
  have hD0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlogD := Real.log_le_log hD0 hD
  rw [Real.log_mul (by norm_num) hn0.ne'] at hlogD
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hL : Real.log (d : ℝ) ≤ Real.log (n : ℝ) + a := by linarith
  have hcost := (div_le_div_of_nonneg_right hL hlogp.le).trans
    (real_log_perm_ratio hδ0 rfl hδSmall hL0 hδLog)
  change (k : ℝ) ≤ Real.log (n : ℝ) / a + (C + 3)
  linarith only [hcost, hk]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
