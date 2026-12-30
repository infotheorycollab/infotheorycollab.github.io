import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SmallLengthRateDrops
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTailFromDrops

/-! The deterministic logarithmic drop bounds for fixed lengths in Theorem 5. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

theorem codebookVertexFrequency_nonneg {V : Type*} {k : ℕ}
    (C : Finset (Fin k → V)) (v : V) : 0 ≤ codebookVertexFrequency C v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)

/-- The uniform transitive-slice lower bound after deletion controls the expected
logarithmic correction in the mask entropy bound. -/
theorem fixedLength_drop_from_slice {V : Type*} [Fintype V] (D : DiGraph V) (v : V)
    [Nonempty {u : V // u ≠ v}] {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin k → V))
    (hC : IsSpernerCode D k C) (hCne : C.Nonempty) (hCmax : C.card = spernerMaxCode D k)
    {t : ℝ} (ht : 0 < t) (hLower : ∀ r : ℕ, (t / 2) ^ r / t ≤ spernerMaxCode (deleteVertex D v) r) :
    let p := codebookVertexFrequency C v
    let Δ := spernerLogRate D k - spernerLogRate (deleteVertex D v) k
    0 ≤ Δ ∧ Δ ≤ binaryEntropyNat p ∧ Δ ≤ binaryEntropyNat p - p * Real.log (t / 2) + Real.log t / k := by
  intro p Δ
  let mask (x : Fin k → V) := Finset.univ.filter (fun i : Fin k => x i = v)
  let c (S : Finset (Fin k)) := (C.filter (fun x => mask x = S)).card
  let q (S : Finset (Fin k)) := (c S : ℝ) / C.card
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hq (S) : 0 ≤ q S := div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hq1 : ∑ S, q S = 1 := by
    have hc : ∑ S, c S = C.card :=
      (Finset.card_eq_sum_card_fiberwise (f := mask) (s := C) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
    simp only [q, ← Finset.sum_div, ← Nat.cast_sum, hc, div_self hCpos.ne']
  have hp : p = (∑ S, q S * (S.card : ℝ)) / (k : ℝ) :=
    codebookVertexFrequency_eq_mask hk C hCne v
  have hmoment : ∑ S, q S * (S.card : ℝ) = (k : ℝ) * p := by
    rw [hp, mul_div_cancel₀ _ hkpos.ne']
  have hcomp (S : Finset (Fin k)) : (S.card : ℝ) * Real.log (t / 2) - Real.log t ≤
      Real.log (spernerMaxCode (deleteVertex D v) S.card : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (t / 2) ^ S.card / t) (hLower S.card)
    rwa [Real.log_div (by positivity) ht.ne', Real.log_pow] at h
  have hsum : (k : ℝ) * p * Real.log (t / 2) - Real.log t ≤
      ∑ S, q S * Real.log (spernerMaxCode (deleteVertex D v) S.card : ℝ) := by
    rw [← hmoment, Finset.sum_mul, ← one_mul (Real.log t), ← hq1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun S _ => by
      rw [mul_assoc, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hcomp S) (hq S)
  have h := zk_occurrence_mask_bound D v hk C hC hCne hCmax
  change 0 ≤ Δ ∧ Δ ≤ binaryEntropyNat ((∑ S, q S * (S.card : ℝ)) / (k : ℝ)) ∧
    Δ ≤ binaryEntropyNat ((∑ S, q S * (S.card : ℝ)) / (k : ℝ)) -
      (∑ S, q S * Real.log (spernerMaxCode (deleteVertex D v) S.card : ℝ)) / k at h
  rw [← hp] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hlo := div_le_div_of_nonneg_right hsum hkpos.le
  rw [sub_div, mul_comm (k : ℝ) p, mul_assoc, mul_comm (k : ℝ) (Real.log (t / 2)),
    ← mul_assoc, mul_div_cancel_right₀ _ hkpos.ne'] at hlo
  linarith

/-- The finite maximum for a positive blocklength is attained by a nonempty codebook. -/
theorem exists_positiveLength_optimalCode {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : Finset (Fin k → V), IsSpernerCode D k C ∧ C.Nonempty ∧ C.card = spernerMaxCode D k := by
  have hkne : k ≠ 0 := by omega
  have hW := one_le_spernerMaxCode D k
  obtain ⟨C, _, hCe⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin k → V)))
    ⟨∅, Finset.mem_univ _⟩ (fun C => if IsSpernerCode D k C then C.card else 0)
  have hCmax : spernerMaxCode D k = if IsSpernerCode D k C then C.card else 0 := by
    rwa [spernerMaxCode, if_neg hkne]
  have hC : IsSpernerCode D k C := by
    by_contra h
    rw [hCmax, if_neg h] at hW
    omega
  rw [if_pos hC] at hCmax
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨C, hC, hCne, hCmax.symm⟩

/-- Frequencies in an optimal codebook give the maximum-drop and total square-drop
bounds for the finite-length rate at `s = min(k, √t)` (and every smaller `s`). -/
theorem fixedLength_rate_drops {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V)
    (hne : ∀ v : V, Nonempty {u : V // u ≠ v}) {k : ℕ} (hk : 1 ≤ k)
    {t s : ℝ} (ht : 1 < t) (htLarge : 6 * (1 + Real.log 2) ≤ Real.log t)
    (hs : 0 < s) (hsk : s ≤ k) (hst : s ≤ Real.sqrt t) (hsLarge : 3 / s ≤ Real.exp (-1))
    (hLower : ∀ v : V, ∀ r : ℕ, (t / 2) ^ r / t ≤ spernerMaxCode (deleteVertex D v) r) :
    let Δ (v : V) := spernerLogRate D k - spernerLogRate (deleteVertex D v) k
    (∀ v, 0 ≤ Δ v ∧ Δ v ≤ (3 / s) * (1 - Real.log (3 / s))) ∧
      ∑ v, (Δ v) ^ 2 ≤ (3 / s) * (1 - Real.log (3 / s)) ^ 2 := by
  intro Δ
  letI (v : V) : Nonempty {u : V // u ≠ v} := hne v
  obtain ⟨C, hC, hCne, hCmax⟩ := exists_positiveLength_optimalCode D hk
  let p (v : V) := codebookVertexFrequency C v
  have hp0 (v : V) : 0 ≤ p v := codebookVertexFrequency_nonneg C v
  have hpSum : ∑ v, p v = 1 := sum_codebookVertexFrequency hk C hCne
  have hdrop (v : V) := fixedLength_drop_from_slice D v hk C hC hCne hCmax
    (zero_lt_one.trans ht) (hLower v)
  have hcap (v : V) : p v ≤ 3 / s := by
    have hp1 : p v ≤ 1 := hpSum ▸ Finset.single_le_sum (fun u _ => hp0 u) (Finset.mem_univ v)
    exact rate_frequency_cap hs hsk ht hst htLarge hp1 (hdrop v).1 (hdrop v).2.2
  have h := rate_drop_bounds_of_frequency_cap p Δ (by positivity) hsLarge
    (fun v => ⟨hp0 v, hcap v⟩) hpSum (fun v => ⟨(hdrop v).1, (hdrop v).2.1⟩)
  exact ⟨fun v => ⟨(hdrop v).1, h.1 v⟩, h.2⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
