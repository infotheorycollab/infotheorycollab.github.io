import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A deterministic finite difference bound used to couple fixed and
Poisson counts. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem abs_increment_range (D : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hStep : ∀ n, |D (n + 1) - D n| ≤ L * Real.log ((n : ℝ) + 2))
    (m k : ℕ) : |D (m + k) - D m| ≤
      (L * (k : ℝ)) * Real.log ((m : ℝ) + (m + k : ℕ) + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x : ℝ := (m : ℝ) + (m + k + 1 : ℕ) + 2
    have hArg : (m + k : ℕ) + (2 : ℝ) ≤ x := by
      dsimp [x]
      push_cast
      linarith
    have hArg' : (m : ℝ) + (m + k : ℕ) + 2 ≤ x := by
      dsimp [x]
      push_cast
      linarith
    have h1 : L * Real.log ((m + k : ℕ) + (2 : ℝ)) ≤ L * Real.log x :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hArg) hL
    have h2 : L * (k : ℝ) * Real.log ((m : ℝ) + (m + k : ℕ) + 2) ≤
        L * (k : ℝ) * Real.log x :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hArg') (by positivity)
    change |D (m + k + 1) - D m| ≤ L * (↑(k + 1) : ℝ) * Real.log x
    calc
      _ = |(D (m + k + 1) - D (m + k)) + (D (m + k) - D m)| := by
        congr 1
        ring
      _ ≤ |D (m + k + 1) - D (m + k)| + |D (m + k) - D m| := abs_add_le _ _
      _ ≤ L * Real.log x + L * (k : ℝ) * Real.log x :=
        add_le_add ((hStep (m + k)).trans h1) (ih.trans h2)
      _ = _ := by push_cast; ring

/-- A logarithmic one-step bound gives the needed deterministic modulus
at both sides of the Poisson count. -/
theorem abs_difference_of_log_increments (D : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hStep : ∀ n, |D (n + 1) - D n| ≤ L * Real.log ((n : ℝ) + 2)) (m n : ℕ) :
    |D n - D m| ≤ L * |(n : ℝ) - (m : ℝ)| * Real.log ((m : ℝ) + (n : ℝ) + 2) := by
  by_cases h : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))] using
      abs_increment_range D hL hStep m k
  · have hn : n ≤ m := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [abs_sub_comm (D n), abs_sub_comm (n : ℝ), add_comm ((n + k : ℕ) : ℝ)]
    simpa only [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))] using
      abs_increment_range D hL hStep n k

/-- A bounded natural-valued score is the sum of its strict tail indicators. -/
theorem finite_nat_mean_eq_tail_sum {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (D : Ω → ℕ) (B : ℕ) (hD : ∀ w, D w ≤ B) :
    (∑ w, P w * (D w : ℝ)) = ∑ r ∈ Finset.range B, ∑ w, if r < D w then P w else 0 := by
  have hCount (w : Ω) : (∑ r ∈ Finset.range B, if r < D w then (1 : ℝ) else 0) = (D w : ℝ) := by
    rw [← Finset.sum_filter]
    have hFilter : (Finset.range B).filter (fun r => r < D w) = Finset.range (D w) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hr => ⟨hr.trans_le (hD w), hr⟩⟩
    simp [hFilter]
  simp_rw [← hCount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

/-- A geometric depth tail above a cutoff adds at most the associated
geometric remainder to the cutoff. -/
theorem finite_nat_mean_le_of_geometric_tail {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP : ∀ w, 0 ≤ P w) (hMass : ∑ w, P w = 1) (D : Ω → ℕ) (B T : ℕ)
    (hD : ∀ w, D w ≤ B) (hT : T ≤ B) {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hTail : ∀ r, T ≤ r → (∑ w, if r < D w then P w else 0) ≤ C * q ^ r) :
    (∑ w, P w * (D w : ℝ)) ≤ (T : ℝ) + C * q ^ T / (1 - q) := by
  let F (r : ℕ) := ∑ w, if r < D w then P w else 0
  rw [finite_nat_mean_eq_tail_sum P D B hD]
  change ∑ r ∈ Finset.range B, F r ≤ _
  rw [← Nat.add_sub_of_le hT, Finset.sum_range_add]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ Finset.range T, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← hMass]
        exact Finset.sum_le_sum fun w _ => by split_ifs <;> simp [hP w]
      _ = _ := by simp
  · calc
      _ ≤ ∑ r ∈ Finset.range (B - T), C * q ^ (T + r) :=
        Finset.sum_le_sum fun r _ => hTail _ (Nat.le_add_right _ _)
      _ = (C * q ^ T) * ∑ r ∈ Finset.range (B - T), q ^ r := by
        simp_rw [pow_add, mul_assoc, Finset.mul_sum]
      _ ≤ (C * q ^ T) * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg hq0 T))
        rw [one_div, ← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _
          (fun r _ => pow_nonneg hq0 r)
      _ = _ := by ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
