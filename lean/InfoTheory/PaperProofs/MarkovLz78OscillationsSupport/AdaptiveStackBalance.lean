import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-! Deterministic transfer from simultaneous stack errors to the adaptive
balance equation. The stack counts may depend on all the stack data. -/

noncomputable section

open Finset Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem abs_sub_sum_le_of_termwise {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (E : ℝ) (h : ∀ i, |a i - b i| ≤ E) :
    |(∑ i, a i) - ∑ i, b i| ≤ (Fintype.card ι : ℝ) * E := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, E := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- An actual finite successor sequence changes its vector of counts by
at most two in total variation norm before normalization. -/
theorem adaptive_start_mark_l1_bound {s : ℕ} (letters : ℕ → Fin s) (m : ℕ) :
    (∑ j : Fin s, |(∑ k ∈ Finset.range m, if letters k = j then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.range m, if letters (k + 1) = j then (1 : ℝ) else 0)|) ≤ 2 := by
  have hEnds (j : Fin s) :
      (∑ k ∈ Finset.range m, if letters k = j then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.range m, if letters (k + 1) = j then (1 : ℝ) else 0) =
        (if letters 0 = j then 1 else 0) - (if letters m = j then 1 else 0) := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Finset.sum_range_succ]; linarith
  simp_rw [hEnds]
  calc
    _ ≤ ∑ j : Fin s, ((if letters 0 = j then (1 : ℝ) else 0) +
        (if letters m = j then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      have h := abs_sub_le (if letters 0 = j then (1 : ℝ) else 0) 0
        (if letters m = j then (1 : ℝ) else 0)
      simpa only [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (by split_ifs <;> norm_num : 0 ≤ if letters 0 = j then (1 : ℝ) else 0),
        abs_of_nonneg (by split_ifs <;> norm_num : 0 ≤ if letters m = j then (1 : ℝ) else 0)]
        using h
    _ = 2 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      norm_num

/-- The empirical phrase-start row satisfies the balance equation up to
the boundary mismatch and the simultaneous coordinate errors at the chosen
stack counts. No independence of the selected counts is required. -/
theorem adaptive_balance_of_stack_mark_errors {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {m : ℕ} (hm : 0 < m) (count : Fin s → ℕ) (hCount : ∑ i, count i = m)
    (marks : Fin s → Fin s → ℝ) (x E : ℝ)
    (hBoundary : ∑ j, |(count j : ℝ) - ∑ i, marks i j| ≤ 2)
    (hStack : ∀ i j, |marks i j / (m : ℝ) -
      PosMarkov.scaledMark T i x ((count i : ℝ) / m) j| ≤ E) :
    PosMarkov.l1Dist (fun i => (count i : ℝ) / m) (M.balanceFixedPoint hT x) ≤
      (2 / (m : ℝ) + (s : ℝ) ^ 2 * E) / ((s : ℝ) * M.eps) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let q : Fin s → ℝ := fun i => (count i : ℝ) / m
  let r : Fin s → ℝ := fun j => (∑ i, marks i j) / m
  have hq : PosMarkov.IsProbVec q := by
    refine ⟨fun i => div_nonneg (by positivity) hmR.le, ?_⟩
    change (∑ i, (count i : ℝ) / m) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, hCount, div_self hmR.ne']
  have hQr : PosMarkov.l1Dist q r ≤ 2 / (m : ℝ) := by
    unfold PosMarkov.l1Dist
    simp only [q, r, ← sub_div, abs_div, abs_of_pos hmR, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hBoundary hmR.le
  have hRbal : PosMarkov.l1Dist r (PosMarkov.balanceMap T x q) ≤ (s : ℝ) ^ 2 * E := by
    unfold PosMarkov.l1Dist PosMarkov.balanceMap
    have hRow (j : Fin s) : |r j - ∑ i, PosMarkov.scaledMark T i x (q i) j| ≤ (s : ℝ) * E := by
      simpa only [r, q, Finset.sum_div, Fintype.card_fin] using
        abs_sub_sum_le_of_termwise (fun i => marks i j / (m : ℝ))
          (fun i => PosMarkov.scaledMark T i x (q i) j) E (fun i => hStack i j)
    calc
      _ ≤ ∑ _j : Fin s, (s : ℝ) * E := Finset.sum_le_sum fun j _ => hRow j
      _ = _ := by simp [pow_two, mul_assoc]
  have hErr := (PosMarkov.l1Dist_triangle q r (PosMarkov.balanceMap T x q)).trans
    (add_le_add hQr hRbal)
  have hDen : 0 ≤ (s : ℝ) * M.eps := mul_nonneg (by positivity) M.eps_pos.le
  exact (M.balanceFixedPoint_stability hT x hq).trans
    (div_le_div_of_nonneg_right hErr hDen)


/-- Logarithmic normalization of the depth profile at the adaptive
counts. Zero-count stacks contribute zero, so there is no logarithm
of a positive ratio to justify in that case. -/
theorem adaptive_depth_weighted_identity {s : ℕ} {m : ℕ} (hm : 0 < m)
    (count : Fin s → ℕ) (hCount : ∑ i, count i = m)
    (A : Fin s → ℝ → ℝ) (h : ℝ) :
    (∑ i, (count i : ℝ) / m * (Real.log (count i : ℝ) + h * A i (Real.log (count i : ℝ)))) =
      Real.log (m : ℝ) +
        ∑ i, (count i : ℝ) / m * (Real.log ((count i : ℝ) / m) +
          h * A i (Real.log (m : ℝ) + Real.log ((count i : ℝ) / m))) := by
  let q : Fin s → ℝ := fun i => (count i : ℝ) / m
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hMass : ∑ i, q i = 1 := by
    simp only [q]
    rw [← Finset.sum_div, ← Nat.cast_sum, hCount, div_self hmR.ne']
  have hTerm (i : Fin s) :
      q i * (Real.log (count i : ℝ) + h * A i (Real.log (count i : ℝ))) =
        q i * Real.log (m : ℝ) +
          q i * (Real.log (q i) + h * A i (Real.log (m : ℝ) + Real.log (q i))) := by
    by_cases hz : count i = 0
    · simp [q, hz]
    · have hPos : (0 : ℝ) < count i := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hLog : Real.log (m : ℝ) + Real.log (q i) = Real.log (count i : ℝ) := by
        unfold q
        rw [Real.log_div hPos.ne' hmR.ne']
        ring
      calc
        _ = q i * (Real.log (m : ℝ) + Real.log (q i) + h * A i
            (Real.log (m : ℝ) + Real.log (q i))) := by rw [hLog]
        _ = _ := by ring
  change (∑ i, q i * _) = _
  simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul]
  rfl

/-- The normalized elapsed-length estimate follows from ordinary
stack error bounds and control of the depth weights at the empirical
row. The stack counts can be chosen after the errors were bounded. -/
theorem adaptive_elapsed_error_of_stack_depth_errors {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (A : Fin s → ℝ → ℝ) {m : ℕ} (hm : 0 < m) (count : Fin s → ℕ)
    (hCount : ∑ i, count i = m) (depth : Fin s → ℝ) (E D : ℝ)
    (hStack : ∀ i, |M.entropyRate * depth i / (m : ℝ) -
        (count i : ℝ) / m * (Real.log (count i : ℝ) +
          M.entropyRate * A i (Real.log (count i : ℝ)))| ≤ E)
    (hWeight : ∀ i,
      |(count i : ℝ) / m * (Real.log ((count i : ℝ) / m) + M.entropyRate *
          A i (Real.log (m : ℝ) + Real.log ((count i : ℝ) / m))) -
        M.balanceFixedPoint hT (Real.log (m : ℝ)) i *
          (Real.log (M.balanceFixedPoint hT (Real.log (m : ℝ)) i) + M.entropyRate *
            A i (Real.log (m : ℝ) +
              Real.log (M.balanceFixedPoint hT (Real.log (m : ℝ)) i)))| ≤ D) :
    |M.entropyRate * (∑ i, depth i) / (m : ℝ) -
      (Real.log (m : ℝ) + M.profileB hT A (Real.log (m : ℝ)))| ≤ (s : ℝ) * (E + D) := by
  have hInit := abs_sub_sum_le_of_termwise _ _ E hStack
  have hLimit := abs_sub_sum_le_of_termwise _ _ D hWeight
  rw [Fintype.card_fin, ← Finset.sum_div, ← Finset.mul_sum,
    adaptive_depth_weighted_identity hm count hCount A M.entropyRate] at hInit
  rw [Fintype.card_fin, ← PosMarkov.profileB] at hLimit
  have hTri := abs_sub_le
    (M.entropyRate * (∑ i, depth i) / (m : ℝ))
    (Real.log (m : ℝ) + ∑ i, (count i : ℝ) / m * (Real.log ((count i : ℝ) / m) +
      M.entropyRate * A i (Real.log (m : ℝ) + Real.log ((count i : ℝ) / m))))
    (Real.log (m : ℝ) + M.profileB hT A (Real.log (m : ℝ)))
  have hCancel : (Real.log (m : ℝ) +
      ∑ i, (count i : ℝ) / m * (Real.log ((count i : ℝ) / m) +
        M.entropyRate * A i (Real.log (m : ℝ) + Real.log ((count i : ℝ) / m)))) -
      (Real.log (m : ℝ) + M.profileB hT A (Real.log (m : ℝ))) =
      (∑ i, (count i : ℝ) / m * (Real.log ((count i : ℝ) / m) +
        M.entropyRate * A i (Real.log (m : ℝ) + Real.log ((count i : ℝ) / m)))) -
        M.profileB hT A (Real.log (m : ℝ)) := by ring
  rw [hCancel] at hTri
  rw [mul_add]
  exact hTri.trans (add_le_add hInit hLimit)


/-- A one-stack error of order `o(k)` is uniformly `o(m)` over all
counts `k ≤ m`, including a possibly adaptive choice of count. -/
theorem uniform_stack_error_of_tendsto (err : ℕ → ℝ)
    (hErr : Tendsto (fun k : ℕ => err k / (k : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ k ≤ m, |err k| ≤ ε * (m : ℝ) := by
  intro ε hε
  have hEvent : ∀ᶠ k in atTop, |err k / (k : ℝ)| < ε := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp hErr ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEvent
  let C := ∑ k ∈ Finset.range (N + 1), |err k|
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨max (max N M) 1, fun m hm k hk => ?_⟩
  by_cases hkn : N + 1 ≤ k
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hRat := (hN k (by omega)).le
    rw [abs_div, abs_of_pos hkR] at hRat
    exact ((div_le_iff₀ hkR).mp hRat).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hε.le)
  · have hTerm : |err k| ≤ C := Finset.single_le_sum
      (fun j _ => abs_nonneg (err j)) (Finset.mem_range.mpr (by omega))
    have hMM : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
    have hBound := (div_lt_iff₀ hε).mp (hM.trans_le hMM)
    exact hTerm.trans (by linarith)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
