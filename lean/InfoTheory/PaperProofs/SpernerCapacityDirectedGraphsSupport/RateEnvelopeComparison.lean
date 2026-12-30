import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SpernerCodeProduct

/-! Deterministic envelope comparisons in the large-length part of Theorem 5. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

private theorem spernerMaxCode_repeated {V : Type*} [Fintype V] (D : DiGraph V) (a b : ℕ) :
    spernerMaxCode D a ^ b ≤ spernerMaxCode D (a * b) := by
  induction b with
  | zero => simp [spernerMaxCode]
  | succ b ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right (spernerMaxCode D a) ih).trans (spernerMaxCode_supermult D (a * b) a)

/-- Repeating then padding a fixed code loses at most the unfilled fraction of its rate. -/
theorem spernerLogRate_repetition_lower {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V)
    {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (1 - (i : ℝ) / (k : ℝ)) * spernerLogRate D i ≤ spernerLogRate D k := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hW1 : (1 : ℝ) ≤ spernerMaxCode D i := by exact_mod_cast one_le_spernerMaxCode D i
  have hWr : (spernerMaxCode D i : ℝ) ^ (k / i) ≤ (spernerMaxCode D k : ℝ) := by
    have hab : i * (k / i) ≤ k := Nat.mul_div_le _ _
    exact_mod_cast (spernerMaxCode_repeated D i (k / i)).trans (spernerMaxCode_mono_len D hab)
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans_le hW1) _) hWr
  rw [Real.log_pow] at hlog
  have hRem : (↑(k % i) : ℝ) ≤ i := by exact_mod_cast (Nat.mod_lt k hi).le
  have hDivEq : (i : ℝ) * (↑(k / i) : ℝ) + (↑(k % i) : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.div_add_mod k i
  have hcoef : 1 - (i : ℝ) / (k : ℝ) ≤ ((i : ℝ) * (↑(k / i) : ℝ)) / (k : ℝ) := by
    rw [← div_self hkR.ne', ← sub_div, div_le_div_iff_of_pos_right hkR]
    linarith
  have hRateNonneg : 0 ≤ spernerLogRate D i := div_nonneg (Real.log_nonneg hW1) hiR.le
  calc
    _ ≤ (((i : ℝ) * (↑(k / i) : ℝ)) / (k : ℝ)) * spernerLogRate D i :=
      mul_le_mul_of_nonneg_right hcoef hRateNonneg
    _ = ((↑(k / i) : ℝ) * Real.log (spernerMaxCode D i : ℝ)) / (k : ℝ) := by
      unfold spernerLogRate
      field_simp [hiR.ne', hkR.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hlog hkR.le

/-- The logarithm of a finite nonempty envelope is a rate at an attaining blocklength. -/
theorem exists_spernerEnvelope_log_eq_rate {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) {l : ℕ} (hl : 1 ≤ l) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ l ∧ Real.log (spernerEnvelope D l) = spernerLogRate D i := by
  have hne : (Finset.Icc 1 l).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne
    (fun i => (spernerMaxCode D i : ℝ) ^ ((1 : ℝ) / (i : ℝ)))
  have hW1 : (1 : ℝ) ≤ spernerMaxCode D i := by exact_mod_cast one_le_spernerMaxCode D i
  refine ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, ?_⟩
  unfold spernerEnvelope spernerLogRate
  rw [dif_neg (by omega), heq, Real.log_rpow (zero_lt_one.trans_le hW1), one_div, inv_mul_eq_div]

/-- A rate is bounded above by the logarithm of any envelope that includes its length. -/
theorem spernerLogRate_le_logEnvelope {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    spernerLogRate D k ≤ Real.log (spernerEnvelope D l) := by
  have hW1 : (1 : ℝ) ≤ spernerMaxCode D k := by exact_mod_cast one_le_spernerMaxCode D k
  have hsup : (spernerMaxCode D k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ spernerEnvelope D l := by
    unfold spernerEnvelope
    rw [dif_neg (by omega)]
    exact Finset.le_sup' (f := fun i => (spernerMaxCode D i : ℝ) ^ ((1 : ℝ) / (i : ℝ)))
      (Finset.mem_Icc.mpr ⟨hk, hkl⟩)
  have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hW1) _) hsup
  rwa [Real.log_rpow (zero_lt_one.trans_le hW1), one_div, inv_mul_eq_div] at h

/-- The deterministic lower sandwich at lengths `k ≥ l L/z` in Step 3. -/
theorem spernerLogRate_ge_logEnvelope_sub {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {L z : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hUpper : Real.log (spernerEnvelope D l) ≤ L) (htail : (l : ℝ) * (L / z) ≤ k) :
    Real.log (spernerEnvelope D l) - z ≤ spernerLogRate D k := by
  obtain ⟨i, hi, hil, heq⟩ := exists_spernerEnvelope_log_eq_rate D hl
  have h := spernerLogRate_repetition_lower D hi hk
  rw [← heq] at h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hilR : (i : ℝ) ≤ l := by exact_mod_cast hil
  have htail' : (l : ℝ) * L ≤ (k : ℝ) * z := by
    apply (div_le_iff₀ hz).mp
    rwa [mul_div_assoc]
  have herror : ((i : ℝ) / (k : ℝ)) * Real.log (spernerEnvelope D l) ≤ z := by
    refine (mul_le_mul_of_nonneg_left hUpper (div_nonneg hiR hkR.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hkR]
    exact (mul_le_mul_of_nonneg_right hilR hL.le).trans (htail'.trans_eq (mul_comm _ _))
  linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
