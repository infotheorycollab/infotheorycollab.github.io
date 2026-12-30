import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Moments
import Mathlib.Tactic.LinearCombination

/-! The potential and column proof below adapt the elementary part of
Ldc3QueryBlocklengthBoundsSupport/Prior to the decoder model here. This keeps
the sub-Gaussian operator theory and its imports out of the finite calculation. -/

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- Mean vector `m_j = E_A[F_j]`. -/
noncomputable def meanVec {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A : Finset (Fin k → Bool)) (j : Fin n) : ℝ :=
  (∑ x ∈ A, F x j) / (A.card : ℝ)

/-- Mean-square coordinate bias `V(A) = (1/n) ∑_j m_j^2`. -/
noncomputable def biasEnergy {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A : Finset (Fin k → Bool)) : ℝ :=
  (∑ j : Fin n, (meanVec F A j) ^ 2) / (n : ℝ)

/-- Covariance matrix `C_{ij} = Cov_A(F_i, F_j)`. -/
noncomputable def covMat {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A : Finset (Fin k → Bool)) (i j : Fin n) : ℝ :=
  (∑ x ∈ A, (F x i - meanVec F A i) * (F x j - meanVec F A j)) / (A.card : ℝ)

/-- Squared Frobenius norm `‖C‖_F^2 = ∑_{i,j} C_{ij}^2`. -/
noncomputable def frobNormSq {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2

/-- Binary entropy in nats: `h_e(p) = -p ln p - (1-p) ln(1-p)`. -/
noncomputable def binEntNat (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

lemma biasEnergy_nonneg {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A : Finset (Fin k → Bool)) : 0 ≤ biasEnergy F A := by
  unfold biasEnergy
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Nat.cast_nonneg n

lemma abs_meanVec_le_one {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, |F x j| ≤ 1) (A : Finset (Fin k → Bool)) (hA : A.Nonempty) (j : Fin n) :
    |meanVec F A j| ≤ 1 := by
  unfold meanVec
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [abs_div, abs_of_pos hcard, div_le_one hcard]
  calc |∑ x ∈ A, F x j| ≤ ∑ x ∈ A, |F x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ => hF x j
    _ = (A.card : ℝ) := by simp

lemma biasEnergy_le_one {k n : ℕ} (hn : 0 < n) (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, |F x j| ≤ 1) (A : Finset (Fin k → Bool)) (hA : A.Nonempty) :
    biasEnergy F A ≤ 1 := by
  unfold biasEnergy
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_one hn']
  calc ∑ j : Fin n, (meanVec F A j) ^ 2
      ≤ ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have h := abs_meanVec_le_one F hF A hA j
        nlinarith [sq_abs (meanVec F A j), abs_nonneg (meanVec F A j)]
    _ = (n : ℝ) := by simp

/-- Variance decomposition for a binary partition `A = A1 ⊔ A2` (Eq. (7)). -/
lemma biasEnergy_partition_decomp {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A A1 A2 : Finset (Fin k → Bool)) (hdisj : Disjoint A1 A2) (hunion : A1 ∪ A2 = A)
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) :
    let p1 : ℝ := (A1.card : ℝ) / (A.card : ℝ)
    let p2 : ℝ := (A2.card : ℝ) / (A.card : ℝ)
    p1 * biasEnergy F A1 + p2 * biasEnergy F A2 - biasEnergy F A =
      (∑ j : Fin n, (p1 * (meanVec F A1 j - meanVec F A j) ^ 2 +
        p2 * (meanVec F A2 j - meanVec F A j) ^ 2)) / (n : ℝ) := by
  intro p1 p2
  have hA : A.Nonempty := by rw [← hunion]; exact hA1.inl
  have hcardA : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hcard1 : (A1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA1.card_pos.ne'
  have hcard2 : (A2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA2.card_pos.ne'
  have hcard_sum : (A1.card : ℝ) + (A2.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  have hp_sum : p1 + p2 = 1 := by
    simp only [p1, p2]; rw [← add_div, hcard_sum, div_self hcardA]
  have hm_avg : ∀ j : Fin n, p1 * meanVec F A1 j + p2 * meanVec F A2 j = meanVec F A j := by
    intro j
    simp only [p1, p2, meanVec]
    have hsum : ∑ x ∈ A1, F x j + ∑ x ∈ A2, F x j = ∑ x ∈ A, F x j := by
      rw [← Finset.sum_union hdisj, hunion]
    field_simp [hcardA, hcard1, hcard2]
    linarith
  unfold biasEnergy
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← sub_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hm := hm_avg j
  linear_combination 2 * meanVec F A j * hm - (meanVec F A j) ^ 2 * hp_sum

/-- Binary entropy in nats is at most `ln 2`. -/
lemma binEntNat_le_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntNat p ≤ Real.log 2 := by
  unfold binEntNat
  have h1mp : 0 < 1 - p := by linarith
  have h1 : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp0.le
  have h2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h1mp.le
  have hl1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']; ring
  have hl2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mp.ne']; ring
  rw [hl1] at h1; rw [hl2] at h2
  have hsum1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hsum2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
  linarith

/-- Column Frobenius bound from a binary partition bound along `F_j = ±1`. -/
lemma col_cov_sq_sum_le {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, F x j = 1 ∨ F x j = -1)
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty) (j : Fin n) (B : ℝ) (hB : 0 ≤ B)
    (hpart : ∀ (A1 A2 : Finset (Fin k → Bool)), Disjoint A1 A2 → A1 ∪ A2 = A →
      A1.Nonempty → A2.Nonempty →
      ((A1.card : ℝ) / A.card) * biasEnergy F A1 + ((A2.card : ℝ) / A.card) * biasEnergy F A2 -
        biasEnergy F A ≤ B) :
    ∑ i : Fin n, (covMat F A i j) ^ 2 ≤ (n : ℝ) * B := by
  have hAcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  set A1 := A.filter fun x => F x j = 1
  set A2 := A.filter fun x => F x j ≠ 1
  have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : A1 ∪ A2 = A := Finset.filter_union_filter_not_eq _ _
  have hA2_val : ∀ x ∈ A2, F x j = -1 := by
    intro x hx
    rcases hF x j with h1 | h2
    · exact absurd h1 (Finset.mem_filter.mp hx).2
    · exact h2
  by_cases hA1e : A1.Nonempty
  · by_cases hA2e : A2.Nonempty
    · have hdecomp := biasEnergy_partition_decomp F A A1 A2 hdisj hunion hA1e hA2e
      have hpb := hpart A1 A2 hdisj hunion hA1e hA2e
      set p1 : ℝ := (A1.card : ℝ) / (A.card : ℝ)
      set p2 : ℝ := (A2.card : ℝ) / (A.card : ℝ)
      have hcard_sum : (A1.card : ℝ) + (A2.card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
      have hp_sum : p1 + p2 = 1 := by
        simp only [p1, p2]; rw [← add_div, hcard_sum, div_self hAcard.ne']
      have hp1_pos : 0 < p1 := div_pos (Nat.cast_pos.mpr hA1e.card_pos) hAcard
      have hp2_pos : 0 < p2 := div_pos (Nat.cast_pos.mpr hA2e.card_pos) hAcard
      have h4p : 4 * p1 * p2 ≤ 1 := by nlinarith [sq_nonneg (p1 - p2)]
      have hmj : meanVec F A j = p1 - p2 := by
        unfold meanVec
        have hsumA : ∑ x ∈ A, F x j = ∑ x ∈ A1, F x j + ∑ x ∈ A2, F x j := by
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsumA]
        have hs1 : ∑ x ∈ A1, F x j = (A1.card : ℝ) := by
          calc ∑ x ∈ A1, F x j = ∑ _x ∈ A1, (1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
            _ = (A1.card : ℝ) := by simp
        have hs2 : ∑ x ∈ A2, F x j = -(A2.card : ℝ) := by
          calc ∑ x ∈ A2, F x j = ∑ _x ∈ A2, (-1 : ℝ) := Finset.sum_congr rfl hA2_val
            _ = -(A2.card : ℝ) := by simp
        rw [hs1, hs2]; simp only [p1, p2]; ring
      have hcov_eq : ∀ i : Fin n, covMat F A i j = 2 * p1 * p2 * (meanVec F A1 i - meanVec F A2 i) := by
        intro i
        unfold covMat
        have hsumA : ∑ x ∈ A, (F x i - meanVec F A i) * (F x j - meanVec F A j) =
            ∑ x ∈ A1, (F x i - meanVec F A i) * (F x j - meanVec F A j) +
            ∑ x ∈ A2, (F x i - meanVec F A i) * (F x j - meanVec F A j) := by
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsumA]
        have hs1 : ∑ x ∈ A1, (F x i - meanVec F A i) * (F x j - meanVec F A j) =
            (A1.card : ℝ) * (meanVec F A1 i - meanVec F A i) * (1 - meanVec F A j) := by
          have h1 : ∀ x ∈ A1, (F x i - meanVec F A i) * (F x j - meanVec F A j) =
              (F x i - meanVec F A i) * (1 - meanVec F A j) := by
            intro x hx; rw [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul]
          unfold meanVec
          have hA1c : (A1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA1e.card_pos.ne'
          field_simp [hA1c]
        have hs2 : ∑ x ∈ A2, (F x i - meanVec F A i) * (F x j - meanVec F A j) =
            (A2.card : ℝ) * (meanVec F A2 i - meanVec F A i) * (-1 - meanVec F A j) := by
          have h2 : ∀ x ∈ A2, (F x i - meanVec F A i) * (F x j - meanVec F A j) =
              (F x i - meanVec F A i) * (-1 - meanVec F A j) := by
            intro x hx; rw [hA2_val x hx]
          rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul]
          unfold meanVec
          have hA2c : (A2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA2e.card_pos.ne'
          field_simp [hA2c]
        rw [hs1, hs2, hmj]
        have hmi : p1 * meanVec F A1 i + p2 * meanVec F A2 i = meanVec F A i := by
          simp only [p1, p2, meanVec]
          have hsum : ∑ x ∈ A1, F x i + ∑ x ∈ A2, F x i = ∑ x ∈ A, F x i := by
            rw [← Finset.sum_union hdisj, hunion]
          have hA1c : (A1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA1e.card_pos.ne'
          have hA2c : (A2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA2e.card_pos.ne'
          field_simp [hAcard.ne', hA1c, hA2c]; linarith
        have h1m : 1 - (p1 - p2) = 2 * p2 := by linarith
        have h2m : -1 - (p1 - p2) = -(2 * p1) := by linarith
        rw [h1m, h2m, add_div]
        have : (A1.card : ℝ) * (meanVec F A1 i - meanVec F A i) * (2 * p2) / A.card =
            p1 * (meanVec F A1 i - meanVec F A i) * (2 * p2) := by simp only [p1]; ring
        have : (A2.card : ℝ) * (meanVec F A2 i - meanVec F A i) * -(2 * p1) / A.card =
            p2 * (meanVec F A2 i - meanVec F A i) * -(2 * p1) := by simp only [p2]; ring
        linarith
      have hterm : ∀ i : Fin n,
          (covMat F A i j) ^ 2 ≤
            p1 * (meanVec F A1 i - meanVec F A i) ^ 2 +
            p2 * (meanVec F A2 i - meanVec F A i) ^ 2 := by
        intro i
        rw [hcov_eq i]
        have hmi : p1 * meanVec F A1 i + p2 * meanVec F A2 i = meanVec F A i := by
          simp only [p1, p2, meanVec]
          have hsum : ∑ x ∈ A1, F x i + ∑ x ∈ A2, F x i = ∑ x ∈ A, F x i := by
            rw [← Finset.sum_union hdisj, hunion]
          have hA1c : (A1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA1e.card_pos.ne'
          have hA2c : (A2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA2e.card_pos.ne'
          field_simp [hAcard.ne', hA1c, hA2c]; linarith
        have hid : p1 * (meanVec F A1 i - meanVec F A i) ^ 2 +
            p2 * (meanVec F A2 i - meanVec F A i) ^ 2 =
            p1 * p2 * (meanVec F A1 i - meanVec F A2 i) ^ 2 := by
          have hp1_sub : 1 - p1 = p2 := by linarith
          have hp2_sub : 1 - p2 = p1 := by linarith
          have h1 : meanVec F A1 i - meanVec F A i = p2 * (meanVec F A1 i - meanVec F A2 i) := by
            rw [← hmi]; linear_combination meanVec F A1 i * hp1_sub
          have h2 : meanVec F A2 i - meanVec F A i = -p1 * (meanVec F A1 i - meanVec F A2 i) := by
            rw [← hmi]; linear_combination meanVec F A2 i * hp2_sub
          rw [h1, h2]
          linear_combination (p1 * p2 * (meanVec F A1 i - meanVec F A2 i) ^ 2) * hp_sum
        rw [hid]
        have hsq : 0 ≤ p1 * p2 * (meanVec F A1 i - meanVec F A2 i) ^ 2 := by positivity
        nlinarith
      calc ∑ i : Fin n, (covMat F A i j) ^ 2
          ≤ ∑ i : Fin n, (p1 * (meanVec F A1 i - meanVec F A i) ^ 2 +
              p2 * (meanVec F A2 i - meanVec F A i) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ ≤ (n : ℝ) * B := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
              have : (∑ i : Fin n, (p1 * (meanVec F A1 i - meanVec F A i) ^ 2 +
                  p2 * (meanVec F A2 i - meanVec F A i) ^ 2)) / (n : ℝ) ≤ B := by linarith
              rwa [div_le_iff₀ hn', mul_comm] at this
    · -- A2 empty: F_j ≡ 1 on A, so C_{ij} = 0
      rw [Finset.not_nonempty_iff_eq_empty] at hA2e
      have hA1A : A1 = A := by rw [← hunion, hA2e, Finset.union_empty]
      have hFx1 : ∀ x ∈ A, F x j = 1 := by
        intro x hx
        have hx1 : x ∈ A1 := hA1A.symm ▸ hx
        exact (Finset.mem_filter.mp hx1).2
      have h0 : ∀ i : Fin n, covMat F A i j = 0 := by
        intro i
        unfold covMat meanVec
        have hmj : (∑ x ∈ A, F x j) / (A.card : ℝ) = 1 := by
          have : ∑ x ∈ A, F x j = (A.card : ℝ) := by
            calc ∑ x ∈ A, F x j = ∑ _x ∈ A, (1 : ℝ) := Finset.sum_congr rfl hFx1
              _ = (A.card : ℝ) := by simp
          rw [this, div_self hAcard.ne']
        rw [hmj]
        have hsum0 : ∑ x ∈ A, (F x i - (∑ y ∈ A, F y i) / (A.card : ℝ)) * (F x j - 1) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [hFx1 x hx, sub_self, mul_zero]
        rw [hsum0, zero_div]
      simp_rw [h0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      positivity
  · -- A1 empty: F_j ≡ -1 on A, so C_{ij} = 0
    rw [Finset.not_nonempty_iff_eq_empty] at hA1e
    have hA2A : A2 = A := by rw [← hunion, hA1e, Finset.empty_union]
    have h0 : ∀ i : Fin n, covMat F A i j = 0 := by
      intro i
      unfold covMat meanVec
      have hmj : (∑ x ∈ A, F x j) / (A.card : ℝ) = -1 := by
        have : ∑ x ∈ A, F x j = -(A.card : ℝ) := by
          calc ∑ x ∈ A, F x j = ∑ _x ∈ A, (-1 : ℝ) :=
                Finset.sum_congr rfl fun x hx => hA2_val x (hA2A ▸ hx)
            _ = -(A.card : ℝ) := by simp
        rw [this, neg_div, div_self hAcard.ne']
      rw [hmj]
      have hsum0 : ∑ x ∈ A, (F x i - (∑ y ∈ A, F y i) / (A.card : ℝ)) * (F x j - -1) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [hA2_val x (hA2A ▸ hx)]; ring
      rw [hsum0, zero_div]
    simp_rw [h0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    positivity

theorem lem_prior_part2 {k n : ℕ} (hn : 0 < n) (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, F x j = 1 ∨ F x j = -1)
    {lam : ℝ} (hlam0 : 0 < lam) :
    ∃ A : Finset (Fin k → Bool), A.Nonempty ∧
      divKL A ≤ 1 / lam ∧
      frobNormSq (covMat F A) ≤ (n : ℝ) ^ 2 * lam * Real.log 2  := by
  have hFabs : ∀ x j, |F x j| ≤ 1 := fun x j => by rcases hF x j with h | h <;> simp [h]
  set Ψ0 : Finset (Fin k → Bool) → ℝ := fun A =>
    biasEnergy F A + lam * Real.log ((A.card : ℝ) / (2 : ℝ) ^ k)
  set S_nonempty : Finset (Finset (Fin k → Bool)) := Finset.univ.filter Finset.Nonempty
  have hSne : S_nonempty.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := S_nonempty.exists_max_image Ψ0 hSne
  have hA : A.Nonempty := (Finset.mem_filter.mp hAmem).2
  have hAcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hD : divKL A ≤ 1 / lam := by
    have huniv_mem : (Finset.univ : Finset (Fin k → Bool)) ∈ S_nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
    have hle := hAmax Finset.univ huniv_mem
    have hcard_univ : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by
      simp [Fintype.card_fun]
    have hΨ0 : 0 ≤ Ψ0 Finset.univ := by
      simp only [Ψ0, hcard_univ, div_self h2k.ne', Real.log_one, mul_zero, add_zero]
      exact biasEnergy_nonneg F Finset.univ
    have hVA : biasEnergy F A ≤ 1 := biasEnergy_le_one hn F hFabs A hA
    have hlog_div : Real.log ((A.card : ℝ) / (2 : ℝ) ^ k) = -divKL A := by
      unfold divKL; rw [← Real.log_inv, inv_div]
    rw [le_div_iff₀ hlam0]
    simp only [Ψ0, hlog_div] at hle
    linarith
  have hpart_ent : ∀ (A1 A2 : Finset (Fin k → Bool)), Disjoint A1 A2 → A1 ∪ A2 = A →
      A1.Nonempty → A2.Nonempty →
      ((A1.card : ℝ) / A.card) * biasEnergy F A1 + ((A2.card : ℝ) / A.card) * biasEnergy F A2 -
        biasEnergy F A ≤ lam * binEntNat ((A1.card : ℝ) / A.card) := by
    intro A1 A2 hdisj hunion hA1 hA2
    set p1 : ℝ := (A1.card : ℝ) / (A.card : ℝ)
    set p2 : ℝ := (A2.card : ℝ) / (A.card : ℝ)
    have hcard_sum : (A1.card : ℝ) + (A2.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    have hp_sum : p1 + p2 = 1 := by simp only [p1, p2]; rw [← add_div, hcard_sum, div_self hAcard.ne']
    have hp1 : 0 < p1 := div_pos (Nat.cast_pos.mpr hA1.card_pos) hAcard
    have hp2 : 0 < p2 := div_pos (Nat.cast_pos.mpr hA2.card_pos) hAcard
    have hsub1 : biasEnergy F A1 - biasEnergy F A ≤ lam * Real.log (1 / p1) := by
      have hle := hAmax A1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩)
      have hlog : Real.log ((A1.card : ℝ) / (2 : ℝ) ^ k) - Real.log ((A.card : ℝ) / (2 : ℝ) ^ k) =
          -Real.log (1 / p1) := by
        have h1c : (0 : ℝ) < (A1.card : ℝ) := Nat.cast_pos.mpr hA1.card_pos
        rw [← Real.log_div (div_pos h1c h2k).ne' (div_pos hAcard h2k).ne', one_div, Real.log_inv, neg_neg]
        congr 1; simp only [p1]; field_simp [h2k.ne', hAcard.ne']
      simp only [Ψ0] at hle; nlinarith
    have hsub2 : biasEnergy F A2 - biasEnergy F A ≤ lam * Real.log (1 / p2) := by
      have hle := hAmax A2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩)
      have hlog : Real.log ((A2.card : ℝ) / (2 : ℝ) ^ k) - Real.log ((A.card : ℝ) / (2 : ℝ) ^ k) =
          -Real.log (1 / p2) := by
        have h2c : (0 : ℝ) < (A2.card : ℝ) := Nat.cast_pos.mpr hA2.card_pos
        rw [← Real.log_div (div_pos h2c h2k).ne' (div_pos hAcard h2k).ne', one_div, Real.log_inv, neg_neg]
        congr 1; simp only [p2]; field_simp [h2k.ne', hAcard.ne']
      simp only [Ψ0] at hle; nlinarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hsub1 hp1.le)
      (mul_le_mul_of_nonneg_left hsub2 hp2.le)
    have hlhs : p1 * (biasEnergy F A1 - biasEnergy F A) + p2 * (biasEnergy F A2 - biasEnergy F A) =
        p1 * biasEnergy F A1 + p2 * biasEnergy F A2 - biasEnergy F A := by
      have : (p1 + p2) * biasEnergy F A = biasEnergy F A := by rw [hp_sum, one_mul]
      linarith
    have hrhs : p1 * (lam * Real.log (1 / p1)) + p2 * (lam * Real.log (1 / p2)) =
        lam * binEntNat p1 := by
      unfold binEntNat
      have hp2eq : p2 = 1 - p1 := by linarith
      rw [hp2eq, one_div, Real.log_inv, one_div, Real.log_inv]; ring
    linarith
  have hpart_log2 : ∀ (A1 A2 : Finset (Fin k → Bool)), Disjoint A1 A2 → A1 ∪ A2 = A →
      A1.Nonempty → A2.Nonempty →
      ((A1.card : ℝ) / A.card) * biasEnergy F A1 + ((A2.card : ℝ) / A.card) * biasEnergy F A2 -
        biasEnergy F A ≤ lam * Real.log 2 := by
    intro A1 A2 hdisj hunion hA1 hA2
    have hcard_sum : (A1.card : ℝ) + (A2.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    have hp1 : 0 < (A1.card : ℝ) / (A.card : ℝ) := div_pos (Nat.cast_pos.mpr hA1.card_pos) hAcard
    have hp1lt : (A1.card : ℝ) / (A.card : ℝ) < 1 := by
      rw [div_lt_one hAcard]
      have : (0 : ℝ) < (A2.card : ℝ) := Nat.cast_pos.mpr hA2.card_pos
      linarith
    exact (hpart_ent A1 A2 hdisj hunion hA1 hA2).trans
      (mul_le_mul_of_nonneg_left (binEntNat_le_log_two hp1 hp1lt) hlam0.le)
  have hfrob : frobNormSq (covMat F A) ≤ (n : ℝ) ^ 2 * lam * Real.log 2 := by
    unfold frobNormSq
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (covMat F A i j) ^ 2
        ≤ ∑ _j : Fin n, (n : ℝ) * (lam * Real.log 2) := by
          apply Finset.sum_le_sum
          intro j _
          exact col_cov_sq_sum_le F hF A hA j (lam * Real.log 2)
            (mul_nonneg hlam0.le (Real.log_pos (by norm_num)).le) hpart_log2
      _ = (n : ℝ) ^ 2 * lam * Real.log 2 := by simp; ring
  exact ⟨A,hA,hD,hfrob⟩

theorem prior (hn : 0 < n) (C : Code k n) {lam : ℝ} (hlam : 0 < lam) :
    ∃ A : Finset (Word k), A.Nonempty ∧ divKL A ≤ 1 / lam ∧
      frobNormSq (covMat (signs C) A) ≤ (n : ℝ)^2 * lam * Real.log 2 := by
  obtain ⟨A, ha, hd, hf⟩ := lem_prior_part2 hn (signs C)
    (fun x j => by simp only [signs,bitSign]; split <;> simp) hlam
  exact ⟨A, ha, hd, hf⟩

open Lean in
run_cmd do
  for nm in #[``biasEnergy_nonneg, ``abs_meanVec_le_one, ``biasEnergy_le_one, ``biasEnergy_partition_decomp, ``binEntNat_le_log_two, ``col_cov_sq_sum_le, ``lem_prior_part2, ``prior] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
