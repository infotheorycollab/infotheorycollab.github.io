import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Lemma 2: Potential-Maximizing Concentrated Prior -/

/-- Natural-log KL divergence `D(A) = ln(2^k / |A|)` of the uniform law on `A ⊆ {0,1}^k`
    against the uniform law on `{0,1}^k`. -/
noncomputable def divKL {k : ℕ} (A : Finset (Fin k → Bool)) : ℝ :=
  Real.log ((2 : ℝ) ^ k / (A.card : ℝ))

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

/-- Elementary bound `2^λ - 1 ≤ λ` for `λ ∈ (0, 1/4)`. -/
lemma two_rpow_sub_one_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) :
    (2 : ℝ) ^ lam - 1 ≤ lam := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9; linarith
  have ht_pos : 0 < lam * Real.log 2 := mul_pos hlam0 hlog2_pos
  have ht_lt : lam * Real.log 2 < 7 / 40 := by nlinarith
  have h1mt : 0 < 1 - lam * Real.log 2 := by linarith
  have hexp : Real.exp (lam * Real.log 2) ≤ 1 / (1 - lam * Real.log 2) := by
    rw [le_div_iff₀ h1mt]
    have h := Real.add_one_le_exp (-(lam * Real.log 2))
    have hmul : Real.exp (lam * Real.log 2) * (1 - lam * Real.log 2) ≤
        Real.exp (lam * Real.log 2) * Real.exp (-(lam * Real.log 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hrpow : (2 : ℝ) ^ lam = Real.exp (lam * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hrpow]
  have hfrac : 1 / (1 - lam * Real.log 2) - 1 ≤ lam := by
    rw [div_sub_one h1mt.ne', div_le_iff₀ h1mt]
    nlinarith
  linarith

/-- Concavity bound `p^(1-λ) + (1-p)^(1-λ) ≤ 2^λ` for `p ∈ (0, 1)` and `λ ∈ (0, 1/4)`. -/
lemma rpow_one_sub_add_le {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) :
    p ^ (1 - lam) + (1 - p) ^ (1 - lam) ≤ (2 : ℝ) ^ lam := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ (1 - lam)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have h := hconc.2 (Set.mem_Ici.mpr hp0.le) (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - p))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = (2 : ℝ)⁻¹ := by ring
  rw [hmid, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h2 : (2 : ℝ) * ((2 : ℝ) ^ (1 - lam))⁻¹ = (2 : ℝ) ^ lam := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, inv_div]
    field_simp
  linarith

/-- Elementary entropy upper bound `h_e(p) ≤ p * ln(e / p)` for `p ∈ (0, 1)`. -/
lemma binEntNat_le_mul_log_exp_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntNat p ≤ p * Real.log (Real.exp 1 / p) := by
  unfold binEntNat
  have h1mp : 0 < 1 - p := by linarith
  have hlog : Real.log (1 / (1 - p)) ≤ p / (1 - p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mp)
    have heq : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp; ring
    linarith
  have h1 : -(1 - p) * Real.log (1 - p) ≤ p := by
    have hlog' : -Real.log (1 - p) = Real.log (1 / (1 - p)) := by
      rw [one_div, Real.log_inv]
    calc -(1 - p) * Real.log (1 - p) = (1 - p) * Real.log (1 / (1 - p)) := by
          rw [← hlog']; ring
      _ ≤ (1 - p) * (p / (1 - p)) := mul_le_mul_of_nonneg_left hlog h1mp.le
      _ = p := mul_div_cancel₀ p h1mp.ne'
  have h2 : p * Real.log (Real.exp 1 / p) = p - p * Real.log p := by
    rw [Real.log_div (Real.exp_pos 1).ne' hp0.ne', Real.log_exp]
    ring
  linarith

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

/-- Sub-Gaussian tail bound from the entropy-partition inequality (Eq. (10)). -/
lemma subgaussian_tail_of_part_ent {k n : ℕ} (hn : 0 < n) (lam : ℝ) (hlam : 0 < lam)
    (F : (Fin k → Bool) → (Fin n → ℝ)) (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (hpart : ∀ (A1 A2 : Finset (Fin k → Bool)), Disjoint A1 A2 → A1 ∪ A2 = A →
      A1.Nonempty → A2.Nonempty →
      ((A1.card : ℝ) / A.card) * biasEnergy F A1 + ((A2.card : ℝ) / A.card) * biasEnergy F A2 -
        biasEnergy F A ≤ lam * binEntNat ((A1.card : ℝ) / A.card))
    (u : Fin n → ℝ) (hu : ∑ j : Fin n, (u j) ^ 2 = 1) (x : ℝ) (hx : 0 < x) :
    ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) /
      (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) := by
  have hAcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- One-sided upper tail for any unit vector v
  have honesided : ∀ (v : Fin n → ℝ), ∑ j : Fin n, (v j) ^ 2 = 1 →
      ((A.filter fun a => ∑ j : Fin n, v j * (F a j - meanVec F A j) ≥ x).card : ℝ) /
        (A.card : ℝ) ≤ Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) := by
    intro v hv
    set B := A.filter fun a => ∑ j : Fin n, v j * (F a j - meanVec F A j) ≥ x
    set p : ℝ := (B.card : ℝ) / (A.card : ℝ)
    by_cases hB0 : B.card = 0
    · simp only [p, hB0, Nat.cast_zero, zero_div]
      positivity
    · have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
      have hBlt : B.card < A.card := by
        by_contra hge
        have hBA : B = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hsum_zero : ∑ a ∈ A, ∑ j : Fin n, v j * (F a j - meanVec F A j) = 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro j _
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          unfold meanVec
          field_simp [hAcard.ne']
          ring
        have hsum_ge : ∑ a ∈ A, ∑ j : Fin n, v j * (F a j - meanVec F A j) ≥ (A.card : ℝ) * x := by
          calc (A.card : ℝ) * x = ∑ _a ∈ A, x := by simp
            _ ≤ ∑ a ∈ A, ∑ j : Fin n, v j * (F a j - meanVec F A j) := by
                apply Finset.sum_le_sum
                intro a ha
                rw [← hBA] at ha
                exact (Finset.mem_filter.mp ha).2
        have : (0 : ℝ) < (A.card : ℝ) * x := mul_pos hAcard hx
        linarith
      set B' := A \ B
      have hB'ne : B'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      have hdisj : Disjoint B B' := disjoint_sdiff_self_right
      have hunion : B ∪ B' = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hBne.card_pos) hAcard
      have hp1 : p < 1 := (div_lt_one hAcard).mpr (Nat.cast_lt.mpr hBlt)
      -- Cauchy-Schwarz: ‖m_B - m‖_2^2 ≥ (v · (m_B - m))^2 ≥ x^2
      have hdot : x ≤ ∑ j : Fin n, v j * (meanVec F B j - meanVec F A j) := by
        have hBcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
        have h1 : (B.card : ℝ) * x ≤ ∑ a ∈ B, ∑ j : Fin n, v j * (F a j - meanVec F A j) := by
          calc (B.card : ℝ) * x = ∑ _a ∈ B, x := by simp
            _ ≤ ∑ a ∈ B, ∑ j : Fin n, v j * (F a j - meanVec F A j) :=
                Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
        have h2 : ∑ a ∈ B, ∑ j : Fin n, v j * (F a j - meanVec F A j) =
            (B.card : ℝ) * ∑ j : Fin n, v j * (meanVec F B j - meanVec F A j) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          unfold meanVec
          field_simp [hBcard.ne']
        nlinarith
      have hcs : x ^ 2 ≤ ∑ j : Fin n, (meanVec F B j - meanVec F A j) ^ 2 := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j => meanVec F B j - meanVec F A j)
        rw [hv, one_mul] at hsq
        nlinarith [sq_nonneg x]
      -- Combine with partition decomposition and hpart
      have hdecomp := biasEnergy_partition_decomp F A B B' hdisj hunion hBne hB'ne
      have hpe := hpart B B' hdisj hunion hBne hB'ne
      have hlow : p * x ^ 2 / (n : ℝ) ≤
          (∑ j : Fin n, (p * (meanVec F B j - meanVec F A j) ^ 2 +
            ((B'.card : ℝ) / A.card) * (meanVec F B' j - meanVec F A j) ^ 2)) / (n : ℝ) := by
        gcongr
        calc p * x ^ 2 ≤ p * ∑ j : Fin n, (meanVec F B j - meanVec F A j) ^ 2 :=
              mul_le_mul_of_nonneg_left hcs hp0.le
          _ = ∑ j : Fin n, p * (meanVec F B j - meanVec F A j) ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ j : Fin n, (p * (meanVec F B j - meanVec F A j) ^ 2 +
                ((B'.card : ℝ) / A.card) * (meanVec F B' j - meanVec F A j) ^ 2) := by
              apply Finset.sum_le_sum
              intro j _
              have : 0 ≤ ((B'.card : ℝ) / A.card) * (meanVec F B' j - meanVec F A j) ^ 2 := by positivity
              linarith
      have hineq : p * x ^ 2 / (n : ℝ) ≤ lam * (p * Real.log (Real.exp 1 / p)) := by
        calc p * x ^ 2 / (n : ℝ)
            ≤ lam * binEntNat p := by linarith
          _ ≤ lam * (p * Real.log (Real.exp 1 / p)) :=
              mul_le_mul_of_nonneg_left (binEntNat_le_mul_log_exp_div hp0 hp1) hlam.le
      have hlog_bound : x ^ 2 / ((n : ℝ) * lam) ≤ Real.log (Real.exp 1 / p) := by
        have h1 : p * (x ^ 2 / ((n : ℝ) * lam)) ≤ p * Real.log (Real.exp 1 / p) := by
          have : p * x ^ 2 / (n : ℝ) = lam * (p * (x ^ 2 / ((n : ℝ) * lam))) := by
            field_simp [hn'.ne', hlam.ne']
          nlinarith
        exact le_of_mul_le_mul_left h1 hp0
      have hexp_bound : Real.exp (x ^ 2 / ((n : ℝ) * lam)) ≤ Real.exp 1 / p := by
        calc Real.exp (x ^ 2 / ((n : ℝ) * lam))
            ≤ Real.exp (Real.log (Real.exp 1 / p)) := Real.exp_le_exp.mpr hlog_bound
          _ = Real.exp 1 / p := Real.exp_log (div_pos (Real.exp_pos 1) hp0)
      rw [le_div_iff₀ hp0] at hexp_bound
      have hfinal : p ≤ Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) := by
        rw [neg_div, Real.exp_neg]
        rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        linarith
      exact hfinal
  -- Union bound over u and -u
  have hneg : ∑ j : Fin n, (-u j) ^ 2 = 1 := by simpa using hu
  have h1 := honesided u hu
  have h2 := honesided (-u) hneg
  have hsub : (A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x) ⊆
      (A.filter fun a => ∑ j : Fin n, u j * (F a j - meanVec F A j) ≥ x) ∪
      (A.filter fun a => ∑ j : Fin n, (-u) j * (F a j - meanVec F A j) ≥ x) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt 0 (∑ j : Fin n, u j * (F a j - meanVec F A j)) with hpos | hneg'
    · left; refine ⟨ha.1, ?_⟩; rw [abs_of_nonneg hpos] at ha; exact ha.2
    · right; refine ⟨ha.1, ?_⟩
      have hEq : ∑ j : Fin n, (-u) j * (F a j - meanVec F A j) =
          -(∑ j : Fin n, u j * (F a j - meanVec F A j)) := by
        simp [Finset.sum_neg_distrib]
      rw [hEq]
      rw [abs_of_neg hneg'] at ha
      exact ha.2
  have hcard_le : ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) ≤
      ((A.filter fun a => ∑ j : Fin n, u j * (F a j - meanVec F A j) ≥ x).card : ℝ) +
      ((A.filter fun a => ∑ j : Fin n, (-u) j * (F a j - meanVec F A j) ≥ x).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) / A.card
      ≤ (((A.filter fun a => ∑ j : Fin n, u j * (F a j - meanVec F A j) ≥ x).card : ℝ) +
          ((A.filter fun a => ∑ j : Fin n, (-u) j * (F a j - meanVec F A j) ≥ x).card : ℝ)) / A.card :=
        div_le_div_of_nonneg_right hcard_le hAcard.le
    _ = ((A.filter fun a => ∑ j : Fin n, u j * (F a j - meanVec F A j) ≥ x).card : ℝ) / A.card +
        ((A.filter fun a => ∑ j : Fin n, (-u) j * (F a j - meanVec F A j) ≥ x).card : ℝ) / A.card :=
        add_div _ _ _
    _ ≤ Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) +
        Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) := add_le_add h1 h2
    _ = 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) := by ring

/-- Operator norm bound from the sub-Gaussian tail (Eq. (9)), via `intervalIntegral` on `[0, M]`. -/
lemma op_norm_of_subgaussian_tail {k n : ℕ} (hn : 0 < n) (lam : ℝ) (hlam : 0 < lam)
    (F : (Fin k → Bool) → (Fin n → ℝ)) (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (u : Fin n → ℝ)
    (htail : ∀ x > 0,
      ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) /
        (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) :
    ∑ i : Fin n, ∑ j : Fin n, u i * covMat F A i j * u j ≤ 2 * Real.exp 1 * (n : ℝ) * lam := by
  have hAcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnl : (0 : ℝ) < (n : ℝ) * lam := mul_pos hn' hlam
  set Y : (Fin k → Bool) → ℝ := fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)|
  -- Rewrite quadratic form as E_A[Y^2]
  have hquad : ∑ i : Fin n, ∑ j : Fin n, u i * covMat F A i j * u j =
      (∑ a ∈ A, (Y a) ^ 2) / (A.card : ℝ) := by
    have h1 : ∀ a ∈ A, (Y a) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          u i * ((F a i - meanVec F A i) * (F a j - meanVec F A j)) * u j := by
      intro a _
      simp only [Y, sq_abs]
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := A) (t := Finset.univ)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    unfold covMat
    have hpull : ∑ x ∈ A, u i * ((F x i - meanVec F A i) * (F x j - meanVec F A j)) * u j =
        u i * (∑ x ∈ A, (F x i - meanVec F A i) * (F x j - meanVec F A j)) * u j := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull]
    have hsymm : ∑ x ∈ A, (F x j - meanVec F A j) * (F x i - meanVec F A i) =
        ∑ x ∈ A, (F x i - meanVec F A i) * (F x j - meanVec F A j) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hsymm]; ring
  rw [hquad]
  -- Choose M > max_{a ∈ A} Y a
  obtain ⟨a_max, _, ha_max⟩ := A.exists_max_image Y hA
  set M : ℝ := Y a_max + 1
  have hM_pos : 0 < M := by have := abs_nonneg (∑ j : Fin n, u j * (F a_max j - meanVec F A j)); linarith
  have hYM : ∀ a ∈ A, Y a ≤ M := fun a ha => by linarith [ha_max a ha]
  -- Express Y(a)^2 = ∫_0^M 2x * 1_{x ≤ Y a} dx
  have hint_a : ∀ a ∈ A,
      (Y a) ^ 2 = ∫ x in (0 : ℝ)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) := by
    intro a ha
    have hYa0 : 0 ≤ Y a := abs_nonneg _
    have hYaM : Y a ≤ M := hYM a ha
    have hsplit : ∫ x in (0 : ℝ)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) =
        (∫ x in (0 : ℝ)..(Y a), (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) +
        (∫ x in (Y a)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) := by
      symm
      apply intervalIntegral.integral_add_adjacent_intervals
      · apply IntervalIntegrable.congr (f := fun x => 2 * x)
        · intro x hx
          rw [Set.uIoc_of_le hYa0] at hx
          simp [hx.2]
        · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      · apply IntervalIntegrable.congr (f := fun _ => (0 : ℝ))
        · intro x hx
          rw [Set.uIoc_of_le hYaM] at hx
          have hnot : ¬ (Y a ≥ x) := not_le.mpr hx.1
          simp [hnot]
        · exact intervalIntegrable_const
    rw [hsplit]
    have hI1 : ∫ x in (0 : ℝ)..(Y a), (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) = (Y a) ^ 2 := by
      have hcongr : ∫ x in (0 : ℝ)..(Y a), (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) =
          ∫ x in (0 : ℝ)..(Y a), (2 * x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [Set.uIoc_of_le hYa0] at hx
        simp [hx.2]
      rw [hcongr]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Y a), HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        intro x _
        simpa using hasDerivAt_pow 2 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    have hI2 : ∫ x in (Y a)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) = 0 := by
      have hcongr : ∫ x in (Y a)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) =
          ∫ _x in (Y a)..M, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [Set.uIoc_of_le hYaM] at hx
        have hnot : ¬ (Y a ≥ x) := not_le.mpr hx.1
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_zero]
    linarith
  have hint_a_int : ∀ a ∈ A,
      IntervalIntegrable (fun x => (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) MeasureTheory.volume 0 M := by
    intro a ha
    have hYa0 : 0 ≤ Y a := abs_nonneg _
    have hYaM : Y a ≤ M := hYM a ha
    apply IntervalIntegrable.trans (b := Y a)
    · apply IntervalIntegrable.congr (f := fun x => 2 * x)
      · intro x hx; rw [Set.uIoc_of_le hYa0] at hx; simp [hx.2]
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · apply IntervalIntegrable.congr (f := fun _ => (0 : ℝ))
      · intro x hx; rw [Set.uIoc_of_le hYaM] at hx; simp [not_le.mpr hx.1]
      · exact intervalIntegrable_const
  have hsum_int_aux : ∀ (S : Finset (Fin k → Bool)),
      (∀ a ∈ S, IntervalIntegrable (fun x => (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) MeasureTheory.volume 0 M) →
      IntervalIntegrable (fun x => ∑ a ∈ S, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) MeasureTheory.volume 0 M ∧
      (∑ a ∈ S, ∫ x in (0 : ℝ)..M, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0)) =
      ∫ x in (0 : ℝ)..M, ∑ a ∈ S, (2 * x) * (if Y a ≥ x then (1 : ℝ) else 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
      intro hint
      have ha_int := hint a (Finset.mem_insert_self a s)
      have hs_res := ih (fun b hb => hint b (Finset.mem_insert_of_mem hb))
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact ha_int.add hs_res.1
      · simp_rw [Finset.sum_insert ha]
        rw [hs_res.2, intervalIntegral.integral_add ha_int hs_res.1]
  have hsum_int : (∑ a ∈ A, (Y a) ^ 2) / (A.card : ℝ) =
      ∫ x in (0 : ℝ)..M,
        (2 * x) * (((A.filter fun a => Y a ≥ x).card : ℝ) / (A.card : ℝ)) := by
    rw [Finset.sum_congr rfl hint_a, (hsum_int_aux A hint_a_int).2, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.mul_sum, mul_div_assoc]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [hsum_int]
  -- Bound the integrand by 2x * (2 e exp(-x^2 / (n λ)))
  have hupper_int : IntervalIntegrable
      (fun x => (2 * x) * (2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))))
      MeasureTheory.volume 0 M := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlhs_int : IntervalIntegrable
      (fun x => (2 * x) * (((A.filter fun a => Y a ≥ x).card : ℝ) / (A.card : ℝ)))
      MeasureTheory.volume 0 M := by
    have h1 := (hsum_int_aux A hint_a_int).1.div_const (A.card : ℝ)
    apply h1.congr
    intro x _
    simp only [Finset.card_filter, Nat.cast_sum, ← Finset.mul_sum, mul_div_assoc]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  have hmono : ∫ x in (0 : ℝ)..M,
        (2 * x) * (((A.filter fun a => Y a ≥ x).card : ℝ) / (A.card : ℝ)) ≤
      ∫ x in (0 : ℝ)..M,
        (2 * x) * (2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) := by
    apply intervalIntegral.integral_mono_on hM_pos.le hlhs_int hupper_int
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      exact mul_le_mul_of_nonneg_left (htail x hxpos) (by linarith)
  -- Evaluate the upper integral via FTC
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt
        (fun t : ℝ => -(2 * Real.exp 1 * ((n : ℝ) * lam) * Real.exp (-(t ^ 2) / ((n : ℝ) * lam))))
        ((2 * x) * (2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)))) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ => -(t ^ 2) / ((n : ℝ) * lam)) (-(2 * x) / ((n : ℝ) * lam)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa using (h1.neg).div_const ((n : ℝ) * lam)
    have hexp := hinner.exp
    have hmul := hexp.const_mul (-(2 * Real.exp 1 * ((n : ℝ) * lam)))
    have heq_f : (fun t : ℝ => -(2 * Real.exp 1 * ((n : ℝ) * lam) * Real.exp (-(t ^ 2) / ((n : ℝ) * lam)))) =
        (fun t : ℝ => -(2 * Real.exp 1 * ((n : ℝ) * lam)) * Real.exp (-(t ^ 2) / ((n : ℝ) * lam))) := by
      ext t; ring
    rw [heq_f]
    convert hmul using 1
    field_simp [hnl.ne']
  have heval : ∫ x in (0 : ℝ)..M,
        (2 * x) * (2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) =
      2 * Real.exp 1 * (n : ℝ) * lam * (1 - Real.exp (-(M ^ 2) / ((n : ℝ) * lam))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hupper_int]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    ring
  have hle : 2 * Real.exp 1 * (n : ℝ) * lam * (1 - Real.exp (-(M ^ 2) / ((n : ℝ) * lam))) ≤
      2 * Real.exp 1 * (n : ℝ) * lam := by
    have hpos : 0 ≤ 2 * Real.exp 1 * (n : ℝ) * lam := by positivity
    have hle1 : 1 - Real.exp (-(M ^ 2) / ((n : ℝ) * lam)) ≤ 1 := by
      linarith [Real.exp_pos (-(M ^ 2) / ((n : ℝ) * lam))]
    nlinarith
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

/-- **Lemma 2, Part 1 (Potential-Maximizing Concentrated Prior with `Ψ`)**:
    There exists a nonempty `A ⊆ {0,1}^k` satisfying Eqs. (4)–(6) and (10). -/
theorem lem_prior_part1 {k n : ℕ} (hn : 0 < n) (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, F x j = 1 ∨ F x j = -1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) :
    ∃ A : Finset (Fin k → Bool), A.Nonempty ∧
      divKL A ≤ (1 + Real.log (1 + 1 / lam)) / lam ∧
      frobNormSq (covMat F A) ≤ (n : ℝ) ^ 2 * lam * (biasEnergy F A + lam) ∧
      (∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 →
        ∑ i : Fin n, ∑ j : Fin n, u i * covMat F A i j * u j ≤ 2 * Real.exp 1 * (n : ℝ) * lam) ∧
      (∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 → ∀ x > 0,
        ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) /
          (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) := by
  have hFabs : ∀ x j, |F x j| ≤ 1 := fun x j => by rcases hF x j with h | h <;> simp [h]
  set Ψ : Finset (Fin k → Bool) → ℝ := fun A =>
    biasEnergy F A + Real.log (biasEnergy F A + lam) +
      lam * Real.log ((A.card : ℝ) / (2 : ℝ) ^ k)
  set S_nonempty : Finset (Finset (Fin k → Bool)) := Finset.univ.filter Finset.Nonempty
  have hSne : S_nonempty.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := S_nonempty.exists_max_image Ψ hSne
  have hA : A.Nonempty := (Finset.mem_filter.mp hAmem).2
  have hAcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- (4) KL bound: compare A with Finset.univ
  have hD : divKL A ≤ (1 + Real.log (1 + 1 / lam)) / lam := by
    have huniv_mem : (Finset.univ : Finset (Fin k → Bool)) ∈ S_nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
    have hle := hAmax Finset.univ huniv_mem
    have hcard_univ : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by
      simp [Fintype.card_fun]
    have hΨ0 : Real.log lam ≤ Ψ Finset.univ := by
      simp only [Ψ, hcard_univ, div_self h2k.ne', Real.log_one, mul_zero, add_zero]
      have hV0 : 0 ≤ biasEnergy F Finset.univ := biasEnergy_nonneg F Finset.univ
      have hlog : Real.log lam ≤ Real.log (biasEnergy F Finset.univ + lam) :=
        Real.log_le_log hlam0 (by linarith)
      linarith
    have hVA : biasEnergy F A ≤ 1 := biasEnergy_le_one hn F hFabs A hA
    have hlogA : Real.log (biasEnergy F A + lam) ≤ Real.log (1 + lam) :=
      Real.log_le_log (by linarith [biasEnergy_nonneg F A]) (by linarith)
    have hlog_div : Real.log ((A.card : ℝ) / (2 : ℝ) ^ k) = -divKL A := by
      unfold divKL
      rw [← Real.log_inv, inv_div]
    have hΨA : Ψ A ≤ 1 + Real.log (1 + lam) - lam * divKL A := by
      simp only [Ψ, hlog_div]; linarith
    have hsub : Real.log (1 + lam) - Real.log lam = Real.log (1 + 1 / lam) := by
      rw [← Real.log_div (by linarith) hlam0.ne']
      congr 1; field_simp [hlam0.ne']; ring
    rw [le_div_iff₀ hlam0]
    linarith
  -- Two inequalities from maximality for any nonempty B ⊆ A (Eq. (6a))
  have hsub_ineq : ∀ B : Finset (Fin k → Bool), B.Nonempty → B ⊆ A →
      let p : ℝ := (B.card : ℝ) / (A.card : ℝ)
      biasEnergy F B - biasEnergy F A ≤ lam * Real.log (1 / p) ∧
      biasEnergy F B - biasEnergy F A ≤ (biasEnergy F A + lam) * (p ^ (-lam) - 1) := by
    intro B hB hBA p
    have hBcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hp0 : 0 < p := div_pos hBcard hAcard
    have hp1 : p ≤ 1 := (div_le_one hAcard).mpr (Nat.cast_le.mpr (Finset.card_le_card hBA))
    have hlog_p : Real.log (1 / p) ≥ 0 := Real.log_nonneg (one_le_div hp0 |>.mpr hp1)
    have hrpow_p : p ^ (-lam) - 1 ≥ 0 := by
      have : (1 : ℝ) ≤ p ^ (-lam) := by
        rw [Real.rpow_neg hp0.le, one_le_inv₀ (Real.rpow_pos_of_pos hp0 lam)]
        exact Real.rpow_le_one hp0.le hp1 hlam0.le
      linarith
    by_cases hVB : biasEnergy F B < biasEnergy F A
    · constructor
      · linarith [mul_nonneg hlam0.le hlog_p]
      · have : 0 ≤ (biasEnergy F A + lam) * (p ^ (-lam) - 1) :=
          mul_nonneg (by linarith [biasEnergy_nonneg F A]) hrpow_p
        linarith
    · push_neg at hVB
      have hBmem : B ∈ S_nonempty := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      have hle := hAmax B hBmem
      have hVAp : 0 < biasEnergy F A + lam := by linarith [biasEnergy_nonneg F A]
      have hVBp : 0 < biasEnergy F B + lam := by linarith
      have hlog_ratio : Real.log ((B.card : ℝ) / (2 : ℝ) ^ k) - Real.log ((A.card : ℝ) / (2 : ℝ) ^ k) =
          -Real.log (1 / p) := by
        rw [← Real.log_div (div_pos hBcard h2k).ne' (div_pos hAcard h2k).ne',
            one_div, Real.log_inv, neg_neg]
        congr 1; simp only [p]; field_simp [h2k.ne', hAcard.ne']
      have hlog_V : Real.log (biasEnergy F B + lam) - Real.log (biasEnergy F A + lam) =
          Real.log ((biasEnergy F B + lam) / (biasEnergy F A + lam)) :=
        (Real.log_div hVBp.ne' hVAp.ne').symm
      have hmain : (biasEnergy F B - biasEnergy F A) +
          Real.log ((biasEnergy F B + lam) / (biasEnergy F A + lam)) ≤ lam * Real.log (1 / p) := by
        simp only [Ψ] at hle
        nlinarith
      have hlogV_nn : 0 ≤ Real.log ((biasEnergy F B + lam) / (biasEnergy F A + lam)) :=
        Real.log_nonneg ((one_le_div hVAp).mpr (by linarith))
      constructor
      · linarith
      · have h2 : Real.log ((biasEnergy F B + lam) / (biasEnergy F A + lam)) ≤
            Real.log (p ^ (-lam)) := by
          have : Real.log (p ^ (-lam)) = lam * Real.log (1 / p) := by
            rw [Real.log_rpow hp0, one_div, Real.log_inv]; ring
          linarith
        have h3 : (biasEnergy F B + lam) / (biasEnergy F A + lam) ≤ p ^ (-lam) := by
          have := Real.exp_le_exp.mpr h2
          rwa [Real.exp_log (div_pos hVBp hVAp), Real.exp_log (Real.rpow_pos_of_pos hp0 _)] at this
        rw [div_le_iff₀ hVAp] at h3
        linarith
  -- Partition entropy inequality (Eq. (8))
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
    have h1 := (hsub_ineq A1 hA1 (hunion ▸ Finset.subset_union_left)).1
    have h2 := (hsub_ineq A2 hA2 (hunion ▸ Finset.subset_union_right)).1
    have hcomb : p1 * (biasEnergy F A1 - biasEnergy F A) + p2 * (biasEnergy F A2 - biasEnergy F A) ≤
        p1 * (lam * Real.log (1 / p1)) + p2 * (lam * Real.log (1 / p2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hp1.le) (mul_le_mul_of_nonneg_left h2 hp2.le)
    have hlhs : p1 * (biasEnergy F A1 - biasEnergy F A) + p2 * (biasEnergy F A2 - biasEnergy F A) =
        p1 * biasEnergy F A1 + p2 * biasEnergy F A2 - biasEnergy F A := by
      have : (p1 + p2) * biasEnergy F A = biasEnergy F A := by rw [hp_sum, one_mul]
      linarith
    have hrhs : p1 * (lam * Real.log (1 / p1)) + p2 * (lam * Real.log (1 / p2)) =
        lam * binEntNat p1 := by
      unfold binEntNat
      have hp2eq : p2 = 1 - p1 := by linarith
      rw [hp2eq, one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    linarith
  -- Partition V-scaled inequality (Eq. (9a))
  have hpart_V : ∀ (A1 A2 : Finset (Fin k → Bool)), Disjoint A1 A2 → A1 ∪ A2 = A →
      A1.Nonempty → A2.Nonempty →
      ((A1.card : ℝ) / A.card) * biasEnergy F A1 + ((A2.card : ℝ) / A.card) * biasEnergy F A2 -
        biasEnergy F A ≤ lam * (biasEnergy F A + lam) := by
    intro A1 A2 hdisj hunion hA1 hA2
    set p1 : ℝ := (A1.card : ℝ) / (A.card : ℝ)
    set p2 : ℝ := (A2.card : ℝ) / (A.card : ℝ)
    have hcard_sum : (A1.card : ℝ) + (A2.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    have hp_sum : p1 + p2 = 1 := by simp only [p1, p2]; rw [← add_div, hcard_sum, div_self hAcard.ne']
    have hp1 : 0 < p1 := div_pos (Nat.cast_pos.mpr hA1.card_pos) hAcard
    have hp2 : 0 < p2 := div_pos (Nat.cast_pos.mpr hA2.card_pos) hAcard
    have h1 := (hsub_ineq A1 hA1 (hunion ▸ Finset.subset_union_left)).2
    have h2 := (hsub_ineq A2 hA2 (hunion ▸ Finset.subset_union_right)).2
    have hcomb : p1 * (biasEnergy F A1 - biasEnergy F A) + p2 * (biasEnergy F A2 - biasEnergy F A) ≤
        (biasEnergy F A + lam) * (p1 ^ (1 - lam) + p2 ^ (1 - lam) - 1) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 hp1.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hp2.le
      have hp1r : p1 * p1 ^ (-lam) = p1 ^ (1 - lam) := by
        rw [← Real.rpow_one_add' hp1.le (by linarith : 1 + (-lam) ≠ 0)]; ring_nf
      have hp2r : p2 * p2 ^ (-lam) = p2 ^ (1 - lam) := by
        rw [← Real.rpow_one_add' hp2.le (by linarith : 1 + (-lam) ≠ 0)]; ring_nf
      have hr : p1 * ((biasEnergy F A + lam) * (p1 ^ (-lam) - 1)) +
          p2 * ((biasEnergy F A + lam) * (p2 ^ (-lam) - 1)) =
          (biasEnergy F A + lam) * (p1 ^ (1 - lam) + p2 ^ (1 - lam) - 1) := by
        calc p1 * ((biasEnergy F A + lam) * (p1 ^ (-lam) - 1)) +
              p2 * ((biasEnergy F A + lam) * (p2 ^ (-lam) - 1))
            = (biasEnergy F A + lam) * (p1 * p1 ^ (-lam) + p2 * p2 ^ (-lam) - (p1 + p2)) := by ring
          _ = (biasEnergy F A + lam) * (p1 ^ (1 - lam) + p2 ^ (1 - lam) - 1) := by
              rw [hp1r, hp2r, hp_sum]
      linarith
    have hlhs : p1 * (biasEnergy F A1 - biasEnergy F A) + p2 * (biasEnergy F A2 - biasEnergy F A) =
        p1 * biasEnergy F A1 + p2 * biasEnergy F A2 - biasEnergy F A := by
      have : (p1 + p2) * biasEnergy F A = biasEnergy F A := by rw [hp_sum, one_mul]
      linarith
    have hp2eq : p2 = 1 - p1 := by linarith
    have hconc := rpow_one_sub_add_le hp1 (by linarith) hlam0 hlam1
    have h2lam := two_rpow_sub_one_le hlam0 hlam1
    have hVnn : 0 ≤ biasEnergy F A + lam := by linarith [biasEnergy_nonneg F A]
    have hstep : (biasEnergy F A + lam) * (p1 ^ (1 - lam) + p2 ^ (1 - lam) - 1) ≤
        (biasEnergy F A + lam) * lam := by
      apply mul_le_mul_of_nonneg_left _ hVnn
      rw [hp2eq]; linarith
    linarith
  -- Frobenius norm bound
  have hfrob : frobNormSq (covMat F A) ≤ (n : ℝ) ^ 2 * lam * (biasEnergy F A + lam) := by
    unfold frobNormSq
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (covMat F A i j) ^ 2
        ≤ ∑ _j : Fin n, (n : ℝ) * (lam * (biasEnergy F A + lam)) := by
          apply Finset.sum_le_sum
          intro j _
          exact col_cov_sq_sum_le F hF A hA j (lam * (biasEnergy F A + lam))
            (mul_nonneg hlam0.le (by linarith [biasEnergy_nonneg F A])) hpart_V
      _ = (n : ℝ) ^ 2 * lam * (biasEnergy F A + lam) := by simp; ring
  -- Tail and operator norm bounds
  have htail : ∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 → ∀ x > 0,
      ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) /
        (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam)) :=
    fun u hu x hx => subgaussian_tail_of_part_ent hn lam hlam0 F A hA hpart_ent u hu x hx
  have hop : ∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 →
      ∑ i : Fin n, ∑ j : Fin n, u i * covMat F A i j * u j ≤ 2 * Real.exp 1 * (n : ℝ) * lam :=
    fun u hu => op_norm_of_subgaussian_tail hn lam hlam0 F A hA u (htail u hu)
  exact ⟨A, hA, hD, hfrob, hop, htail⟩

/-- **Lemma 2, Part 2 (Potential-Maximizing Concentrated Prior with `Ψ_0`)**:
    Maximizing `Ψ_0(A) = V(A) + λ ln(|A|/2^k)` yields `D(A) ≤ 1/λ`,
    `‖C‖_F^2 ≤ n^2 λ ln 2`, the operator norm bound, and the sub-Gaussian tail bound. -/
theorem lem_prior_part2 {k n : ℕ} (hn : 0 < n) (F : (Fin k → Bool) → (Fin n → ℝ))
    (hF : ∀ x j, F x j = 1 ∨ F x j = -1)
    {lam : ℝ} (hlam0 : 0 < lam) :
    ∃ A : Finset (Fin k → Bool), A.Nonempty ∧
      divKL A ≤ 1 / lam ∧
      frobNormSq (covMat F A) ≤ (n : ℝ) ^ 2 * lam * Real.log 2 ∧
      (∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 →
        ∑ i : Fin n, ∑ j : Fin n, u i * covMat F A i j * u j ≤ 2 * Real.exp 1 * (n : ℝ) * lam) ∧
      (∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 → ∀ x > 0,
        ((A.filter fun a => |∑ j : Fin n, u j * (F a j - meanVec F A j)| ≥ x).card : ℝ) /
          (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) := by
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
  have htail := fun u hu x hx => subgaussian_tail_of_part_ent hn lam hlam0 F A hA hpart_ent u hu x hx
  have hop := fun u hu => op_norm_of_subgaussian_tail hn lam hlam0 F A hA u (htail u hu)
  exact ⟨A, hA, hD, hfrob, hop, htail⟩

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
