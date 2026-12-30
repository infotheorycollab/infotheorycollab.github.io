import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy

/-!
# Lemma 3: Block-Grouping Fixed-to-All-Order Transfer

Formalizes Lemma 3 (`lem:block`) of `discrete-epi-subgroups-orders`:
if `δ_j(S_s) ≥ b_j - e` for all `s ≥ 1` and `1 ≤ j ≤ 2 J₀` (where `J₀ ≥ 2`, `e > 0`),
then simultaneously for all `n ≥ 1`,
`δ_n(X) ≥ b_n - (1 / (J₀ + 1) + 2 J₀ e) / n`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators
open GroupPMF

private lemma log_one_add_inv_ge (j : ℕ) (hj : 1 ≤ j) :
    1 / ((j : ℝ) + 1) ≤ Real.log (1 + 1 / (j : ℝ)) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have h1 : (0 : ℝ) < (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos h1
  have hinv : Real.log ((j : ℝ) / ((j : ℝ) + 1)) = -Real.log (1 + 1 / (j : ℝ)) := by
    have hEq : (1 : ℝ) + 1 / (j : ℝ) = ((j : ℝ) + 1) / (j : ℝ) := by field_simp [hjpos.ne']
    rw [hEq, Real.log_div (by positivity) hjpos.ne', Real.log_div hjpos.ne' (by positivity)]
    ring
  rw [hinv] at h
  have hsub : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by field_simp; ring
  linarith

private lemma mul_bSeq_le_half (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * bSeq n ≤ 1 / 2 := by
  unfold bSeq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1 : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos h1
  have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hnpos.ne']; ring
  rw [hsub] at h
  have hmul := mul_le_mul_of_nonneg_left h hnpos.le
  have hEq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hnpos.ne']
  linarith

/-- **Lemma 3 (Block-Grouping Fixed-to-All-Order Transfer)**:
    If every block sum `S_s` (`s ≥ 1`) satisfies `δ_j(S_s) ≥ b_j - e` for all
    `1 ≤ j ≤ 2 J₀` (`J₀ ≥ 2`, `e > 0`), then simultaneously for all `n ≥ 1`,
    `δ_n(X) ≥ b_n - (1 / (J₀ + 1) + 2 J₀ e) / n`. -/
theorem block_grouping_all_order {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : GroupPMF G) (hP : P.HasFiniteEntropy)
    (J₀ : ℕ) (hJ₀ : 2 ≤ J₀) (e : ℝ) (he : 0 < e)
    (hblock : ∀ s : ℕ, 1 ≤ s → ∀ j : ℕ, 1 ≤ j → j ≤ 2 * J₀ →
      (P.convPow s).deltaSeq j ≥ bSeq j - e) :
    ∀ n : ℕ, 1 ≤ n →
      P.deltaSeq n ≥ bSeq n - (1 / (n : ℝ)) * (1 / ((J₀ : ℝ) + 1) + 2 * (J₀ : ℝ) * e) := by
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  by_cases hlt : n < J₀
  · -- Case `1 ≤ n < J₀`: use `s = 1, j = n`
    have h1 := hblock 1 le_rfl n hn (by omega)
    rw [convPow_one] at h1
    have hle : (n : ℝ) ≤ 2 * (J₀ : ℝ) := by
      have : n ≤ 2 * J₀ := by omega
      exact_mod_cast this
    have hbound : e ≤ (1 / (n : ℝ)) * (1 / ((J₀ : ℝ) + 1) + 2 * (J₀ : ℝ) * e) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hnpos]
      have hpos1 : (0 : ℝ) < 1 / ((J₀ : ℝ) + 1) := by positivity
      nlinarith
    linarith
  · -- Case `n ≥ J₀`: set `s = n / J₀ ≥ 1` and `j = (n + s - 1) / s` (= ⌈n / s⌉)
    push Not at hlt
    let s : ℕ := n / J₀
    have hs1 : 1 ≤ s := Nat.div_pos hlt (by omega)
    have hspos : 0 < s := hs1
    let j : ℕ := (n + s - 1) / s
    have hjs_ge : n ≤ j * s := by
      have h1 : n + s - 1 < (j + 1) * s := by
        dsimp only [j]
        have := Nat.lt_div_mul_add hspos (a := n + s - 1)
        linarith
      have h2 : (j + 1) * s = j * s + s := Nat.succ_mul j s
      omega
    have hjs_lt : (j - 1) * s < n := by
      have hjpos : 1 ≤ j := by
        dsimp only [j]
        exact Nat.div_pos (by omega) hspos
      have h1 : j * s ≤ n + s - 1 := Nat.div_mul_le_self (n + s - 1) s
      have h2 : (j - 1) * s + s = j * s := by
        cases hjeq : j with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega
    have hJ0s_le : J₀ * s ≤ n := by
      dsimp only [s]
      rw [mul_comm]
      exact Nat.div_mul_le_self n J₀
    have hn_lt_J0s : n < J₀ * (s + 1) := by
      dsimp only [s]
      have := Nat.lt_div_mul_add (by omega : 0 < J₀) (a := n)
      linarith
    have hj_ge_J0 : J₀ ≤ j := by
      by_contra h
      push Not at h
      have : j * s < J₀ * s := Nat.mul_lt_mul_of_pos_right h hspos
      omega
    have hj_le_2J0 : j ≤ 2 * J₀ := by
      have h2s : J₀ * (s + 1) ≤ 2 * J₀ * s := by
        have : s + 1 ≤ 2 * s := by omega
        calc J₀ * (s + 1) ≤ J₀ * (2 * s) := Nat.mul_le_mul_left J₀ this
          _ = 2 * J₀ * s := by ring
      have : n < 2 * J₀ * s := lt_of_lt_of_le hn_lt_J0s h2s
      by_contra h
      push Not at h
      have hge : 2 * J₀ ≤ j - 1 := by omega
      have : 2 * J₀ * s ≤ (j - 1) * s := Nat.mul_le_mul_right s hge
      omega
    have hj1 : 1 ≤ j := by omega
    -- Telescoping sum of `δ_ℓ(P)` for `ℓ ∈ [j*s, (j+1)*s)`
    have htele : ∑ k ∈ Finset.range s, P.deltaSeq (j * s + k) = (P.convPow s).deltaSeq j := by
      have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, P.deltaSeq (j * s + k) =
          (P.convPow (j * s + m)).entropy - (P.convPow (j * s)).entropy := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          unfold deltaSeq
          rw [Nat.add_assoc]
          ring
      rw [hsum s]
      unfold deltaSeq
      rw [convPow_mul, convPow_mul]
      have h1 : s * (j + 1) = j * s + s := by ring
      have h2 : s * j = j * s := by ring
      rw [h1, h2]
    -- Since `δ_ℓ` is antitone and `j * s + k ≥ n`, `s * δ_n ≥ δ_j(S_s) ≥ b_j - e`
    have hs_delta : (s : ℝ) * P.deltaSeq n ≥ bSeq j - e := by
      have hle_sum : ∑ k ∈ Finset.range s, P.deltaSeq (j * s + k) ≤ (s : ℝ) * P.deltaSeq n := by
        calc ∑ k ∈ Finset.range s, P.deltaSeq (j * s + k)
            ≤ ∑ _k ∈ Finset.range s, P.deltaSeq n := by
              refine Finset.sum_le_sum fun k _ => deltaSeq_antitone P hP (by omega)
          _ = (s : ℝ) * P.deltaSeq n := by simp
      have hblk := hblock s hs1 j hj1 hj_le_2J0
      linarith [htele]
    -- Case split on `b_j ≥ e` vs `b_j < e`
    have hndelta : (n : ℝ) * P.deltaSeq n ≥ ((j : ℝ) - 1) * bSeq j - 2 * (J₀ : ℝ) * e := by
      have hsposR : (0 : ℝ) < s := by exact_mod_cast hspos
      have hjm1_lt_n_div_s : ((j : ℝ) - 1) < (n : ℝ) / (s : ℝ) := by
        rw [lt_div_iff₀ hsposR]
        have hcast : ((j - 1 : ℕ) : ℝ) * (s : ℝ) < (n : ℝ) := by exact_mod_cast hjs_lt
        rw [Nat.cast_sub hj1, Nat.cast_one] at hcast
        exact hcast
      have hjm1_le_2J0 : (j : ℝ) - 1 ≤ 2 * (J₀ : ℝ) := by
        have : j ≤ 2 * J₀ := hj_le_2J0
        have hcast : (j : ℝ) ≤ 2 * (J₀ : ℝ) := by exact_mod_cast this
        linarith
      by_cases hbe : e ≤ bSeq j
      · have h1 : ((j : ℝ) - 1) * (bSeq j - e) ≤ ((n : ℝ) / (s : ℝ)) * ((s : ℝ) * P.deltaSeq n) := by
          have hnonneg : 0 ≤ bSeq j - e := sub_nonneg.mpr hbe
          calc ((j : ℝ) - 1) * (bSeq j - e)
              ≤ ((n : ℝ) / (s : ℝ)) * (bSeq j - e) :=
                mul_le_mul_of_nonneg_right hjm1_lt_n_div_s.le hnonneg
            _ ≤ ((n : ℝ) / (s : ℝ)) * ((s : ℝ) * P.deltaSeq n) :=
                mul_le_mul_of_nonneg_left hs_delta (by positivity)
        have h2 : ((n : ℝ) / (s : ℝ)) * ((s : ℝ) * P.deltaSeq n) = (n : ℝ) * P.deltaSeq n := by
          field_simp [hsposR.ne']
        rw [h2] at h1
        nlinarith
      · push Not at hbe
        have hnonneg : 0 ≤ (n : ℝ) * P.deltaSeq n :=
          mul_nonneg hnpos.le (deltaSeq_nonneg P hP n)
        have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
          have : 2 ≤ j := le_trans hJ₀ hj_ge_J0
          have hcast : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
    -- Now use `b_j ≥ 1 / (2(j+1))` and `n b_n ≤ 1/2`
    have hbj : bSeq j ≥ 1 / (2 * ((j : ℝ) + 1)) := by
      unfold bSeq
      have hjposR : (0 : ℝ) < j := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)
      have hEq : ((j : ℝ) + 1) / (j : ℝ) = 1 + 1 / (j : ℝ) := by field_simp [hjposR.ne']
      rw [hEq]
      have hlog := log_one_add_inv_ge j hj1
      have hmul : (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) := by
        have hne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hjm1_nonneg : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have hcast : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hstep1 : ((j : ℝ) - 1) * bSeq j ≥ 1 / 2 - 1 / ((j : ℝ) + 1) := by
      have h1 : ((j : ℝ) - 1) * (1 / (2 * ((j : ℝ) + 1))) ≤ ((j : ℝ) - 1) * bSeq j :=
        mul_le_mul_of_nonneg_left hbj hjm1_nonneg
      have hEq : ((j : ℝ) - 1) * (1 / (2 * ((j : ℝ) + 1))) = 1 / 2 - 1 / ((j : ℝ) + 1) := by
        have hne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    have hstep2 : 1 / ((j : ℝ) + 1) ≤ 1 / ((J₀ : ℝ) + 1) := by
      have hcast : (J₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
        have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_J0
        linarith
      exact one_div_le_one_div_of_le (by positivity) hcast
    have hnbn := mul_bSeq_le_half n hn
    have hfinal : (n : ℝ) * P.deltaSeq n ≥ (n : ℝ) * bSeq n - 1 / ((J₀ : ℝ) + 1) - 2 * (J₀ : ℝ) * e := by
      linarith
    -- Divide by `n > 0`
    have hdiv := div_le_div_of_nonneg_right hfinal hnpos.le
    have hL : ((n : ℝ) * bSeq n - 1 / ((J₀ : ℝ) + 1) - 2 * (J₀ : ℝ) * e) / (n : ℝ) =
        bSeq n - (1 / (n : ℝ)) * (1 / ((J₀ : ℝ) + 1) + 2 * (J₀ : ℝ) * e) := by
      field_simp [hnpos.ne']
      ring
    have hR : ((n : ℝ) * P.deltaSeq n) / (n : ℝ) = P.deltaSeq n := by
      field_simp [hnpos.ne']
    linarith

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
