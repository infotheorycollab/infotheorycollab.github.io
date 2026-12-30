import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.PairEnergy

/-!
# Random-coding bound on the minimum pair energy (proof of Theorem 2(b))

`G(W) = max_Q -log₂ ∑_{x,x'} Q(x)Q(x') ∑_y √(W(y|x)W(y|x'))` and, for every `n ≥ 1`, `M ≥ 1`,
`min_C S(C) ≤ ((M-1)/2) 2^{-n G(W)}`.
-/

open scoped BigOperators
open Filter Topology Set

universe uα uβ

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

variable {α : Type uα} {β : Type uβ} [Fintype α] [Fintype β]

/-- `∑_{x,x'} Q(x)Q(x') ∑_y √(W(y|x)W(y|x'))`. -/
noncomputable def bhattQ (W : DMC α β) (Q : α → ℝ) : ℝ :=
  ∑ x, ∑ x', Q x * Q x' * ∑ b, Real.sqrt (W.trans x b * W.trans x' b)

/-- Gallager's zero-rate exponent `G(W) = max_Q E₀(1, Q)` (bits). -/
noncomputable def GW (W : DMC α β) : ℝ :=
  sSup ((fun Q => -Real.logb 2 (bhattQ W Q)) '' stdSimplex ℝ α)

lemma bhattQ_eq (W : DMC α β) (Q : α → ℝ) :
    bhattQ W Q = ∑ b, (∑ x, Q x * Real.sqrt (W.trans x b)) ^ 2 := by
  unfold bhattQ
  have hb : ∀ b, (∑ x, Q x * Real.sqrt (W.trans x b)) ^ 2 =
      ∑ x, ∑ x', Q x * Q x' * Real.sqrt (W.trans x b * W.trans x' b) := by
    intro b
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Real.sqrt_mul (W.nonneg _ _)]; ring
  simp_rw [hb]
  symm
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]

lemma bhattQ_pos (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {Q : α → ℝ}
    (hQ : Q ∈ stdSimplex ℝ α) : 0 < bhattQ W Q := by
  rw [bhattQ_eq]
  obtain ⟨b⟩ := ‹Nonempty β›
  obtain ⟨x, hx⟩ : ∃ x, 0 < Q x := by
    by_contra h; push Not at h
    have : ∑ x, Q x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith [hQ.2]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ b))
  apply pow_pos
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ => mul_nonneg (hQ.1 x)
    (Real.sqrt_nonneg _)) (Finset.mem_univ x))
  exact mul_pos hx (Real.sqrt_pos.mpr (hW _ _))

lemma exists_GW (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive) :
    ∃ Q ∈ stdSimplex ℝ α, -Real.logb 2 (bhattQ W Q) = GW W := by
  classical
  have hb : Continuous (bhattQ W) := by
    unfold bhattQ
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ =>
      (((continuous_apply x).mul (continuous_apply x')).mul continuous_const)
  have hcont : ContinuousOn (fun Q => -Real.logb 2 (bhattQ W Q)) (stdSimplex ℝ α) := by
    refine ContinuousOn.neg ?_
    show ContinuousOn (fun Q => Real.log (bhattQ W Q) / Real.log 2) _
    exact (hb.continuousOn.log fun Q hQ => (bhattQ_pos W hW hQ).ne').div_const _
  obtain ⟨x0⟩ := ‹Nonempty α›
  have hne : (stdSimplex ℝ α).Nonempty :=
    ⟨fun x => if x = x0 then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩
  obtain ⟨Q, hQ, hmax⟩ := (isCompact_stdSimplex ℝ α).exists_isMaxOn hne hcont
  refine ⟨Q, hQ, ?_⟩
  unfold GW
  refine (IsGreatest.csSup_eq ?_).symm
  exact ⟨⟨Q, hQ, rfl⟩, by rintro _ ⟨Q', hQ', rfl⟩; exact hmax hQ'⟩

/-- Minimum pair energy over codebooks of size `M`. -/
noncomputable def minS (W : DMC α β) [Nonempty α] (n M : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun C : Fin M → Fin n → α => pairEnergy W C)

lemma minS_le (W : DMC α β) [Nonempty α] {n M : ℕ} (C : Fin M → Fin n → α) :
    minS W n M ≤ pairEnergy W C := Finset.inf'_le _ (Finset.mem_univ C)

lemma exists_minS (W : DMC α β) [Nonempty α] (n M : ℕ) :
    ∃ C : Fin M → Fin n → α, pairEnergy W C = minS W n M := by
  obtain ⟨C, -, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun C : Fin M → Fin n → α => pairEnergy W C)
  exact ⟨C, hC.symm⟩

/-- Averaging identity: for `i ≠ j`, the `q`-average of the product Bhattacharyya
coefficient of two codewords is `bhattQ^n`. -/
lemma avg_bhatt (W : DMC α β) [DecidableEq α] {Q : α → ℝ} (hQ : ∑ x, Q x = 1) {n M : ℕ}
    {i j : Fin M} (hij : i ≠ j) :
    ∑ C : Fin M → Fin n → α, (∏ m, ∏ h, Q (C m h)) *
      ∏ h, ∑ b, Real.sqrt (W.trans (C i h) b * W.trans (C j h) b) = bhattQ W Q ^ n := by
  classical
  set q : (Fin n → α) → ℝ := fun u => ∏ h, Q (u h)
  have hq1 : ∑ u, q u = 1 := by
    simp only [q]; rw [← Fintype.prod_sum]; simp [hQ]
  set φ : (Fin n → β) → (Fin n → α) → ℝ := fun y u => ∏ h, Real.sqrt (W.trans (u h) (y h))
  have hbc : ∀ u v : Fin n → α, ∏ h, ∑ b, Real.sqrt (W.trans (u h) b * W.trans (v h) b) =
      ∑ y, φ y u * φ y v := by
    intro u v
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [φ]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ => Real.sqrt_mul (W.nonneg _ _) _
  simp_rw [hbc, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ y, ∑ C : Fin M → Fin n → α, (∏ m, q (C m)) * (φ y (C i) * φ y (C j)) =
      (∑ u, q u * φ y u) ^ 2 := by
    intro y
    set f : Fin M → (Fin n → α) → ℝ := fun m u =>
      q u * (if m = i then φ y u else if m = j then φ y u else 1)
    have hprod : ∀ C : Fin M → Fin n → α, (∏ m, q (C m)) * (φ y (C i) * φ y (C j)) =
        ∏ m, f m (C m) := by
      intro C
      simp only [f, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      rw [Finset.prod_eq_one (fun m hm => by
        have h1 := Finset.ne_of_mem_erase hm
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [h1, h2])]
      simp [Ne.symm hij]; ring
    simp_rw [hprod]
    rw [← Fintype.prod_sum]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    rw [Finset.prod_eq_one (fun m hm => by
      have h1 := Finset.ne_of_mem_erase hm
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      simp [f, h1, h2, hq1])]
    simp [f, Ne.symm hij]; ring
  have hrhs : ∀ y, (∑ u, q u * φ y u) = ∏ h, ∑ x, Q x * Real.sqrt (W.trans x (y h)) := by
    intro y
    simp only [q, φ]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
  have : ∀ y, ∑ C : Fin M → Fin n → α, (∏ m, ∏ h, Q (C m h)) * (φ y (C i) * φ y (C j)) =
      ∏ h, (∑ x, Q x * Real.sqrt (W.trans x (y h))) ^ 2 := by
    intro y; rw [Finset.prod_pow, ← hrhs]; exact hinner y
  simp_rw [this]
  have e : (∑ b, (∑ x, Q x * Real.sqrt (W.trans x b)) ^ 2) ^ n =
      ∏ _h : Fin n, ∑ b, (∑ x, Q x * Real.sqrt (W.trans x b)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [bhattQ_eq, e, Fintype.prod_sum] <;> rfl

/-- Random coding: `min_C S(C) ≤ ((M-1)/2) bhattQ(Q)^n` for any input law `Q`. -/
lemma minS_le_bhatt (W : DMC α β) [DecidableEq α] [Nonempty α] [Nonempty β] (hW : W.IsPositive)
    {Q : α → ℝ} (hQ : Q ∈ stdSimplex ℝ α) {n M : ℕ} [NeZero M] :
    minS W n M ≤ ((M : ℝ) - 1) / 2 * bhattQ W Q ^ n := by
  classical
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set ω : (Fin M → Fin n → α) → ℝ := fun C => ∏ m, ∏ h, Q (C m h)
  have hω0 : ∀ C, 0 ≤ ω C := fun C => Finset.prod_nonneg fun m _ =>
    Finset.prod_nonneg fun h _ => hQ.1 _
  have hq1 : ∑ u : Fin n → α, ∏ h, Q (u h) = 1 := by
    rw [← Fintype.prod_sum]; simp [hQ.2]
  have hω1 : ∑ C, ω C = 1 := by
    simp only [ω]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (u : Fin n → α) => ∏ h, Q (u h))]
    simp [hq1]
  -- min ≤ average
  have havg : minS W n M ≤ ∑ C, ω C * pairEnergy W C := by
    calc minS W n M = ∑ C, ω C * minS W n M := by rw [← Finset.sum_mul, hω1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (minS_le W C) (hω0 C)
  refine havg.trans ?_
  -- w ≤ product Bhattacharyya (s = 1/2)
  have hwb : ∀ u v : Fin n → α, chernoffCoeff W u v ≤
      ∏ h, ∑ b, Real.sqrt (W.trans (u h) b * W.trans (v h) b) := by
    intro u v
    refine (chernoffCoeff_le W hW u v (s := 1 / 2) ⟨by norm_num, by norm_num⟩).trans_eq ?_
    rw [chernoffFun_eq_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    unfold Zs
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.sqrt_mul (W.nonneg _ _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; norm_num
  unfold pairEnergy
  calc ∑ C, ω C * ((1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then chernoffCoeff W (C i) (C j) else 0)
      ≤ ∑ C, ω C * ((1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then
          ∏ h, ∑ b, Real.sqrt (W.trans (C i h) b * W.trans (C j h) b) else 0) := by
        refine Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
            fun j _ => ?_) (by positivity)) (hω0 C)
        split_ifs; exact hwb _ _; exact le_rfl
    _ = (1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then bhattQ W Q ^ n else 0 := by
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [← avg_bhatt W hQ.2 hij.ne, Finset.mul_sum]
          exact Finset.sum_congr rfl fun C _ => by simp only [ω]; ring
        · simp
    _ = ((M : ℝ) - 1) / 2 * bhattQ W Q ^ n := by
        have hcount : ∑ i : Fin M, ∑ j : Fin M, (if i < j then (1 : ℝ) else 0) =
            (M : ℝ) * ((M : ℝ) - 1) / 2 := by
          have h := sum_ne_eq_two_sum_lt (M := M) (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
          have hne : ∑ i : Fin M, ∑ j : Fin M, (if i ≠ j then (1 : ℝ) else 0) =
              (M : ℝ) * ((M : ℝ) - 1) := by
            have : ∀ i : Fin M, ∑ j : Fin M, (if i ≠ j then (1 : ℝ) else 0) = (M : ℝ) - 1 := by
              intro i
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, mul_one, Finset.filter_ne, Finset.card_erase_of_mem
                (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)), Nat.cast_one]
            simp_rw [this]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
        have : ∑ i : Fin M, ∑ j : Fin M, (if i < j then bhattQ W Q ^ n else 0) =
            (∑ i : Fin M, ∑ j : Fin M, (if i < j then (1 : ℝ) else 0)) * bhattQ W Q ^ n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [this, hcount]; field_simp

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
