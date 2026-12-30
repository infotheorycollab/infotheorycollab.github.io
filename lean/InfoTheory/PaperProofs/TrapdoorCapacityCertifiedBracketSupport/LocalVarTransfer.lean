import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarPin

/-!
# Abstract Entropy-Transfer, Coupling, and Zero-Pin Single-Cell Bounds (for Lemma 7)

This module proves the three analytic engines that close **Lemma 7 (`lem:localvar`)**:
1. `entropy_transfer_forward_lb` and `entropy_transfer_reverse_lb`: finite-alphabet MVT
   lower bounds on `H(Q_0 + ε v) - H(Q_0)` for forward (`0^{3L'} ↦ yInt`) and reverse
   (`yInt ↦ 0^{3L'}`) mass transfers, using `shannonEntropy_transfer_mvt`, `log2_add_le_linear`,
   and `neg_log2_jensen`.
2. `shannonEntropy_diff_le_of_coupling`: for any coupling `P` of `Q₁, Q₂ : ProbDist (Fin n → Bool)`,
   `|H(Q₁) - H(Q₂)| ≤ ∑ t : Fin n, binaryEntropy (Pr_P[Y₁ t ≠ Y₂ t])`.
3. `trapdoor_good_exit_prob_ge`: for `s ∈ {1, 2, 3}` and `u` placed at offset `L'` in `Fin (3 * L')`,
   the probability `Z_exit` that all `s` ones exit inside `[L', 2 * L')` is at least `1 - 4 * (1/2)^(L' - τ)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Abstract Forward & Reverse Entropy-Transfer Lower Bounds -/

/-- **Forward entropy-transfer lower bound** (the MVT step in Lemma 7, forward branch):
Given `Q₀ : ProbDist α`, disjoint injections `mkZero : Ext → α` and `mkPat : Ext → Int → α`,
weights `μ : Ext → ℝ` (`∑ e, μ e = b'`), `q : Int → ℝ` (`∑ y, q y = Z ≤ 1`),
`D, B₀ : Ext → ℝ`, `R : Int → ℝ`, `B_y : Ext → Int → ℝ`, and `ε ∈ (0, 1/2)`:
moving mass `ε * μ e * q y` from `mkZero e` to `mkPat e y` increases Shannon entropy by at least
`ε * b' * (∑ y, q y * (-log2 ((R y + ε) / (1 - ε)))) - (1 / Real.log 2) * (∑ e, ∑ y, B_y e y)`. -/
theorem entropy_transfer_forward_lb {α Ext Int : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ext] [DecidableEq Ext] [Fintype Int] [DecidableEq Int]
    (Q₀ : ProbDist α) (mkZero : Ext → α) (mkPat : Ext → Int → α)
    (hinjZ : Function.Injective mkZero)
    (hinjP : ∀ e₁ y₁ e₂ y₂, mkPat e₁ y₁ = mkPat e₂ y₂ → e₁ = e₂ ∧ y₁ = y₂)
    (hdisj : ∀ e₁ e₂ y, mkZero e₁ ≠ mkPat e₂ y)
    (μ D B₀ : Ext → ℝ) (q R : Int → ℝ) (B_y : Ext → Int → ℝ)
    (hμ_nn : ∀ e, 0 ≤ μ e) (hq_nn : ∀ y, 0 ≤ q y)
    (hZ_le : ∑ y : Int, q y ≤ 1)
    (hD_ge : ∀ e, μ e ≤ D e) (hB₀_nn : ∀ e, 0 ≤ B₀ e)
    (hR_nn : ∀ y, 0 ≤ R y) (hBy_nn : ∀ e y, 0 ≤ B_y e y)
    (hQ₀_zero : ∀ e, Q₀.pmf (mkZero e) = D e + B₀ e)
    (hQ₀_pat : ∀ e y, Q₀.pmf (mkPat e y) = R y * D e + B_y e y)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Z := ∑ y : Int, q y
    let v : α → ℝ := fun a =>
      (∑ e : Ext, if a = mkZero e then -(μ e * Z) else 0) +
      (∑ e : Ext, ∑ y : Int, if a = mkPat e y then μ e * q y else 0)
    have hv_sum : ∑ a : α, v a = 0 := by
      simp only [v, Finset.sum_add_distrib]
      have h1 : (∑ a : α, ∑ e : Ext, if a = mkZero e then -(μ e * Z) else 0) = -(∑ e : Ext, μ e * Z) := by
        rw [Finset.sum_comm]; simp [Finset.sum_neg_distrib]
      have h2 : (∑ a : α, ∑ e : Ext, ∑ y : Int, if a = mkPat e y then μ e * q y else 0) =
          ∑ e : Ext, ∑ y : Int, μ e * q y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by simp
      rw [h1, h2]
      have h3 : (∑ e : Ext, ∑ y : Int, μ e * q y) = ∑ e : Ext, μ e * Z := by
        refine Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum]
      linarith
    have hPε_nn : ∀ a : α, 0 ≤ Q₀.pmf a + ε * v a := by
      intro a
      by_cases hz : ∃ e : Ext, a = mkZero e
      · obtain ⟨e, rfl⟩ := hz
        have hv_e : v (mkZero e) = -(μ e * Z) := by
          dsimp only [v]
          have h1 : (∑ e' : Ext, if mkZero e = mkZero e' then -(μ e' * Z) else 0) = -(μ e * Z) := by
            rw [Finset.sum_eq_single e]
            · simp
            · intro e' _ hne; rw [if_neg (fun h => hne (hinjZ h).symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : (∑ e' : Ext, ∑ y : Int, if mkZero e = mkPat e' y then μ e' * q y else 0) = 0 :=
            Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun y _ => if_neg (hdisj e e' y)
          rw [h1, h2, add_zero]
        rw [hv_e, hQ₀_zero e]
        have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y _ => hq_nn y
        have hμZ_le : μ e * Z ≤ D e := by
          calc μ e * Z ≤ μ e * 1 := mul_le_mul_of_nonneg_left hZ_le (hμ_nn e)
            _ = μ e := mul_one _
            _ ≤ D e := hD_ge e
        have hD_nn : 0 ≤ D e := le_trans (hμ_nn e) (hD_ge e)
        nlinarith [hB₀_nn e]
      · have h1 : (∑ e : Ext, if a = mkZero e then -(μ e * Z) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (fun h => hz ⟨e, h⟩)
        have h2 : 0 ≤ ∑ e : Ext, ∑ y : Int, if a = mkPat e y then μ e * q y else 0 :=
          Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun y _ => by
            split_ifs; exact mul_nonneg (hμ_nn e) (hq_nn y); exact le_rfl
        have hv_nn : 0 ≤ v a := by dsimp only [v]; linarith
        linarith [Q₀.nonneg a, mul_nonneg (le_of_lt hε0) hv_nn]
    let Q_good : ProbDist α :=
      ⟨fun a => Q₀.pmf a + ε * v a, hPε_nn, by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, Q₀.sum_one]⟩
    ε * (∑ e : Ext, μ e) * (∑ y : Int, q y * (-log2 ((R y + ε) / (1 - ε)))) -
      (1 / Real.log 2) * (∑ e : Ext, ∑ y : Int, B_y e y) ≤
      shannonEntropy Q_good - shannonEntropy Q₀ := by
  intro Z v hv_sum hPε_nn Q_good
  obtain ⟨ξ, ⟨hξ0, hξε⟩, hmvt⟩ := shannonEntropy_transfer_mvt Q₀ v ε hε0 hv_sum hPε_nn
  -- Evaluate `v a` on `mkZero e`, `mkPat e y`, and elsewhere!
  have hv_zero : ∀ e : Ext, v (mkZero e) = -(μ e * Z) := fun e => by
    dsimp only [v]
    rw [Finset.sum_eq_single e (fun e' _ hne => if_neg (fun h => hne (hinjZ h).symm))
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun y _ => if_neg (hdisj e e' y)]
    simp
  have hv_pat : ∀ e : Ext, ∀ y : Int, v (mkPat e y) = μ e * q y := fun e y => by
    dsimp only [v]
    rw [Finset.sum_eq_zero fun e' _ => if_neg (fun h => hdisj e' e y h.symm)]
    rw [zero_add, Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; rw [if_neg (fun h => hne (hinjP e y e y' h).2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg (fun h => hne (hinjP e y e' y' h).1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_other : ∀ a : α, (∀ e, a ≠ mkZero e) → (∀ e y, a ≠ mkPat e y) → v a = 0 := fun a h1 h2 => by
    dsimp only [v]
    rw [Finset.sum_eq_zero fun e _ => if_neg (h1 e),
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun y _ => if_neg (h2 e y), add_zero]
  -- Rewrite the MVT sum as `∑ e, ∑ y, μ e * q y * log2 ((Q₀(mkZero e) - ξ μ e Z) / (Q₀(mkPat e y) + ξ μ e q y))`!
  have hsum_mvt : (∑ a : α, if v a ≠ 0 then -v a * log2 (Q₀.pmf a + ξ * v a) else 0) =
      ∑ e : Ext, ∑ y : Int,
        if μ e * q y ≠ 0 then
          μ e * q y * log2 ((Q₀.pmf (mkZero e) - ξ * (μ e * Z)) / (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)))
        else 0 := by
    -- Split `∑ a : α` into `mkZero e` terms and `mkPat e y` terms!
    have hsplit : ∀ a : α, (if v a ≠ 0 then -v a * log2 (Q₀.pmf a + ξ * v a) else 0) =
        (∑ e : Ext, if a = mkZero e ∧ v (mkZero e) ≠ 0 then
          -v (mkZero e) * log2 (Q₀.pmf (mkZero e) + ξ * v (mkZero e)) else 0) +
        (∑ e : Ext, ∑ y : Int, if a = mkPat e y ∧ v (mkPat e y) ≠ 0 then
          -v (mkPat e y) * log2 (Q₀.pmf (mkPat e y) + ξ * v (mkPat e y)) else 0) := by
      intro a
      by_cases hz : ∃ e : Ext, a = mkZero e
      · obtain ⟨e, rfl⟩ := hz
        rw [Finset.sum_eq_zero (fun e' _ => Finset.sum_eq_zero fun y' _ => if_neg (fun h => hdisj e e' y' h.1)), add_zero]
        rw [Finset.sum_eq_single e]
        · by_cases hv0 : v (mkZero e) ≠ 0 <;> simp [hv0]
        · intro e' _ hne; rw [if_neg (fun h => hne (hinjZ h.1).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hp : ∃ e : Ext, ∃ y : Int, a = mkPat e y
        · obtain ⟨e, y, rfl⟩ := hp
          rw [Finset.sum_eq_zero (fun e' _ => if_neg (fun h => hdisj e' e y h.1.symm)), zero_add]
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single y]
            · by_cases hv0 : v (mkPat e y) ≠ 0 <;> simp [hv0]
            · intro y' _ hne; rw [if_neg (fun h => hne (hinjP e y e y' h.1).2.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg (fun h => hne (hinjP e y e' y' h.1).1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hz hp
          rw [hv_other a hz hp, if_neg (by simp)]
          rw [Finset.sum_eq_zero (fun e _ => if_neg (fun h => hz e h.1)),
              Finset.sum_eq_zero (fun e _ => Finset.sum_eq_zero fun y _ => if_neg (fun h => hp e y h.1)), add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hZ_sum : (∑ a : α, ∑ e : Ext, if a = mkZero e ∧ v (mkZero e) ≠ 0 then
          -v (mkZero e) * log2 (Q₀.pmf (mkZero e) + ξ * v (mkZero e)) else 0) =
        ∑ e : Ext, ∑ y : Int,
          if μ e * q y ≠ 0 then μ e * q y * log2 (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (mkZero e) (fun a _ hne => if_neg (fun h => hne h.1))
            (fun h => absurd (Finset.mem_univ _) h)]
      rw [hv_zero e]
      by_cases hμ0 : μ e = 0
      · simp [hμ0]
      · have hZ_eq : (∑ y : Int, if μ e * q y ≠ 0 then μ e * q y * log2 (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) else 0) =
            μ e * Z * log2 (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) := by
          trans (∑ y : Int, μ e * q y * log2 (Q₀.pmf (mkZero e) - ξ * (μ e * Z)))
          · refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h : μ e * q y = 0 <;> simp [h]
          · rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hZ_eq]
        by_cases hZ0 : Z = 0
        · simp [hZ0]
        · have hne : -(μ e * Z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ0 hZ0)
          rw [if_pos ⟨rfl, hne⟩]; ring_nf
    have hP_sum : (∑ a : α, ∑ e : Ext, ∑ y : Int, if a = mkPat e y ∧ v (mkPat e y) ≠ 0 then
          -v (mkPat e y) * log2 (Q₀.pmf (mkPat e y) + ξ * v (mkPat e y)) else 0) =
        ∑ e : Ext, ∑ y : Int,
          if μ e * q y ≠ 0 then -(μ e * q y * log2 (Q₀.pmf (mkPat e y) + ξ * (μ e * q y))) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (mkPat e y) (fun a _ hne => if_neg (fun h => hne h.1))
            (fun h => absurd (Finset.mem_univ _) h)]
      rw [hv_pat e y]
      by_cases h : μ e * q y ≠ 0 <;> simp [h, neg_mul]
    rw [hZ_sum, hP_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : μ e * q y ≠ 0
    · rw [if_pos h, if_pos h, if_pos h]
      have hμ_pos : 0 < μ e := lt_of_le_of_ne (hμ_nn e) (fun heq => h (by rw [← heq, zero_mul]))
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq_nn y) (fun heq => h (by rw [← heq, mul_zero]))
      have hD_pos : 0 < D e := lt_of_lt_of_le hμ_pos (hD_ge e)
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y' _ => hq_nn y'
      have hμZ_le : μ e * Z ≤ D e := by
        calc μ e * Z ≤ μ e * 1 := mul_le_mul_of_nonneg_left hZ_le (hμ_nn e)
          _ = μ e := mul_one _
          _ ≤ D e := hD_ge e
      have hnum_pos : 0 < Q₀.pmf (mkZero e) - ξ * (μ e * Z) := by
        rw [hQ₀_zero e]; nlinarith [hB₀_nn e]
      have hden_pos : 0 < Q₀.pmf (mkPat e y) + ξ * (μ e * q y) := by
        rw [hQ₀_pat e y]; nlinarith [hR_nn y, hBy_nn e y, mul_pos hξ0 (mul_pos hμ_pos hq_pos)]
      have hlog_div : log2 ((Q₀.pmf (mkZero e) - ξ * (μ e * Z)) / (Q₀.pmf (mkPat e y) + ξ * (μ e * q y))) =
          log2 (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) - log2 (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) := by
        unfold log2; rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos), sub_div]
      rw [hlog_div]; ring
    · simp [h]
  -- Now lower-bound each `(e, y)` term using `log2_add_le_linear`!
  have hterm_lb : ∀ (e : Ext) (y : Int),
      μ e * q y * (-log2 ((R y + ε) / (1 - ε))) - (1 / (ε * Real.log 2)) * B_y e y ≤
      if μ e * q y ≠ 0 then
        μ e * q y * log2 ((Q₀.pmf (mkZero e) - ξ * (μ e * Z)) / (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)))
      else 0 := by
    intro e y
    by_cases h : μ e * q y ≠ 0
    · rw [if_pos h]
      have hμ_pos : 0 < μ e := lt_of_le_of_ne (hμ_nn e) (fun heq => h (by rw [← heq, zero_mul]))
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq_nn y) (fun heq => h (by rw [← heq, mul_zero]))
      have hD_pos : 0 < D e := lt_of_lt_of_le hμ_pos (hD_ge e)
      have hq_le1 : q y ≤ 1 := le_trans (Finset.single_le_sum (fun y' _ => hq_nn y') (Finset.mem_univ y)) hZ_le
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y' _ => hq_nn y'
      have hμZ_le : μ e * Z ≤ D e := by
        calc μ e * Z ≤ μ e * 1 := mul_le_mul_of_nonneg_left hZ_le (hμ_nn e)
          _ = μ e := mul_one _
          _ ≤ D e := hD_ge e
      have hμq_le_D : μ e * q y ≤ D e := by
        calc μ e * q y ≤ μ e * 1 := mul_le_mul_of_nonneg_left hq_le1 (hμ_nn e)
          _ = μ e := mul_one _
          _ ≤ D e := hD_ge e
      -- Bound `(Q₀(mkPat e y) + ξ μ e q y) / (Q₀(mkZero e) - ξ μ e Z) ≤ (R y + ε + B_y e y / D e) / (1 - ε)`!
      have hnum_ge : (1 - ε) * D e ≤ Q₀.pmf (mkZero e) - ξ * (μ e * Z) := by
        rw [hQ₀_zero e]; nlinarith [hB₀_nn e]
      have hden_le : Q₀.pmf (mkPat e y) + ξ * (μ e * q y) ≤ (R y + ε + B_y e y / D e) * D e := by
        rw [hQ₀_pat e y]
        have hdiv : B_y e y / D e * D e = B_y e y := div_mul_cancel₀ _ (ne_of_gt hD_pos)
        have hξ_le : ξ * (μ e * q y) ≤ ε * D e := by nlinarith
        linarith
      have hnum_pos : 0 < Q₀.pmf (mkZero e) - ξ * (μ e * Z) := lt_of_lt_of_le (mul_pos (by linarith) hD_pos) hnum_ge
      have hden_pos : 0 < Q₀.pmf (mkPat e y) + ξ * (μ e * q y) := by
        rw [hQ₀_pat e y]; nlinarith [hR_nn y, hBy_nn e y, mul_pos hξ0 (mul_pos hμ_pos hq_pos)]
      have hR_add_pos : 0 < R y + ε + B_y e y / D e := by
        have := hR_nn y; have := div_nonneg (hBy_nn e y) (le_of_lt hD_pos); linarith
      have hrat_le : (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) ≤
          (R y + ε + B_y e y / D e) / (1 - ε) := by
        have h1 : (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) - ξ * (μ e * Z)) ≤
            ((R y + ε + B_y e y / D e) * D e) / ((1 - ε) * D e) :=
          div_le_div₀ (mul_nonneg (le_of_lt hR_add_pos) (le_of_lt hD_pos)) hden_le (mul_pos (by linarith) hD_pos) hnum_ge
        rwa [mul_div_mul_right _ _ (ne_of_gt hD_pos)] at h1
      have hlog_mono : log2 ((Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) - ξ * (μ e * Z))) ≤
          log2 ((R y + ε + B_y e y / D e) / (1 - ε)) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hden_pos hnum_pos) hrat_le)
          (le_of_lt (Real.log_pos (by norm_num)))
      have hlog_inv : log2 ((Q₀.pmf (mkZero e) - ξ * (μ e * Z)) / (Q₀.pmf (mkPat e y) + ξ * (μ e * q y))) =
          -log2 ((Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) - ξ * (μ e * Z))) := by
        unfold log2
        rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos),
            Real.log_div (ne_of_gt hden_pos) (ne_of_gt hnum_pos)]
        ring
      have hlog_lin := log2_add_le_linear (hR_nn y) hε0 (div_nonneg (hBy_nn e y) (le_of_lt hD_pos))
      have hlog_sub : log2 ((R y + ε + B_y e y / D e) / (1 - ε)) - log2 ((R y + ε) / (1 - ε)) =
          log2 (R y + ε + B_y e y / D e) - log2 (R y + ε) := by
        unfold log2
        rw [Real.log_div (ne_of_gt hR_add_pos) (ne_of_gt (by linarith)),
            Real.log_div (ne_of_gt (by linarith [hR_nn y])) (ne_of_gt (by linarith))]
        ring
      have hBy_term : μ e * q y * (B_y e y / D e / (ε * Real.log 2)) ≤ (1 / (ε * Real.log 2)) * B_y e y := by
        have hrew : μ e * q y * (B_y e y / D e / (ε * Real.log 2)) =
            (μ e * q y / D e) * ((1 / (ε * Real.log 2)) * B_y e y) := by ring
        rw [hrew]
        have h1 : μ e * q y / D e ≤ 1 := (div_le_one hD_pos).mpr hμq_le_D
        have hnn2 : 0 ≤ (1 / (ε * Real.log 2)) * B_y e y :=
          mul_nonneg (div_nonneg zero_le_one (mul_nonneg (le_of_lt hε0) (le_of_lt (Real.log_pos (by norm_num))))) (hBy_nn e y)
        nlinarith
      rw [hlog_inv]
      have hcomb : -log2 ((R y + ε) / (1 - ε)) - B_y e y / D e / (ε * Real.log 2) ≤
          -log2 ((Q₀.pmf (mkPat e y) + ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) - ξ * (μ e * Z))) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (hμ_nn e) (hq_nn y))
      linarith
    · push_neg at h
      rw [if_neg (not_not.mpr h), h, zero_mul, zero_sub]
      have hnn : 0 ≤ (1 / (ε * Real.log 2)) * B_y e y :=
        mul_nonneg (div_nonneg zero_le_one (mul_nonneg (le_of_lt hε0) (le_of_lt (Real.log_pos (by norm_num))))) (hBy_nn e y)
      linarith
  -- Sum `hterm_lb` over `e` and `y` and multiply by `ε`!
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => hterm_lb e y
  have hmvt' : (shannonEntropy Q_good - shannonEntropy Q₀) / ε =
      ∑ e : Ext, ∑ y : Int,
        if μ e * q y ≠ 0 then
          μ e * q y * log2 ((Q₀.pmf (mkZero e) - ξ * (μ e * Z)) / (Q₀.pmf (mkPat e y) + ξ * (μ e * q y)))
        else 0 := by
    rw [← hsum_mvt]
    convert hmvt using 1
    refine Finset.sum_congr rfl fun a _ => by by_cases h : v a = 0 <;> simp [h]
  rw [← hmvt'] at hsum_lb
  have hlhs_eq : (∑ e : Ext, ∑ y : Int, (μ e * q y * (-log2 ((R y + ε) / (1 - ε))) - (1 / (ε * Real.log 2)) * B_y e y)) =
      (∑ e : Ext, μ e) * (∑ y : Int, q y * (-log2 ((R y + ε) / (1 - ε)))) -
      (1 / (ε * Real.log 2)) * (∑ e : Ext, ∑ y : Int, B_y e y) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs_eq] at hsum_lb
  have hmul_ε := mul_le_mul_of_nonneg_left hsum_lb (le_of_lt hε0)
  have hdiv_cancel : ε * ((shannonEntropy Q_good - shannonEntropy Q₀) / ε) =
      shannonEntropy Q_good - shannonEntropy Q₀ := mul_div_cancel₀ _ (ne_of_gt hε0)
  have hε_log : ε * (1 / (ε * Real.log 2)) = 1 / Real.log 2 := by
    field_simp [ne_of_gt hε0, ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  rw [hdiv_cancel, mul_sub, ← mul_assoc, ← mul_assoc, hε_log] at hmul_ε
  exact hmul_ε

/-- **Reverse entropy-transfer lower bound** (the MVT + Jensen step in Lemma 7, reverse branch):
Given `a_u > 0`, `μ e ≤ a_u * D e`, `μ e * q y ≤ R y * D e`, `∑ e, μ e = b' > 0`, `R y > 0`:
moving mass `ε * μ e * q y` from `mkPat e y` to `mkZero e` increases Shannon entropy by at least
`ε * b' * (∑ y, q y * log2 ((1 - ε) * R y) - Z * log2 (1 + ε * a_u + (a_u / b') * ∑ e, B₀ e))`. -/
theorem entropy_transfer_reverse_lb {α Ext Int : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ext] [DecidableEq Ext] [Fintype Int] [DecidableEq Int]
    (Q₀ : ProbDist α) (mkZero : Ext → α) (mkPat : Ext → Int → α)
    (hinjZ : Function.Injective mkZero)
    (hinjP : ∀ e₁ y₁ e₂ y₂, mkPat e₁ y₁ = mkPat e₂ y₂ → e₁ = e₂ ∧ y₁ = y₂)
    (hdisj : ∀ e₁ e₂ y, mkZero e₁ ≠ mkPat e₂ y)
    (a_u : ℝ) (ha_u : 0 < a_u)
    (μ D B₀ : Ext → ℝ) (q R : Int → ℝ) (B_y : Ext → Int → ℝ)
    (hμ_nn : ∀ e, 0 ≤ μ e) (hq_nn : ∀ y, 0 ≤ q y)
    (hb'_pos : 0 < ∑ e : Ext, μ e)
    (hZ_le : ∑ y : Int, q y ≤ 1)
    (hD_ge : ∀ e, μ e ≤ a_u * D e) (hB₀_nn : ∀ e, 0 ≤ B₀ e)
    (hR_pos : ∀ y, 0 < R y) (hBy_nn : ∀ e y, 0 ≤ B_y e y)
    (hpat_le : ∀ e y, μ e * q y ≤ R y * D e)
    (hQ₀_zero : ∀ e, Q₀.pmf (mkZero e) = D e + B₀ e)
    (hQ₀_pat : ∀ e y, Q₀.pmf (mkPat e y) = R y * D e + B_y e y)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Z := ∑ y : Int, q y
    let b' := ∑ e : Ext, μ e
    let v : α → ℝ := fun a =>
      (∑ e : Ext, if a = mkZero e then μ e * Z else 0) +
      (∑ e : Ext, ∑ y : Int, if a = mkPat e y then -(μ e * q y) else 0)
    have hv_sum : ∑ a : α, v a = 0 := by
      simp only [v, Finset.sum_add_distrib]
      have h1 : (∑ a : α, ∑ e : Ext, if a = mkZero e then μ e * Z else 0) = ∑ e : Ext, μ e * Z := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => by simp
      have h2 : (∑ a : α, ∑ e : Ext, ∑ y : Int, if a = mkPat e y then -(μ e * q y) else 0) =
          -(∑ e : Ext, ∑ y : Int, μ e * q y) := by
        rw [Finset.sum_comm]
        trans (∑ e : Ext, ∑ y : Int, -(μ e * q y))
        · refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by simp
        · simp_rw [Finset.sum_neg_distrib]
      rw [h1, h2]
      have h3 : (∑ e : Ext, ∑ y : Int, μ e * q y) = ∑ e : Ext, μ e * Z := by
        refine Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum]
      linarith
    have hPε_nn : ∀ a : α, 0 ≤ Q₀.pmf a + ε * v a := by
      intro a
      by_cases hp : ∃ e : Ext, ∃ y : Int, a = mkPat e y
      · obtain ⟨e, y, rfl⟩ := hp
        have hv_ey : v (mkPat e y) = -(μ e * q y) := by
          dsimp only [v]
          rw [Finset.sum_eq_zero fun e' _ => if_neg (fun h => hdisj e' e y h.symm), zero_add]
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hne; rw [if_neg (fun h => hne (hinjP e y e y' h).2.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg (fun h => hne (hinjP e y e' y' h).1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hv_ey, hQ₀_pat e y]
        have hD_nn : 0 ≤ D e := by nlinarith [hμ_nn e, hD_ge e]
        nlinarith [hpat_le e y, hBy_nn e y, mul_nonneg (le_of_lt (hR_pos y)) hD_nn]
      · push_neg at hp
        have h2 : (∑ e : Ext, ∑ y : Int, if a = mkPat e y then -(μ e * q y) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun y _ => if_neg (hp e y)
        have h1 : 0 ≤ ∑ e : Ext, if a = mkZero e then μ e * Z else 0 :=
          Finset.sum_nonneg fun e _ => by split_ifs; exact mul_nonneg (hμ_nn e) (Finset.sum_nonneg fun y _ => hq_nn y); exact le_rfl
        have hv_nn : 0 ≤ v a := by dsimp only [v]; linarith
        linarith [Q₀.nonneg a, mul_nonneg (le_of_lt hε0) hv_nn]
    let Q_good : ProbDist α :=
      ⟨fun a => Q₀.pmf a + ε * v a, hPε_nn, by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, Q₀.sum_one]⟩
    ε * b' * ((∑ y : Int, q y * log2 ((1 - ε) * R y)) -
      Z * log2 (1 + ε * a_u + (a_u / b') * (∑ e : Ext, B₀ e))) ≤
      shannonEntropy Q_good - shannonEntropy Q₀ := by
  intro Z b' v hv_sum hPε_nn Q_good
  obtain ⟨ξ, ⟨hξ0, hξε⟩, hmvt⟩ := shannonEntropy_transfer_mvt Q₀ v ε hε0 hv_sum hPε_nn
  have hv_zero : ∀ e : Ext, v (mkZero e) = μ e * Z := fun e => by
    dsimp only [v]
    rw [Finset.sum_eq_single e (fun e' _ hne => if_neg (fun h => hne (hinjZ h).symm))
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun y _ => if_neg (hdisj e e' y)]
    simp
  have hv_pat : ∀ e : Ext, ∀ y : Int, v (mkPat e y) = -(μ e * q y) := fun e y => by
    dsimp only [v]
    rw [Finset.sum_eq_zero fun e' _ => if_neg (fun h => hdisj e' e y h.symm), zero_add]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; rw [if_neg (fun h => hne (hinjP e y e y' h).2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg (fun h => hne (hinjP e y e' y' h).1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_other : ∀ a : α, (∀ e, a ≠ mkZero e) → (∀ e y, a ≠ mkPat e y) → v a = 0 := fun a h1 h2 => by
    dsimp only [v]
    rw [Finset.sum_eq_zero fun e _ => if_neg (h1 e),
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun y _ => if_neg (h2 e y), add_zero]
  have hsum_mvt : (∑ a : α, if v a ≠ 0 then -v a * log2 (Q₀.pmf a + ξ * v a) else 0) =
      ∑ e : Ext, ∑ y : Int,
        if μ e * q y ≠ 0 then
          μ e * q y * log2 ((Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z)))
        else 0 := by
    have hsplit : ∀ a : α, (if v a ≠ 0 then -v a * log2 (Q₀.pmf a + ξ * v a) else 0) =
        (∑ e : Ext, if a = mkZero e ∧ v (mkZero e) ≠ 0 then
          -v (mkZero e) * log2 (Q₀.pmf (mkZero e) + ξ * v (mkZero e)) else 0) +
        (∑ e : Ext, ∑ y : Int, if a = mkPat e y ∧ v (mkPat e y) ≠ 0 then
          -v (mkPat e y) * log2 (Q₀.pmf (mkPat e y) + ξ * v (mkPat e y)) else 0) := by
      intro a
      by_cases hz : ∃ e : Ext, a = mkZero e
      · obtain ⟨e, rfl⟩ := hz
        rw [Finset.sum_eq_zero (fun e' _ => Finset.sum_eq_zero fun y' _ => if_neg (fun h => hdisj e e' y' h.1)), add_zero]
        rw [Finset.sum_eq_single e]
        · by_cases hv0 : v (mkZero e) ≠ 0 <;> simp [hv0]
        · intro e' _ hne; rw [if_neg (fun h => hne (hinjZ h.1).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hp : ∃ e : Ext, ∃ y : Int, a = mkPat e y
        · obtain ⟨e, y, rfl⟩ := hp
          rw [Finset.sum_eq_zero (fun e' _ => if_neg (fun h => hdisj e' e y h.1.symm)), zero_add]
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single y]
            · by_cases hv0 : v (mkPat e y) ≠ 0 <;> simp [hv0]
            · intro y' _ hne; rw [if_neg (fun h => hne (hinjP e y e y' h.1).2.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg (fun h => hne (hinjP e y e' y' h.1).1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hz hp
          rw [hv_other a hz hp, if_neg (by simp)]
          rw [Finset.sum_eq_zero (fun e _ => if_neg (fun h => hz e h.1)),
              Finset.sum_eq_zero (fun e _ => Finset.sum_eq_zero fun y _ => if_neg (fun h => hp e y h.1)), add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hZ_sum : (∑ a : α, ∑ e : Ext, if a = mkZero e ∧ v (mkZero e) ≠ 0 then
          -v (mkZero e) * log2 (Q₀.pmf (mkZero e) + ξ * v (mkZero e)) else 0) =
        ∑ e : Ext, ∑ y : Int,
          if μ e * q y ≠ 0 then -(μ e * q y * log2 (Q₀.pmf (mkZero e) + ξ * (μ e * Z))) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (mkZero e) (fun a _ hne => if_neg (fun h => hne h.1))
            (fun h => absurd (Finset.mem_univ _) h)]
      rw [hv_zero e]
      by_cases hμ0 : μ e = 0
      · simp [hμ0]
      · have hZ_eq : (∑ y : Int, if μ e * q y ≠ 0 then -(μ e * q y * log2 (Q₀.pmf (mkZero e) + ξ * (μ e * Z))) else 0) =
            -(μ e * Z * log2 (Q₀.pmf (mkZero e) + ξ * (μ e * Z))) := by
          trans (∑ y : Int, -(μ e * q y * log2 (Q₀.pmf (mkZero e) + ξ * (μ e * Z))))
          · refine Finset.sum_congr rfl fun y _ => by by_cases h : μ e * q y = 0 <;> simp [h]
          · rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hZ_eq]
        by_cases hZ0 : Z = 0
        · simp [hZ0]
        · have hne : μ e * Z ≠ 0 := mul_ne_zero hμ0 hZ0
          rw [if_pos ⟨rfl, hne⟩]; ring
    have hP_sum : (∑ a : α, ∑ e : Ext, ∑ y : Int, if a = mkPat e y ∧ v (mkPat e y) ≠ 0 then
          -v (mkPat e y) * log2 (Q₀.pmf (mkPat e y) + ξ * v (mkPat e y)) else 0) =
        ∑ e : Ext, ∑ y : Int,
          if μ e * q y ≠ 0 then μ e * q y * log2 (Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (mkPat e y) (fun a _ hne => if_neg (fun h => hne h.1))
            (fun h => absurd (Finset.mem_univ _) h)]
      rw [hv_pat e y]
      by_cases h : μ e * q y ≠ 0
      · rw [if_pos ⟨rfl, neg_ne_zero.mpr h⟩, if_pos h]; ring_nf
      · rw [if_neg (by simp [not_not.mp h]), if_neg h]
    rw [hZ_sum, hP_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : μ e * q y ≠ 0
    · rw [if_pos h, if_pos h, if_pos h]
      have hμ_pos : 0 < μ e := lt_of_le_of_ne (hμ_nn e) (fun heq => h (by rw [← heq, zero_mul]))
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq_nn y) (fun heq => h (by rw [← heq, mul_zero]))
      have hD_pos : 0 < D e := by nlinarith [hD_ge e]
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y' _ => hq_nn y'
      have hnum_pos : 0 < Q₀.pmf (mkPat e y) - ξ * (μ e * q y) := by
        rw [hQ₀_pat e y]; nlinarith [hpat_le e y, hBy_nn e y, mul_pos (hR_pos y) hD_pos]
      have hden_pos : 0 < Q₀.pmf (mkZero e) + ξ * (μ e * Z) := by
        rw [hQ₀_zero e]; nlinarith [hB₀_nn e, mul_nonneg (le_of_lt hξ0) (mul_nonneg (hμ_nn e) hZ_nn)]
      have hlog_div : log2 ((Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z))) =
          log2 (Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) - log2 (Q₀.pmf (mkZero e) + ξ * (μ e * Z)) := by
        unfold log2; rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos), sub_div]
      rw [hlog_div]; ring
    · simp [h]
  -- Pointwise lower bound on each `(e, y)` term:
  -- `((Q₀(mkPat e y) - ξ μ e q y) / (Q₀(mkZero e) + ξ μ e Z)) ≥ ((1 - ε) * R y) / (1 + ε * a_u + B₀ e / D e)`!
  let x_den : Ext → ℝ := fun e => if 0 < μ e then 1 + ε * a_u + B₀ e / D e else 1
  have hx_pos : ∀ e : Ext, 0 < x_den e := fun e => by
    dsimp only [x_den]; split_ifs with h
    · have hD_pos : 0 < D e := by nlinarith [hD_ge e]
      have h1 : 0 ≤ B₀ e / D e := div_nonneg (hB₀_nn e) (le_of_lt hD_pos)
      nlinarith [mul_pos hε0 ha_u]
    · norm_num
  have hterm_lb : ∀ (e : Ext) (y : Int),
      μ e * q y * (log2 ((1 - ε) * R y) - log2 (x_den e)) ≤
      if μ e * q y ≠ 0 then
        μ e * q y * log2 ((Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z)))
      else 0 := by
    intro e y
    by_cases h : μ e * q y ≠ 0
    · rw [if_pos h]
      have hμ_pos : 0 < μ e := lt_of_le_of_ne (hμ_nn e) (fun heq => h (by rw [← heq, zero_mul]))
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq_nn y) (fun heq => h (by rw [← heq, mul_zero]))
      have hD_pos : 0 < D e := by nlinarith [hD_ge e]
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y' _ => hq_nn y'
      have hxd : x_den e = 1 + ε * a_u + B₀ e / D e := by simp [x_den, hμ_pos]
      have hnum_ge : (1 - ε) * R y * D e ≤ Q₀.pmf (mkPat e y) - ξ * (μ e * q y) := by
        rw [hQ₀_pat e y]
        have h1 : ξ * (μ e * q y) ≤ ε * (R y * D e) := by
          have h2 : ξ * (μ e * q y) ≤ ε * (μ e * q y) :=
            mul_le_mul_of_nonneg_right (le_of_lt hξε) (mul_nonneg (hμ_nn e) (hq_nn y))
          have h3 : ε * (μ e * q y) ≤ ε * (R y * D e) :=
            mul_le_mul_of_nonneg_left (hpat_le e y) (le_of_lt hε0)
          linarith
        linarith [hBy_nn e y]
      have hden_le : Q₀.pmf (mkZero e) + ξ * (μ e * Z) ≤ x_den e * D e := by
        rw [hQ₀_zero e, hxd]
        have hdiv : B₀ e / D e * D e = B₀ e := div_mul_cancel₀ _ (ne_of_gt hD_pos)
        have hμZ_le : μ e * Z ≤ a_u * D e := by
          calc μ e * Z ≤ μ e * 1 := mul_le_mul_of_nonneg_left hZ_le (hμ_nn e)
            _ = μ e := mul_one _
            _ ≤ a_u * D e := hD_ge e
        have hξ_le : ξ * (μ e * Z) ≤ ε * a_u * D e := by
          calc ξ * (μ e * Z) ≤ ε * (μ e * Z) := mul_le_mul_of_nonneg_right (le_of_lt hξε) (mul_nonneg (hμ_nn e) hZ_nn)
            _ ≤ ε * (a_u * D e) := mul_le_mul_of_nonneg_left hμZ_le (le_of_lt hε0)
            _ = ε * a_u * D e := by ring
        linarith
      have hden_pos : 0 < Q₀.pmf (mkZero e) + ξ * (μ e * Z) := by
        rw [hQ₀_zero e]; nlinarith [hB₀_nn e, mul_nonneg (le_of_lt hξ0) (mul_nonneg (hμ_nn e) hZ_nn)]
      have hrat_ge : ((1 - ε) * R y) / x_den e ≤
          (Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z)) := by
        have hnum_nn : 0 ≤ Q₀.pmf (mkPat e y) - ξ * (μ e * q y) :=
          le_trans (mul_nonneg (mul_nonneg (by linarith) (le_of_lt (hR_pos y))) (le_of_lt hD_pos)) hnum_ge
        have h1 : ((1 - ε) * R y * D e) / (x_den e * D e) ≤
            (Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z)) :=
          div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
        rwa [mul_div_mul_right _ _ (ne_of_gt hD_pos)] at h1
      have hlog_mono : log2 (((1 - ε) * R y) / x_den e) ≤
          log2 ((Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z))) := by
        unfold log2
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (mul_pos (by linarith) (hR_pos y)) (hx_pos e)) hrat_ge)
          (le_of_lt (Real.log_pos (by norm_num)))
      have hlog_sub : log2 (((1 - ε) * R y) / x_den e) = log2 ((1 - ε) * R y) - log2 (x_den e) := by
        unfold log2
        rw [Real.log_div (ne_of_gt (mul_pos (by linarith) (hR_pos y))) (ne_of_gt (hx_pos e)), sub_div]
      rw [← hlog_sub]
      exact mul_le_mul_of_nonneg_left hlog_mono (mul_nonneg (hμ_nn e) (hq_nn y))
    · push_neg at h; rw [if_neg (not_not.mpr h), h, zero_mul]
  -- Sum over `e, y` and apply `neg_log2_jensen` to `e ↦ x_den e` under weights `p e = μ e / b'`!
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => hterm_lb e y
  have hmvt' : (shannonEntropy Q_good - shannonEntropy Q₀) / ε =
      ∑ e : Ext, ∑ y : Int,
        if μ e * q y ≠ 0 then
          μ e * q y * log2 ((Q₀.pmf (mkPat e y) - ξ * (μ e * q y)) / (Q₀.pmf (mkZero e) + ξ * (μ e * Z)))
        else 0 := by
    rw [← hsum_mvt]
    convert hmvt using 1
    refine Finset.sum_congr rfl fun a _ => by by_cases h : v a = 0 <;> simp [h]
  rw [← hmvt'] at hsum_lb
  have hjensen := neg_log2_jensen (fun e => μ e / b') x_den
    (fun e => div_nonneg (hμ_nn e) (le_of_lt hb'_pos))
    (by rw [← Finset.sum_div, div_self (ne_of_gt hb'_pos)])
    hx_pos
  have hexp_le : (∑ e : Ext, (μ e / b') * x_den e) ≤ 1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e := by
    have hpt : ∀ e : Ext, (μ e / b') * x_den e ≤ (μ e / b') * (1 + ε * a_u) + (a_u / b') * B₀ e := by
      intro e; dsimp only [x_den]; split_ifs with hμ_pos
      · have hD_pos : 0 < D e := by nlinarith [hD_ge e]
        have hrat : μ e / D e ≤ a_u := (div_le_iff₀ hD_pos).mpr (hD_ge e)
        have hrew : (μ e / b') * (1 + ε * a_u + B₀ e / D e) =
            (μ e / b') * (1 + ε * a_u) + (μ e / D e) * (B₀ e / b') := by ring
        rw [hrew]
        have h2 : (μ e / D e) * (B₀ e / b') ≤ a_u * (B₀ e / b') :=
          mul_le_mul_of_nonneg_right hrat (div_nonneg (hB₀_nn e) (le_of_lt hb'_pos))
        have h3 : a_u * (B₀ e / b') = (a_u / b') * B₀ e := by ring
        linarith
      · have hμ0 : μ e = 0 := le_antisymm (not_lt.mp hμ_pos) (hμ_nn e)
        rw [hμ0]; simp only [zero_div, zero_mul, zero_add]
        exact mul_nonneg (div_nonneg (le_of_lt ha_u) (le_of_lt hb'_pos)) (hB₀_nn e)
    calc (∑ e : Ext, (μ e / b') * x_den e)
        ≤ ∑ e : Ext, ((μ e / b') * (1 + ε * a_u) + (a_u / b') * B₀ e) :=
          Finset.sum_le_sum fun e _ => hpt e
      _ = (∑ e : Ext, μ e / b') * (1 + ε * a_u) + (a_u / b') * ∑ e : Ext, B₀ e := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = 1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e := by
          rw [← Finset.sum_div, div_self (ne_of_gt hb'_pos), one_mul]
  have hlog_exp : log2 (∑ e : Ext, (μ e / b') * x_den e) ≤
      log2 (1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e) := by
    have hS_pos : 0 < ∑ e : Ext, (μ e / b') * x_den e := by
      have hex : ∃ e : Ext, 0 < μ e := by
        by_contra hall; push_neg at hall
        have h0 : ∑ e : Ext, μ e ≤ 0 := Finset.sum_nonpos fun e _ => hall e
        linarith
      obtain ⟨e₀, he₀⟩ := hex
      calc 0 < (μ e₀ / b') * x_den e₀ := mul_pos (div_pos he₀ hb'_pos) (hx_pos e₀)
        _ ≤ ∑ e : Ext, (μ e / b') * x_den e :=
          Finset.single_le_sum (f := fun e => (μ e / b') * x_den e)
            (fun e _ => mul_nonneg (div_nonneg (hμ_nn e) (le_of_lt hb'_pos)) (le_of_lt (hx_pos e)))
            (Finset.mem_univ e₀)
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hS_pos hexp_le) (le_of_lt (Real.log_pos (by norm_num)))
  have hden_bound : -b' * log2 (1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e) ≤
      ∑ e : Ext, -(μ e * log2 (x_den e)) := by
    have h1 : -log2 (1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e) ≤
        ∑ e : Ext, (μ e / b') * (-log2 (x_den e)) := le_trans (neg_le_neg hlog_exp) hjensen
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hb'_pos)
    have hrhs : b' * ∑ e : Ext, (μ e / b') * (-log2 (x_den e)) = ∑ e : Ext, -(μ e * log2 (x_den e)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      have : b' * (μ e / b') = μ e := mul_div_cancel₀ _ (ne_of_gt hb'_pos)
      calc b' * (μ e / b' * -log2 (x_den e)) = (b' * (μ e / b')) * (-log2 (x_den e)) := by ring
        _ = -(μ e * log2 (x_den e)) := by rw [this]; ring
    linarith
  have hlhs_rew : (∑ e : Ext, ∑ y : Int, μ e * q y * (log2 ((1 - ε) * R y) - log2 (x_den e))) =
      b' * (∑ y : Int, q y * log2 ((1 - ε) * R y)) + Z * (∑ e : Ext, -(μ e * log2 (x_den e))) := by
    trans ((∑ e : Ext, ∑ y : Int, μ e * q y * log2 ((1 - ε) * R y)) +
        (∑ e : Ext, ∑ y : Int, -(μ e * q y * log2 (x_den e))))
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    · congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun y _ => hq_nn y
  have hcomb : b' * ((∑ y : Int, q y * log2 ((1 - ε) * R y)) -
        Z * log2 (1 + ε * a_u + (a_u / b') * ∑ e : Ext, B₀ e)) ≤
      (shannonEntropy Q_good - shannonEntropy Q₀) / ε := by
    have hZ_mul := mul_le_mul_of_nonneg_left hden_bound hZ_nn
    linarith
  have hmul_ε := mul_le_mul_of_nonneg_left hcomb (le_of_lt hε0)
  rw [mul_div_cancel₀ _ (ne_of_gt hε0), ← mul_assoc] at hmul_ε
  exact hmul_ε

/-! ### 2. Coupling Entropy-Difference Bound -/

/-- For any coupling `P` of two distributions `Q₁, Q₂ : ProbDist (Fin n → Bool)`,
`|H(Q₁) - H(Q₂)| ≤ ∑ t : Fin n, binaryEntropy (Pr_P[Y₁ t ≠ Y₂ t])`. -/
lemma shannonEntropy_diff_le_of_coupling {n : ℕ}
    (P : ProbDist ((Fin n → Bool) × (Fin n → Bool))) :
    |shannonEntropy P.fst - shannonEntropy P.snd| ≤
      ∑ t : Fin n, binaryEntropy (∑ yy : (Fin n → Bool) × (Fin n → Bool),
        if yy.1 t ≠ yy.2 t then P.pmf yy else 0) := by
  have h1 : shannonEntropy P.fst - shannonEntropy P.snd ≤
      ∑ t : Fin n, binaryEntropy (∑ yy : (Fin n → Bool) × (Fin n → Bool),
        if yy.1 t ≠ yy.2 t then P.pmf yy else 0) := by
    have hchain : condEntropy P = shannonEntropy P - shannonEntropy P.snd := rfl
    have hle_joint : shannonEntropy P.fst ≤ shannonEntropy P := by
      have hnn := condEntropy_nonneg (P.map Prod.swap)
      have hch : condEntropy (P.map Prod.swap) = shannonEntropy (P.map Prod.swap) - shannonEntropy (P.map Prod.swap).snd := rfl
      rw [shannonEntropy_swap, snd_map_swap] at hch
      linarith
    have hcond := condEntropy_vec_le_sum_binaryEntropy_neq P
    linarith
  have h2 : shannonEntropy P.snd - shannonEntropy P.fst ≤
      ∑ t : Fin n, binaryEntropy (∑ yy : (Fin n → Bool) × (Fin n → Bool),
        if yy.1 t ≠ yy.2 t then P.pmf yy else 0) := by
    have hcond := condEntropy_vec_le_sum_binaryEntropy_neq (P.map Prod.swap)
    have hchain : condEntropy (P.map Prod.swap) = shannonEntropy (P.map Prod.swap) - shannonEntropy (P.map Prod.swap).snd := rfl
    rw [shannonEntropy_swap, snd_map_swap] at hchain
    have hle_joint : shannonEntropy P.snd ≤ shannonEntropy P := by
      have hnn := condEntropy_nonneg P
      have hch : condEntropy P = shannonEntropy P - shannonEntropy P.snd := rfl
      linarith
    have hneq_eq : ∀ t : Fin n,
        (∑ yy : (Fin n → Bool) × (Fin n → Bool), if yy.1 t ≠ yy.2 t then (P.map Prod.swap).pmf yy else 0) =
        ∑ yy : (Fin n → Bool) × (Fin n → Bool), if yy.1 t ≠ yy.2 t then P.pmf yy else 0 := fun t => by
      have hswap_pmf : ∀ yy : (Fin n → Bool) × (Fin n → Bool),
          (P.map Prod.swap).pmf yy = P.pmf yy.swap := fun yy => by
        unfold ProbDist.map
        simp only [Finset.sum_filter]
        rw [Finset.sum_eq_single yy.swap]
        · simp
        · intro x _ hx; rw [if_neg]; intro h; exact hx (by rw [← h]; simp)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hswap_pmf]
      let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) := Equiv.prodComm _ _
      refine Fintype.sum_equiv e _ _ fun ⟨y1, y2⟩ => ?_
      dsimp only [e, Equiv.prodComm_apply, Prod.swap]
      by_cases h : y1 t = y2 t <;> simp [h, eq_comm]
    simp_rw [hneq_eq] at hcond
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-! ### 3. Good-Exit Probability Lower Bounds for `s = 1, 2, 3` -/

/-- `K2 (fun _ => 1) d = 1` for all `d ≥ 1`. -/
lemma K2_const_one {d : ℕ} (hd : 1 ≤ d) : K2 (fun _ => 1) d = 1 := by
  have hA2 : ∀ k : ℕ, 1 ≤ k → A2 (fun _ => 1) k = 1 := fun k hk => by
    unfold A2; rw [if_neg (by omega)]
    have hrew : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (1 : ℝ)) = fun j => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
      funext j; rw [pow_succ', mul_one]
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  unfold K2
  induction d with
  | zero => omega
  | succ d ihd =>
    cases d with
    | zero => simp [T2, hA2 1 le_rfl]
    | succ m =>
      simp only [T2]
      rw [ihd (by omega), hA2 (m + 2) (by omega)]; ring

/-- Singleton good-exit probability in `Fin (3 * L')`: starting at `p = L'`,
the probability of exiting inside `[L', 2 * L')` is `1 - (1 / 2)^L'`. -/
lemma good_exit_prob_singleton {L' : ℕ} (hL : 1 ≤ L') :
    (∑ q : Fin (3 * L'),
      if L' ≤ q.1 ∧ q.1 < 2 * L' then
        trapdoorTransProb false (oneVec ⟨L', by omega⟩) (oneVec q) false
      else 0) = 1 - (1 / 2 : ℝ) ^ L' := by
  simp_rw [trapdoorTransProb_singleton]
  have hbij : (∑ q : Fin (3 * L'),
        if L' ≤ q.1 ∧ q.1 < 2 * L' then
          if L' ≤ q.1 then (1 / 2 : ℝ) ^ (q.1 - L' + 1) else 0
        else 0) =
      ∑ k ∈ Finset.range L', (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun q => q.1 - L') ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
    · intro q1 hq1 q2 hq2 h
      have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq2).2
      dsimp only at h; exact Fin.ext (by omega)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨L' + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro q hq
      have h1 := (Finset.mem_filter.mp hq).2
      rw [if_pos h1.1]
  rw [hbij]
  have hrew : (∑ k ∈ Finset.range L', (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range L', (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring

/-- Zero-padding both input and output from `Fin (2 * L')` to `Fin (3 * L')` preserves
`trapdoorTransProb false · · false`. -/
private lemma trapdoorTransProb_zero_pad {L' : ℕ} (x y : Fin (2 * L') → Bool) :
    trapdoorTransProb false x y false =
    trapdoorTransProb false
      (fun i : Fin (3 * L') => if h : i.1 < 2 * L' then x ⟨i.1, h⟩ else false)
      (fun i : Fin (3 * L') => if h : i.1 < 2 * L' then y ⟨i.1, h⟩ else false) false := by
  have hstep : ∀ (T : ℕ) (x y : Fin T → Bool),
      trapdoorTransProb false x y false =
      trapdoorTransProb false
        (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false)
        (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false) false := by
    intro T x y
    rw [trapdoorTransProb_rev, trapdoorTransProb_rev (T := T + 1), trapdoorTransProb_succ, Fintype.sum_bool]
    have htab := stepTransProb_table
    have hx0 : vecRev (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false) 0 = false := by
      unfold vecRev; dsimp only; rw [dif_neg]; simp [Fin.rev]
    have hy0 : vecRev (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false) 0 = false := by
      unfold vecRev; dsimp only; rw [dif_neg]; simp [Fin.rev]
    have htx : Fin.tail (vecRev (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false)) = vecRev x := by
      funext i; unfold Fin.tail vecRev; dsimp only
      have hi := i.2
      rw [dif_pos (by simp [Fin.val_rev]; omega)]
      congr 1; exact Fin.ext (by simp [Fin.val_rev])
    have hty : Fin.tail (vecRev (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false)) = vecRev y := by
      funext i; unfold Fin.tail vecRev; dsimp only
      have hi := i.2
      rw [dif_pos (by simp [Fin.val_rev]; omega)]
      congr 1; exact Fin.ext (by simp [Fin.val_rev])
    rw [hx0, hy0, htx, hty, htab.2.1, htab.1]; ring
  have hiter : ∀ k : ℕ, ∀ (x y : Fin (2 * L') → Bool),
      trapdoorTransProb false x y false =
      trapdoorTransProb false
        (fun i : Fin (2 * L' + k) => if h : i.1 < 2 * L' then x ⟨i.1, h⟩ else false)
        (fun i : Fin (2 * L' + k) => if h : i.1 < 2 * L' then y ⟨i.1, h⟩ else false) false := by
    intro k; induction k with
    | zero => intro x y; congr 1 <;> (funext i; simp [i.2])
    | succ k ihk =>
      intro x y
      rw [ihk x y, hstep (2 * L' + k)]
      congr 1 <;> (funext i; dsimp only; by_cases h1 : i.1 < 2 * L' + k <;> by_cases h2 : i.1 < 2 * L' <;> simp [h1, h2]; omega)
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin n₁ → Bool),
      trapdoorTransProb false u v false =
      trapdoorTransProb false (fun i : Fin n₂ => u ⟨i.1, by omega⟩) (fun i : Fin n₂ => v ⟨i.1, by omega⟩) false := by
    rintro n₁ _ rfl u v; rfl
  rw [hiter L' x y, hcast (show 2 * L' + L' = 3 * L' by omega)]

/-- Pair good-exit probability in `Fin (3 * L')`: starting at `p₁ = L'`, `p₂ = L' + d` (`1 ≤ d < L'`),
the probability of exiting inside `[L', 2 * L')` is at least `1 - 2 * (1 / 2)^(L' - d)`. -/
lemma good_exit_prob_pair {L' d : ℕ} (hd1 : 1 ≤ d) (hdL : d < L') :
    1 - 2 * (1 / 2 : ℝ) ^ (L' - d) ≤
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
        else 0 := by
  have h2L : |(∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'),
      if q₁.1 < q₂.1 then
        trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * (1 : ℝ)
      else 0) - 1| ≤ 2 * (1 / 2 : ℝ) ^ (L' - d) := by
    have h := trapdoorTransProb_pair_expect_approx (T := 2 * L') ⟨L', by omega⟩ ⟨L' + d, by omega⟩
      (by dsimp only; omega) (fun _ => 1) 1 zero_le_one (fun _ => by simp)
    have hK : K2 (fun _ => 1) d = 1 := K2_const_one hd1
    have hsub : 2 * L' - (L' + d) = L' - d := by omega
    simpa [hK, hsub, mul_one] using h
  have hq1_ge : ∀ (q₁ q₂ : Fin (2 * L')), q₁.1 < L' →
      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false = 0 := by
    intro q₁ q₂ hlt
    unfold trapdoorTransProb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨hout, _⟩
    have hst0 : ∀ (k : ℕ) (hk : k ≤ q₁.1),
        stateAt false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c ⟨k, by omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by omega⟩ : Fin (2 * L' + 1)) = (⟨k, by omega⟩ : Fin (2 * L')).succ := rfl
        rw [h1, stateAt_succ]
        have hcast : (⟨k, by omega⟩ : Fin (2 * L')).castSucc = ⟨k, by omega⟩ := rfl
        rw [hcast, ihk (by omega)]
        have hx0 : pairVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + d, by omega⟩ ⟨k, by omega⟩ = false := by
          unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c q₁ = false := by
      unfold trapdoorOut
      have hcast : q₁.castSucc = ⟨q₁.1, by omega⟩ := rfl
      rw [hcast, hst0 q₁.1 le_rfl]
      have hx0 : pairVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + d, by omega⟩ q₁ = false := by
        unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
        constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hx0]; cases c q₁ <;> rfl
    have hout_t : trapdoorOut false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c q₁ = true := by
      rw [hout]; simp [pairVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  have hsum_eq : (∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'),
        if q₁.1 < q₂.1 then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * (1 : ℝ)
        else 0) =
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
        else 0 := by
    have hpad_pair : ∀ (q₁ q₂ : Fin (2 * L')),
        trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false =
        trapdoorTransProb false (pairVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + d, by omega⟩)
          (pairVec ⟨q₁.1, by omega⟩ ⟨q₂.1, by omega⟩) false := by
      intro q₁ q₂
      rw [trapdoorTransProb_zero_pad]
      congr 1
      · funext i; unfold pairVec
        split_ifs with hi
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor <;> (rintro (h | h) <;> [left; right] <;> exact Fin.ext (by have := congrArg Fin.val h; omega))
        · symm; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · funext i; unfold pairVec
        split_ifs with hi
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor <;> (rintro (h | h) <;> [left; right] <;> exact Fin.ext (by have := congrArg Fin.val h; omega))
        · symm; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    symm
    trans (∑ q₁ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
        ∑ q₂ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
          if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 then
            trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
          else 0)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : q₁.1 < 2 * L'
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun q₂ _ => by by_cases h2 : q₂.1 < 2 * L' <;> simp [h2]
      · rw [if_neg h1]
        exact Finset.sum_eq_zero fun q₂ _ => if_neg (by omega)
    · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₁ hq1 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₂ hq2 => ?_
      rw [mul_one, hpad_pair]
      have h1_eq : (⟨(⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₁ := Fin.ext rfl
      have h2_eq : (⟨(⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₂ := Fin.ext rfl
      rw [h1_eq, h2_eq]
      by_cases hlt : q₁.1 < q₂.1
      · by_cases hL1 : L' ≤ q₁.1
        · rw [if_pos ⟨hL1, hlt⟩, if_pos hlt]
        · rw [if_neg (fun h => hL1 h.1), if_pos hlt]
          have h0 := hq1_ge ⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ ⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ (by dsimp only; omega)
          rw [hpad_pair, h1_eq, h2_eq] at h0; exact h0.symm
      · rw [if_neg (fun h => hlt h.2), if_neg hlt]
  rw [← hsum_eq]
  linarith [(abs_le.mp h2L).1]

/-- Triple good-exit probability in `Fin (3 * L')`: starting at `p₁ = L'`, `p₂ = L' + i`,
`p₃ = L' + i + j` (`1 ≤ i`, `1 ≤ j`, `i + j < L'`), the probability of exiting inside `[L', 2 * L')`
is at least `1 - 4 * (1 / 2)^(L' - i - j)`. -/
lemma good_exit_prob_triple {L' i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hijL : i + j < L') :
    1 - 4 * (1 / 2 : ℝ) ^ (L' - i - j) ≤
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
          trapdoorTransProb false
            (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false
        else 0 := by
  have h2L : |(∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'), ∑ q₃ : Fin (2 * L'),
      if q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
        trapdoorTransProb false
          (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
          (tripleVec q₁ q₂ q₃) false * (1 : ℝ)
      else 0) - 1| ≤ 4 * (1 / 2 : ℝ) ^ (L' - i - j) := by
    have h := trapdoorTransProb_triple_expect_approx (T := 2 * L')
      ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega)
      (fun _ _ => 1) 1 zero_le_one (fun _ _ => by simp)
    have hK : KTriple (fun _ _ => 1) i j = 1 := KTriple_const 1 hi1 hj1
    have hsub : 2 * L' - (L' + i + j) = L' - i - j := by omega
    have hsub1 : L' + i - L' = i := by omega
    have hsub2 : L' + i + j - (L' + i) = j := by omega
    simpa [hsub1, hsub2, hK, hsub, mul_one] using h
  have hq1_ge : ∀ (q₁ q₂ q₃ : Fin (2 * L')), q₁.1 < L' →
      trapdoorTransProb false
        (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
        (tripleVec q₁ q₂ q₃) false = 0 := by
    intro q₁ q₂ q₃ hlt
    unfold trapdoorTransProb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨hout, _⟩
    have hst0 : ∀ (k : ℕ) (hk : k ≤ q₁.1),
        stateAt false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c ⟨k, by omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by omega⟩ : Fin (2 * L' + 1)) = (⟨k, by omega⟩ : Fin (2 * L')).succ := rfl
        rw [h1, stateAt_succ]
        have hcast : (⟨k, by omega⟩ : Fin (2 * L')).castSucc = ⟨k, by omega⟩ := rfl
        rw [hcast, ihk (by omega)]
        have hx0 : tripleVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩ ⟨k, by omega⟩ = false := by
          unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c q₁ = false := by
      unfold trapdoorOut
      have hcast : q₁.castSucc = ⟨q₁.1, by omega⟩ := rfl
      rw [hcast, hst0 q₁.1 le_rfl]
      have hx0 : tripleVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩ q₁ = false := by
        unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hx0]; cases c q₁ <;> rfl
    have hout_t : trapdoorOut false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c q₁ = true := by
      rw [hout]; simp [tripleVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  have hsum_eq : (∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'), ∑ q₃ : Fin (2 * L'),
        if q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
          trapdoorTransProb false
            (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false * (1 : ℝ)
        else 0) =
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
          trapdoorTransProb false
            (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false
        else 0 := by
    have hpad_triple : ∀ (q₁ q₂ q₃ : Fin (2 * L')),
        trapdoorTransProb false
          (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
          (tripleVec q₁ q₂ q₃) false =
        trapdoorTransProb false
          (tripleVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
          (tripleVec ⟨q₁.1, by omega⟩ ⟨q₂.1, by omega⟩ ⟨q₃.1, by omega⟩) false := by
      intro q₁ q₂ q₃
      rw [trapdoorTransProb_zero_pad]
      congr 1
      · funext t; unfold tripleVec
        split_ifs with ht
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro (h | h | h)
            · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · rintro (h | h | h)
            · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
        · symm; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · funext t; unfold tripleVec
        split_ifs with ht
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro (h | h | h)
            · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · rintro (h | h | h)
            · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
            · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
        · symm; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    symm
    trans (∑ q₁ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
        ∑ q₂ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
        ∑ q₃ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
          if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
            trapdoorTransProb false
              (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
              (tripleVec q₁ q₂ q₃) false
          else 0)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : q₁.1 < 2 * L'
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_filter]
        by_cases h2 : q₂.1 < 2 * L'
        · rw [if_pos h2]
          refine Finset.sum_congr rfl fun q₃ _ => by by_cases h3 : q₃.1 < 2 * L' <;> simp [h3]
        · rw [if_neg h2]
          exact Finset.sum_eq_zero fun q₃ _ => if_neg (by omega)
      · rw [if_neg h1]
        exact Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => if_neg (by omega)
    · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₁ hq1 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₂ hq2 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₃ hq3 => ?_
      rw [mul_one, hpad_triple]
      have h1_eq : (⟨(⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₁ := Fin.ext rfl
      have h2_eq : (⟨(⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₂ := Fin.ext rfl
      have h3_eq : (⟨(⟨q₃.1, (Finset.mem_filter.mp hq3).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₃ := Fin.ext rfl
      rw [h1_eq, h2_eq, h3_eq]
      by_cases hlt : q₁.1 < q₂.1 ∧ q₂.1 < q₃.1
      · by_cases hL1 : L' ≤ q₁.1
        · rw [if_pos ⟨hL1, hlt.1, hlt.2⟩, if_pos hlt]
        · rw [if_neg (fun h => hL1 h.1), if_pos hlt]
          have h0 := hq1_ge ⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ ⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩
            ⟨q₃.1, (Finset.mem_filter.mp hq3).2⟩ (by dsimp only; omega)
          rw [hpad_triple, h1_eq, h2_eq, h3_eq] at h0; exact h0.symm
      · rw [if_neg (fun h => hlt ⟨h.2.1, h.2.2⟩), if_neg hlt]
  rw [← hsum_eq]
  linarith [(abs_le.mp h2L).1]

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
