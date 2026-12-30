import InfoTheory.PaperProofs.WatermarkPackingSupport.Defs

/-!
# Maximal Coupling and Total-Variation Code Repair

Constructs the explicit maximal coupling Markov kernel between any two probability
mass functions on a finite alphabet `Y` and proves that applying it after encoding
converts any code with per-message total variation at most `δ` and worst-case error
at most `e` into an exact-cover code with worst-case error at most `e + δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

section MaximalCoupling

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Positive excess mass `∑_y max(P₂ y - P₁ y, 0)`. -/
noncomputable def excessMass (P₁ P₂ : Y → ℝ) : ℝ :=
  ∑ y : Y, max (P₂ y - P₁ y) 0

lemma excessMass_nonneg (P₁ P₂ : Y → ℝ) : 0 ≤ excessMass P₁ P₂ :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma excessMass_symm {P₁ P₂ : Y → ℝ} (h₁ : ∑ y : Y, P₁ y = 1) (h₂ : ∑ y : Y, P₂ y = 1) :
    excessMass P₁ P₂ = excessMass P₂ P₁ := by
  have hsub : excessMass P₁ P₂ - excessMass P₂ P₁ = 0 := by
    unfold excessMass
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ y : Y, max (P₂ y - P₁ y) 0 - max (P₁ y - P₂ y) 0 = P₂ y - P₁ y := by
      intro y
      rcases le_total (P₁ y) (P₂ y) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, h₁, h₂, sub_self]
  linarith

lemma excessMass_eq_tv {P₁ P₂ : Y → ℝ} (h₁ : ∑ y : Y, P₁ y = 1) (h₂ : ∑ y : Y, P₂ y = 1) :
    excessMass P₁ P₂ = (1 / 2 : ℝ) * ∑ y : Y, |P₁ y - P₂ y| := by
  have hsum : excessMass P₁ P₂ + excessMass P₂ P₁ = ∑ y : Y, |P₁ y - P₂ y| := by
    unfold excessMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases le_total (P₁ y) (P₂ y) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonneg (sub_nonneg.mpr h)]
  rw [← excessMass_symm h₁ h₂] at hsum
  linarith

/-- Explicit maximal coupling kernel from `P₁` to `P₂`. -/
noncomputable def maximalCoupling (P₁ P₂ : Y → ℝ) (y y' : Y) : ℝ :=
  if excessMass P₁ P₂ = 0 then
    if y = y' then 1 else 0
  else if P₁ y = 0 then
    P₂ y'
  else
    (min (P₁ y) (P₂ y) / P₁ y) * (if y = y' then 1 else 0) +
      (max (P₁ y - P₂ y) 0 / P₁ y) * (max (P₂ y' - P₁ y') 0 / excessMass P₁ P₂)

lemma maximalCoupling_nonneg {P₁ P₂ : Y → ℝ}
    (h₁ : ∀ y, 0 ≤ P₁ y) (h₂ : ∀ y, 0 ≤ P₂ y) (y y' : Y) :
    0 ≤ maximalCoupling P₁ P₂ y y' := by
  unfold maximalCoupling
  by_cases hΔ : excessMass P₁ P₂ = 0
  · simp only [hΔ, ↓reduceIte]; split_ifs <;> norm_num
  · by_cases hy : P₁ y = 0
    · simp only [hΔ, hy, ↓reduceIte]; exact h₂ y'
    · simp only [hΔ, hy, ↓reduceIte]
      refine add_nonneg ?_ ?_
      · refine mul_nonneg (div_nonneg (le_min (h₁ y) (h₂ y)) (h₁ y)) ?_
        split_ifs <;> norm_num
      · exact mul_nonneg (div_nonneg (le_max_right _ _) (h₁ y))
          (div_nonneg (le_max_right _ _) (excessMass_nonneg P₁ P₂))

lemma maximalCoupling_sum_one {P₁ P₂ : Y → ℝ}
    (h₂_sum : ∑ y : Y, P₂ y = 1) (y : Y) :
    ∑ y' : Y, maximalCoupling P₁ P₂ y y' = 1 := by
  unfold maximalCoupling
  by_cases hΔ : excessMass P₁ P₂ = 0
  · simp [hΔ]
  · by_cases hy : P₁ y = 0
    · simp [hΔ, hy, h₂_sum]
    · simp only [hΔ, hy, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      rw [← Finset.sum_div]
      change min (P₁ y) (P₂ y) / P₁ y + (max (P₁ y - P₂ y) 0 / P₁ y) *
        (excessMass P₁ P₂ / excessMass P₁ P₂) = 1
      rw [div_self hΔ, mul_one, ← add_div]
      have hsplit : min (P₁ y) (P₂ y) + max (P₁ y - P₂ y) 0 = P₁ y := by
        rcases le_total (P₁ y) (P₂ y) with h | h
        · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
        · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
      rw [hsplit, div_self hy]

lemma maximalCoupling_le_one {P₁ P₂ : Y → ℝ}
    (h₁ : ∀ y, 0 ≤ P₁ y) (h₂ : ∀ y, 0 ≤ P₂ y) (h₂_sum : ∑ y : Y, P₂ y = 1) (y y' : Y) :
    maximalCoupling P₁ P₂ y y' ≤ 1 := by
  rw [← maximalCoupling_sum_one h₂_sum y]
  exact Finset.single_le_sum (fun z _ => maximalCoupling_nonneg h₁ h₂ y z) (Finset.mem_univ y')

lemma maximalCoupling_pushforward {P₁ P₂ : Y → ℝ}
    (h₂_nonneg : ∀ y, 0 ≤ P₂ y) (h₁_sum : ∑ y : Y, P₁ y = 1) (h₂_sum : ∑ y : Y, P₂ y = 1)
    (y' : Y) :
    ∑ y : Y, P₁ y * maximalCoupling P₁ P₂ y y' = P₂ y' := by
  by_cases hΔ : excessMass P₁ P₂ = 0
  · have hEq : P₁ y' = P₂ y' := by
      have h1 : max (P₂ y' - P₁ y') 0 ≤ 0 := by
        have hle : max (P₂ y' - P₁ y') 0 ≤ excessMass P₁ P₂ :=
          Finset.single_le_sum (f := fun y => max (P₂ y - P₁ y) 0)
            (fun y _ => le_max_right _ _) (Finset.mem_univ y')
        linarith
      have h2 : max (P₁ y' - P₂ y') 0 ≤ 0 := by
        have hΔ' : excessMass P₂ P₁ = 0 := by rw [← excessMass_symm h₁_sum h₂_sum, hΔ]
        have hle : max (P₁ y' - P₂ y') 0 ≤ excessMass P₂ P₁ :=
          Finset.single_le_sum (f := fun y => max (P₁ y - P₂ y) 0)
            (fun y _ => le_max_right _ _) (Finset.mem_univ y')
        linarith
      have h1' : P₂ y' - P₁ y' ≤ 0 := le_trans (le_max_left _ _) h1
      have h2' : P₁ y' - P₂ y' ≤ 0 := le_trans (le_max_left _ _) h2
      linarith
    simp [maximalCoupling, hΔ, hEq]
  · have hterm : ∀ y : Y, P₁ y * maximalCoupling P₁ P₂ y y' =
        min (P₁ y) (P₂ y) * (if y = y' then 1 else 0) +
          max (P₁ y - P₂ y) 0 * (max (P₂ y' - P₁ y') 0 / excessMass P₁ P₂) := by
      intro y
      unfold maximalCoupling
      by_cases hy : P₁ y = 0
      · simp only [hΔ, hy, ↓reduceIte, zero_mul, zero_sub]
        have hmin : min 0 (P₂ y) = 0 := min_eq_left (h₂_nonneg y)
        have hmax : max (-P₂ y) 0 = 0 := max_eq_right (neg_nonpos.mpr (h₂_nonneg y))
        simp [hmin, hmax]
      · simp only [hΔ, hy, ↓reduceIte, mul_add]
        rw [← mul_assoc, mul_div_cancel₀ _ hy, ← mul_assoc, mul_div_cancel₀ _ hy]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change min (P₁ y') (P₂ y') + excessMass P₂ P₁ * (max (P₂ y' - P₁ y') 0 / excessMass P₁ P₂) = P₂ y'
    rw [← excessMass_symm h₁_sum h₂_sum, mul_div_cancel₀ _ hΔ]
    rcases le_total (P₁ y') (P₂ y') with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]

lemma maximalCoupling_diag {P₁ P₂ : Y → ℝ}
    (h₁_nonneg : ∀ y, 0 ≤ P₁ y) (h₂_nonneg : ∀ y, 0 ≤ P₂ y)
    (h₁_sum : ∑ y : Y, P₁ y = 1) (h₂_sum : ∑ y : Y, P₂ y = 1) :
    1 - excessMass P₁ P₂ ≤ ∑ y : Y, P₁ y * maximalCoupling P₁ P₂ y y := by
  have hle : ∀ y : Y, min (P₁ y) (P₂ y) ≤ P₁ y * maximalCoupling P₁ P₂ y y := by
    intro y
    unfold maximalCoupling
    by_cases hΔ : excessMass P₁ P₂ = 0
    · simp only [hΔ, ↓reduceIte, mul_one]
      exact min_le_left _ _
    · by_cases hy : P₁ y = 0
      · simp only [hΔ, hy, ↓reduceIte, zero_mul]
        rw [min_eq_left (h₂_nonneg y)]
      · simp only [hΔ, hy, ↓reduceIte, mul_one, mul_add]
        rw [← mul_assoc, mul_div_cancel₀ _ hy]
        have hnonneg : 0 ≤ P₁ y * (max (P₁ y - P₂ y) 0 / P₁ y *
            (max (P₂ y - P₁ y) 0 / excessMass P₁ P₂)) :=
          mul_nonneg (h₁_nonneg y) (mul_nonneg (div_nonneg (le_max_right _ _) (h₁_nonneg y))
            (div_nonneg (le_max_right _ _) (excessMass_nonneg P₁ P₂)))
        linarith
  have hsum_min : ∑ y : Y, min (P₁ y) (P₂ y) = 1 - excessMass P₁ P₂ := by
    have hpt : ∀ y : Y, min (P₁ y) (P₂ y) = P₂ y - max (P₂ y - P₁ y) 0 := by
      intro y
      rcases le_total (P₁ y) (P₂ y) with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, h₂_sum]
    rfl
  rw [← hsum_min]
  exact Finset.sum_le_sum fun y _ => hle y

end MaximalCoupling

namespace WatermarkModel

variable {M : WatermarkModel}

/-- Repair an approximate code `C` into an exact-cover code by post-composing each
message's encoder with the maximal coupling from `C.marginal m` to `M.P`. -/
noncomputable def Code.repair {J : ℕ} (C : M.Code J) : M.Code J where
  Q m k y' := ∑ y : M.Y, C.Q m k y * maximalCoupling (C.marginal m) M.P y y'
  Q_nonneg m k y' := Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.Q_nonneg m k y)
      (maximalCoupling_nonneg (C.marginal_nonneg m) M.P_nonneg y y')
  Q_sum m k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, maximalCoupling_sum_one M.P_sum, mul_one]
    exact C.Q_sum m k
  dec := C.dec
  dec_nonneg := C.dec_nonneg
  dec_sum := C.dec_sum

lemma Code.repair_isExact {J : ℕ} (C : M.Code J) : C.repair.IsExact := by
  intro m y'
  unfold Code.marginal Code.repair
  simp only
  have hcomm : (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y *
      maximalCoupling (C.marginal m) M.P y y') =
      ∑ y : M.Y, (∑' k : M.K, M.p k * C.Q m k y) *
      maximalCoupling (C.marginal m) M.P y y' := by
    have hsum : ∀ y : M.Y, Summable (fun k => M.p k * C.Q m k y *
        maximalCoupling (C.marginal m) M.P y y') := fun y =>
      (C.summable_pQ m y).mul_right _
    calc (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y *
            maximalCoupling (C.marginal m) M.P y y')
        = ∑' k : M.K, ∑ y : M.Y, M.p k * C.Q m k y *
            maximalCoupling (C.marginal m) M.P y y' := by
          congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext y; ring
      _ = ∑ y : M.Y, ∑' k : M.K, M.p k * C.Q m k y *
            maximalCoupling (C.marginal m) M.P y y' :=
          Summable.tsum_finsetSum (fun y _ => hsum y)
      _ = ∑ y : M.Y, (∑' k : M.K, M.p k * C.Q m k y) *
            maximalCoupling (C.marginal m) M.P y y' := by
          congr 1; ext y; rw [tsum_mul_right]
  rw [hcomm]
  exact maximalCoupling_pushforward M.P_nonneg (C.marginal_sum m) M.P_sum y'

/-- Coupling repair reduces success probability on any message and channel by at most
the per-message total variation distance. -/
lemma Code.repair_success_ge {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) :
    C.success m W - M.tvDist (C.marginal m) M.P ≤ C.repair.success m W := by
  let Kker := maximalCoupling (C.marginal m) M.P
  have hK_nonneg : ∀ y y', 0 ≤ Kker y y' :=
    maximalCoupling_nonneg (C.marginal_nonneg m) M.P_nonneg
  have hK_le : ∀ y y', Kker y y' ≤ 1 :=
    maximalCoupling_le_one (C.marginal_nonneg m) M.P_nonneg M.P_sum
  -- Lower bound each k-term by keeping only y' = y
  have hk_bound : ∀ k : M.K,
      M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m -
        M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y) ≤
      M.p k * ∑ y' : M.Y, C.repair.Q m k y' * ∑ t : M.T, W.prob y' t * C.dec k t m := by
    intro k
    have hinner : ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m -
        ∑ y : M.Y, C.Q m k y * (1 - Kker y y) ≤
        ∑ y' : M.Y, C.repair.Q m k y' * ∑ t : M.T, W.prob y' t * C.dec k t m := by
      have hdiag : ∑ y : M.Y, C.Q m k y * Kker y y * ∑ t : M.T, W.prob y t * C.dec k t m ≤
          ∑ y' : M.Y, C.repair.Q m k y' * ∑ t : M.T, W.prob y' t * C.dec k t m := by
        refine Finset.sum_le_sum fun y' _ => ?_
        have hW_nonneg : 0 ≤ ∑ t : M.T, W.prob y' t * C.dec k t m :=
          Finset.sum_nonneg fun t _ => mul_nonneg (W.nonneg y' t) (C.dec_nonneg k t m)
        refine mul_le_mul_of_nonneg_right ?_ hW_nonneg
        exact Finset.single_le_sum
          (fun y _ => mul_nonneg (C.Q_nonneg m k y) (hK_nonneg y y')) (Finset.mem_univ y')
      have hdiff : ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m -
          ∑ y : M.Y, C.Q m k y * Kker y y * ∑ t : M.T, W.prob y t * C.dec k t m ≤
          ∑ y : M.Y, C.Q m k y * (1 - Kker y y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have hW_le : ∑ t : M.T, W.prob y t * C.dec k t m ≤ 1 := by
          calc ∑ t : M.T, W.prob y t * C.dec k t m
              ≤ ∑ t : M.T, W.prob y t * 1 :=
                Finset.sum_le_sum fun t _ =>
                  mul_le_mul_of_nonneg_left (C.dec_le_one k t m) (W.nonneg y t)
            _ = 1 := by simp [W.sum_one]
        have h1m : 0 ≤ 1 - Kker y y := sub_nonneg.mpr (hK_le y y)
        calc C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m -
              C.Q m k y * Kker y y * ∑ t : M.T, W.prob y t * C.dec k t m
            = C.Q m k y * (1 - Kker y y) * ∑ t : M.T, W.prob y t * C.dec k t m := by ring
          _ ≤ C.Q m k y * (1 - Kker y y) * 1 :=
              mul_le_mul_of_nonneg_left hW_le (mul_nonneg (C.Q_nonneg m k y) h1m)
          _ = C.Q m k y * (1 - Kker y y) := mul_one _
      linarith
    have := mul_le_mul_of_nonneg_left hinner (M.p_nonneg k)
    linarith
  have hsum_loss : Summable (fun k => M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (M.p_nonneg k)
      (Finset.sum_nonneg fun y _ => mul_nonneg (C.Q_nonneg m k y) (sub_nonneg.mpr (hK_le y y))))
      (fun k => ?_) M.p_summable
    refine mul_le_of_le_one_right (M.p_nonneg k) ?_
    calc ∑ y : M.Y, C.Q m k y * (1 - Kker y y)
        ≤ ∑ y : M.Y, C.Q m k y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (by linarith [hK_nonneg y y]) (C.Q_nonneg m k y)
      _ = 1 := by simp [C.Q_sum]
  have htsum := ((C.summable_success m W).sub hsum_loss).tsum_le_tsum hk_bound
    (C.repair.summable_success m W)
  rw [(C.summable_success m W).tsum_sub hsum_loss] at htsum
  -- Evaluate the loss tsum
  have hloss_eval : (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y)) =
      1 - ∑ y : M.Y, C.marginal m y * Kker y y := by
    have h1 : (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y)) =
        ∑ y : M.Y, C.marginal m y * (1 - Kker y y) := by
      calc (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y))
          = ∑' k : M.K, ∑ y : M.Y, M.p k * C.Q m k y * (1 - Kker y y) := by
            congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext y; ring
        _ = ∑ y : M.Y, ∑' k : M.K, M.p k * C.Q m k y * (1 - Kker y y) :=
            Summable.tsum_finsetSum (fun y _ => (C.summable_pQ m y).mul_right _)
        _ = ∑ y : M.Y, C.marginal m y * (1 - Kker y y) := by
            congr 1; ext y; rw [tsum_mul_right]; rfl
    rw [h1]
    have h2 : ∑ y : M.Y, C.marginal m y * (1 - Kker y y) =
        ∑ y : M.Y, C.marginal m y - ∑ y : M.Y, C.marginal m y * Kker y y := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext y; ring
    rw [h2, C.marginal_sum m]
  have hdiag := maximalCoupling_diag (C.marginal_nonneg m) M.P_nonneg (C.marginal_sum m) M.P_sum
  have htv : excessMass (C.marginal m) M.P = M.tvDist (C.marginal m) M.P :=
    excessMass_eq_tv (C.marginal_sum m) M.P_sum
  change C.success m W - (∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y * (1 - Kker y y)) ≤
      C.repair.success m W at htsum
  rw [hloss_eval] at htsum
  linarith

lemma Code.repair_hasErrorAtMost {J : ℕ} (C : M.Code J) {e δ : ℝ}
    (he : C.HasErrorAtMost e) (hδ : C.HasTVAtMost δ) :
    C.repair.HasErrorAtMost (e + δ) := by
  intro m W hW
  have h1 := he m W hW
  have h2 := hδ m
  have h3 := C.repair_success_ge m W
  linarith

/-! ### Lemma 3 (General Support-Restoring Repair on Extended Alphabet `Yext ⊇ Y`) -/

section ExtendedRepair

variable {Yext : Type} [Fintype Yext] [DecidableEq Yext]

private lemma extCode_Q_mul_coupling_eq_zero_outside {J : ℕ} (C : M.ExtCode Yext J)
    (ι : M.Y ↪ Yext) (m : Fin J) (k : M.K) (yext yext' : Yext) (hnot : ∀ y : M.Y, ι y ≠ yext') :
    C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext yext' = 0 := by
  have hP0 : extendPMF ι M.P yext' = 0 := extendPMF_of_not_mem ι M.P hnot
  have hPext_sum : ∑ z : Yext, extendPMF ι M.P z = 1 := by
    rw [extendPMF_sum, M.P_sum]
  unfold maximalCoupling
  by_cases hΔ : excessMass (C.marginal m) (extendPMF ι M.P) = 0
  · simp only [hΔ, ↓reduceIte]
    split_ifs with heq
    · subst heq
      have hmarg0 : C.marginal m yext = 0 := by
        have hΔ' : excessMass (extendPMF ι M.P) (C.marginal m) = 0 := by
          rw [← excessMass_symm (C.marginal_sum m) hPext_sum, hΔ]
        have hle : max (C.marginal m yext - extendPMF ι M.P yext) 0 ≤
            excessMass (extendPMF ι M.P) (C.marginal m) :=
          Finset.single_le_sum (f := fun z => max (C.marginal m z - extendPMF ι M.P z) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ yext)
        rw [hΔ', hP0, sub_zero] at hle
        exact le_antisymm (le_trans (le_max_left _ _) hle) (C.marginal_nonneg m yext)
      have hpkQ : M.p k * C.Q m k yext ≤ 0 := by
        rw [← hmarg0]
        exact (C.summable_pQ m yext).le_tsum k
          (fun k' _ => mul_nonneg (M.p_nonneg k') (C.Q_nonneg m k' yext))
      have hQ0 : C.Q m k yext = 0 := by
        have hle : C.Q m k yext ≤ 0 := nonpos_of_mul_nonpos_right hpkQ (M.p_pos k)
        exact le_antisymm hle (C.Q_nonneg m k yext)
      rw [hQ0, zero_mul]
    · rw [mul_zero]
  · by_cases hy : C.marginal m yext = 0
    · simp only [hΔ, hy, ↓reduceIte, hP0, mul_zero]
    · simp only [hΔ, hy, ↓reduceIte]
      have hmax0 : max (extendPMF ι M.P yext' - C.marginal m yext') 0 = 0 := by
        rw [hP0, zero_sub]
        exact max_eq_right (neg_nonpos.mpr (C.marginal_nonneg m yext'))
      have hterm1 : min (C.marginal m yext) (extendPMF ι M.P yext) / C.marginal m yext *
          (if yext = yext' then (1 : ℝ) else 0) = 0 := by
        split_ifs with heq
        · subst heq
          rw [hP0, min_eq_right (C.marginal_nonneg m yext), zero_div, zero_mul]
        · rw [mul_zero]
      rw [hterm1, hmax0, zero_div, mul_zero, add_zero, mul_zero]

/-- **Lemma 3 (Construction):** Repair an approximate code `C` on an extended finite
alphabet `Yext ⊇ Y` into an exact-cover code supported on `M.Y` with the same decoder `C.dec`. -/
noncomputable def ExtCode.repairExt {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) : M.Code J where
  Q m k y' := ∑ yext : Yext, C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y')
  Q_nonneg m k y' := Finset.sum_nonneg fun yext _ =>
    mul_nonneg (C.Q_nonneg m k yext)
      (maximalCoupling_nonneg (C.marginal_nonneg m) (extendPMF_nonneg ι M.P_nonneg) yext (ι y'))
  Q_sum m k := by
    have hPext_sum : ∑ z : Yext, extendPMF ι M.P z = 1 := by
      rw [extendPMF_sum, M.P_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ yext : Yext,
        (∑ y' : M.Y, C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y')) =
        C.Q m k yext := by
      intro yext
      have hImg : ∑ y' : M.Y,
            C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y') =
          ∑ yext' ∈ Finset.univ.image ι,
            C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext yext' :=
        (Finset.sum_image (f := fun yext' =>
          C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext yext')
          (fun _ _ _ _ h => ι.injective h)).symm
      rw [hImg]
      have hExt : ∑ yext' ∈ Finset.univ.image ι,
            C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext yext' =
          ∑ yext' : Yext,
            C.Q m k yext * maximalCoupling (C.marginal m) (extendPMF ι M.P) yext yext' := by
        refine Finset.sum_subset (Finset.subset_univ _) fun yext' _ hnot => ?_
        have hforall : ∀ y : M.Y, ι y ≠ yext' := fun y hy =>
          hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩)
        exact extCode_Q_mul_coupling_eq_zero_outside C ι m k yext yext' hforall
      rw [hExt, ← Finset.mul_sum, maximalCoupling_sum_one hPext_sum yext, mul_one]
    simp_rw [hinner]
    exact C.Q_sum m k
  dec := C.dec
  dec_nonneg := C.dec_nonneg
  dec_sum := C.dec_sum

/-- **Lemma 3 (Exact cover):** The repaired code on `M.Y` satisfies exact cover `P_m = P`. -/
theorem ExtCode.repairExt_isExact {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) :
    (C.repairExt ι).IsExact := by
  intro m y'
  have hPext_sum : ∑ z : Yext, extendPMF ι M.P z = 1 := by
    rw [extendPMF_sum, M.P_sum]
  unfold Code.marginal ExtCode.repairExt
  simp only
  have hcomm : (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext *
      maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y')) =
      ∑ yext : Yext, (∑' k : M.K, M.p k * C.Q m k yext) *
      maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y') := by
    have hsum : ∀ yext : Yext, Summable (fun k => M.p k * C.Q m k yext *
        maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y')) := fun yext =>
      (C.summable_pQ m yext).mul_right _
    calc (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext *
            maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y'))
        = ∑' k : M.K, ∑ yext : Yext, M.p k * C.Q m k yext *
            maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y') := by
          congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext yext; ring
      _ = ∑ yext : Yext, ∑' k : M.K, M.p k * C.Q m k yext *
            maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y') :=
          Summable.tsum_finsetSum (fun yext _ => hsum yext)
      _ = ∑ yext : Yext, (∑' k : M.K, M.p k * C.Q m k yext) *
            maximalCoupling (C.marginal m) (extendPMF ι M.P) yext (ι y') := by
          congr 1; ext yext; rw [tsum_mul_right]
  rw [hcomm]
  have hpush := maximalCoupling_pushforward (extendPMF_nonneg ι M.P_nonneg)
    (C.marginal_sum m) hPext_sum (ι y')
  rw [extendPMF_apply] at hpush
  exact hpush

/-- **Lemma 3 (Success bound):** For every message `m` and every channel `Wext : Yext → Δ(T)`,
repaired success on `Wext.restrict ι` is at least `C.success m Wext - TV(P_m, P)`. -/
theorem ExtCode.repairExt_success_ge {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext)
    (m : Fin J) (Wext : Channel Yext M.T) :
    C.success m Wext - C.tvDistTo ι m ≤ (C.repairExt ι).success m (Wext.restrict ι) := by
  let Pext := extendPMF ι M.P
  have hPext_nonneg : ∀ z, 0 ≤ Pext z := extendPMF_nonneg ι M.P_nonneg
  have hPext_sum : ∑ z : Yext, Pext z = 1 := by
    change ∑ z : Yext, extendPMF ι M.P z = 1
    rw [extendPMF_sum, M.P_sum]
  let Kker := maximalCoupling (C.marginal m) Pext
  have hK_nonneg : ∀ y y', 0 ≤ Kker y y' :=
    maximalCoupling_nonneg (C.marginal_nonneg m) hPext_nonneg
  have hK_le : ∀ y y', Kker y y' ≤ 1 :=
    maximalCoupling_le_one (C.marginal_nonneg m) hPext_nonneg hPext_sum
  have hk_bound : ∀ k : M.K,
      M.p k * ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m -
        M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext) ≤
      M.p k * ∑ y' : M.Y, (C.repairExt ι).Q m k y' *
        ∑ t : M.T, (Wext.restrict ι).prob y' t * C.dec k t m := by
    intro k
    have hinner : ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m -
        ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext) ≤
        ∑ y' : M.Y, (C.repairExt ι).Q m k y' *
          ∑ t : M.T, (Wext.restrict ι).prob y' t * C.dec k t m := by
      have hdiag : ∑ yext : Yext, C.Q m k yext * Kker yext yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m ≤
          ∑ y' : M.Y, (C.repairExt ι).Q m k y' *
            ∑ t : M.T, (Wext.restrict ι).prob y' t * C.dec k t m := by
        have hsum_img : ∑ yext : Yext, C.Q m k yext * Kker yext yext *
              ∑ t : M.T, Wext.prob yext t * C.dec k t m =
            ∑ y' : M.Y, C.Q m k (ι y') * Kker (ι y') (ι y') *
              ∑ t : M.T, Wext.prob (ι y') t * C.dec k t m := by
          rw [← Finset.sum_image (f := fun yext => C.Q m k yext * Kker yext yext *
            ∑ t : M.T, Wext.prob yext t * C.dec k t m) (g := ι) (fun _ _ _ _ h => ι.injective h)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun yext _ hnot => ?_
          have hforall : ∀ y : M.Y, ι y ≠ yext := fun y hy =>
            hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩)
          have h0 := extCode_Q_mul_coupling_eq_zero_outside C ι m k yext yext hforall
          rw [h0, zero_mul]
        rw [hsum_img]
        refine Finset.sum_le_sum fun y' _ => ?_
        have hW_nonneg : 0 ≤ ∑ t : M.T, (Wext.restrict ι).prob y' t * C.dec k t m :=
          Finset.sum_nonneg fun t _ => mul_nonneg (Wext.nonneg (ι y') t) (C.dec_nonneg k t m)
        refine mul_le_mul_of_nonneg_right ?_ hW_nonneg
        exact Finset.single_le_sum
          (fun yext _ => mul_nonneg (C.Q_nonneg m k yext) (hK_nonneg yext (ι y')))
          (Finset.mem_univ (ι y'))
      have hdiff : ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m -
          ∑ yext : Yext, C.Q m k yext * Kker yext yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m ≤
          ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun yext _ => ?_
        have hW_le : ∑ t : M.T, Wext.prob yext t * C.dec k t m ≤ 1 := by
          calc ∑ t : M.T, Wext.prob yext t * C.dec k t m
              ≤ ∑ t : M.T, Wext.prob yext t * 1 :=
                Finset.sum_le_sum fun t _ =>
                  mul_le_mul_of_nonneg_left (C.dec_le_one k t m) (Wext.nonneg yext t)
            _ = 1 := by simp [Wext.sum_one]
        have h1m : 0 ≤ 1 - Kker yext yext := sub_nonneg.mpr (hK_le yext yext)
        calc C.Q m k yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m -
              C.Q m k yext * Kker yext yext * ∑ t : M.T, Wext.prob yext t * C.dec k t m
            = C.Q m k yext * (1 - Kker yext yext) * ∑ t : M.T, Wext.prob yext t * C.dec k t m := by ring
          _ ≤ C.Q m k yext * (1 - Kker yext yext) * 1 :=
              mul_le_mul_of_nonneg_left hW_le (mul_nonneg (C.Q_nonneg m k yext) h1m)
          _ = C.Q m k yext * (1 - Kker yext yext) := mul_one _
      linarith
    have := mul_le_mul_of_nonneg_left hinner (M.p_nonneg k)
    linarith
  have hsum_loss : Summable (fun k => M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (M.p_nonneg k)
      (Finset.sum_nonneg fun yext _ => mul_nonneg (C.Q_nonneg m k yext) (sub_nonneg.mpr (hK_le yext yext))))
      (fun k => ?_) M.p_summable
    refine mul_le_of_le_one_right (M.p_nonneg k) ?_
    calc ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext)
        ≤ ∑ yext : Yext, C.Q m k yext * 1 :=
          Finset.sum_le_sum fun yext _ =>
            mul_le_mul_of_nonneg_left (by linarith [hK_nonneg yext yext]) (C.Q_nonneg m k yext)
      _ = 1 := by simp [C.Q_sum]
  have htsum := ((C.summable_success m Wext).sub hsum_loss).tsum_le_tsum hk_bound
    ((C.repairExt ι).summable_success m (Wext.restrict ι))
  rw [(C.summable_success m Wext).tsum_sub hsum_loss] at htsum
  have hloss_eval : (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext)) =
      1 - ∑ yext : Yext, C.marginal m yext * Kker yext yext := by
    have h1 : (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext)) =
        ∑ yext : Yext, C.marginal m yext * (1 - Kker yext yext) := by
      calc (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext))
          = ∑' k : M.K, ∑ yext : Yext, M.p k * C.Q m k yext * (1 - Kker yext yext) := by
            congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext yext; ring
        _ = ∑ yext : Yext, ∑' k : M.K, M.p k * C.Q m k yext * (1 - Kker yext yext) :=
            Summable.tsum_finsetSum (fun yext _ => (C.summable_pQ m yext).mul_right _)
        _ = ∑ yext : Yext, C.marginal m yext * (1 - Kker yext yext) := by
            congr 1; ext yext; rw [tsum_mul_right]; rfl
    rw [h1]
    have h2 : ∑ yext : Yext, C.marginal m yext * (1 - Kker yext yext) =
        ∑ yext : Yext, C.marginal m yext - ∑ yext : Yext, C.marginal m yext * Kker yext yext := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext yext; ring
    rw [h2, C.marginal_sum m]
  have hdiag := maximalCoupling_diag (C.marginal_nonneg m) hPext_nonneg (C.marginal_sum m) hPext_sum
  have htv : excessMass (C.marginal m) Pext = C.tvDistTo ι m :=
    excessMass_eq_tv (C.marginal_sum m) hPext_sum
  change C.success m Wext - (∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext * (1 - Kker yext yext)) ≤
      (C.repairExt ι).success m (Wext.restrict ι) at htsum
  rw [hloss_eval] at htsum
  linarith

/-- **Lemma 3 (Worst-case error bound):** Repairing an extended-alphabet code with
worst-case error `e` and TV at most `δ` gives an exact-cover code on `M.Y` with error `e + δ`. -/
theorem ExtCode.repairExt_hasErrorAtMost {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) {e δ : ℝ}
    (he : C.HasErrorAtMost ι e) (hδ : C.HasTVAtMost ι δ) :
    (C.repairExt ι).HasErrorAtMost (e + δ) := by
  haveI : Nonempty M.Y := M.nonemptyY
  intro m W hW
  let Wext : Channel Yext M.T := W.extend ι
  have hWext : Wext.restrict ι = W := Channel.extend_restrict ι W
  have h1 := he m Wext (by rwa [hWext])
  have h2 := hδ m
  have h3 := C.repairExt_success_ge ι m Wext
  rw [hWext] at h3
  linarith

end ExtendedRepair

end WatermarkModel

end InfoTheory.PaperProofs.WatermarkPacking
