import Mathlib.Tactic

/-!
# Two-bit local inequalities (Lemma 6, the charge of coordinate `j`)

Fix two coordinates `i ≠ j` and the observations off `{i, j}`. The local
posterior of the sign pair `(X_i, X_j)` has means `α, β`, correlation `E`
and covariance `k = E - α β`; its four cells
`(1 + σ₁ α + σ₂ β + σ₁ σ₂ E) / 4` are nonnegative (`Cells α β E`).

Observing coordinate `j` through a reliability-`ρ` bit with sign `σ`
moves the mean of `X_i` to `(α + σ ρ E) / (1 + σ ρ β)` with probability
`(1 + σ ρ β) / 2` (exact Bayes update). This file proves:

* `local_upper`: the conditional variance created at `i` is at most
  `ρ² k² / (1 - u)` when `ρ ≤ u < 1`;
* `local_second_moment`: the conditional second moment is `α²` plus that
  variance;
* `local_lower`: observing coordinate `i` through the BSC (reliability `t`)
  leaves coordinate `j` with softness at least `c (1 - t) t² k² / 4`,
  `c = ((1 - t)/(1 + t))²`.
-/

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace LocalPair

/-- Nonnegativity of the four cells of a two-bit law with means `α, β`
and correlation `E`. -/
def Cells (α β E : ℝ) : Prop :=
  0 ≤ 1 + α + β + E ∧ 0 ≤ 1 + α - β - E ∧ 0 ≤ 1 - α + β - E ∧ 0 ≤ 1 - α - β + E

/-- The softness `m² (1 - m²)`. -/
def g (m : ℝ) : ℝ := m ^ 2 * (1 - m ^ 2)

/-- The constant `c = ((1 - t)/(1 + t))²`. -/
noncomputable def cst (t : ℝ) : ℝ := ((1 - t) / (1 + t)) ^ 2

variable {α β E t ρ u : ℝ}

theorem Cells.flip (h : Cells α β E) : Cells (-α) β (-E) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Cells.swap (h : Cells α β E) : Cells β α E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Cells.abs_alpha (h : Cells α β E) : |α| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [abs_le]; constructor <;> linarith

theorem Cells.abs_beta (h : Cells α β E) : |β| ≤ 1 := h.swap.abs_alpha

theorem Cells.k_abs (h : Cells α β E) : |E - α * β| ≤ 1 - β ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb := (Cells.abs_beta ⟨h1, h2, h3, h4⟩)
  rw [abs_le] at hb ⊢
  have hb1 : 0 ≤ 1 - β := by linarith
  have hb2 : 0 ≤ 1 + β := by linarith
  constructor
  · nlinarith [mul_nonneg h1 hb1, mul_nonneg h4 hb2, mul_nonneg h2 hb2, mul_nonneg h3 hb1]
  · nlinarith [mul_nonneg h2 hb2, mul_nonneg h3 hb1, mul_nonneg h1 hb1, mul_nonneg h4 hb2]

theorem Cells.k_sq (h : Cells α β E) : (E - α * β) ^ 2 ≤ 1 - β ^ 2 := by
  have h1 := h.k_abs
  have h2 : 0 ≤ 1 - β ^ 2 := le_trans (abs_nonneg _) h1
  have h3 : 1 - β ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
  calc (E - α * β) ^ 2 = |E - α * β| ^ 2 := (sq_abs _).symm
    _ ≤ (1 - β ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ 1 - β ^ 2 := by nlinarith

/-- Posterior denominators stay away from zero. -/
theorem denom_ge (h : Cells α β E) (h0 : 0 ≤ t) : 1 - t ≤ 1 + t * α := by
  have := h.abs_alpha; rw [abs_le] at this; nlinarith

theorem denom_le (h : Cells α β E) (h0 : 0 ≤ t) : 1 + t * α ≤ 1 + t := by
  have := h.abs_alpha; rw [abs_le] at this; nlinarith

/-- **Posterior ratio bound.** After a reliability-`t` observation of `X_i`,
`1 - m_j² ≥ c (1 - β²)`. -/
theorem one_sub_msq (h : Cells α β E) (h0 : 0 ≤ t) (h1 : t < 1) :
    cst t * (1 - β ^ 2) ≤ 1 - ((β + t * E) / (1 + t * α)) ^ 2 := by
  obtain ⟨c1, c2, c3, c4⟩ := h
  have hD1 := denom_ge ⟨c1, c2, c3, c4⟩ h0
  have hD2 := denom_le ⟨c1, c2, c3, c4⟩ h0
  have hb := Cells.abs_beta ⟨c1, c2, c3, c4⟩
  rw [abs_le] at hb
  set D := 1 + t * α with hD
  have hDpos : 0 < D := by linarith
  have hA : (1 - t) * (1 - β) ≤ D - (β + t * E) := by nlinarith
  have hB : (1 - t) * (1 + β) ≤ D + (β + t * E) := by nlinarith
  have hA0 : 0 ≤ (1 - t) * (1 - β) := mul_nonneg (by linarith) (by linarith)
  have hB0 : 0 ≤ (1 - t) * (1 + β) := mul_nonneg (by linarith) (by linarith)
  have hprod : (1 - t) ^ 2 * (1 - β ^ 2) ≤ D ^ 2 - (β + t * E) ^ 2 := by
    have := mul_le_mul hA hB hB0 (le_trans hA0 hA)
    nlinarith
  have e : 1 - ((β + t * E) / D) ^ 2 = (D ^ 2 - (β + t * E) ^ 2) / D ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have hDsq : D ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ hDpos.le hD2 2
  have hq : D ^ 2 / (1 + t) ^ 2 ≤ 1 := div_le_one_of_le₀ hDsq (by positivity)
  have hnn : 0 ≤ (1 - t) ^ 2 * (1 - β ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  calc cst t * (1 - β ^ 2) * D ^ 2 = (1 - t) ^ 2 * (1 - β ^ 2) * (D ^ 2 / (1 + t) ^ 2) := by
        unfold cst; field_simp
    _ ≤ (1 - t) ^ 2 * (1 - β ^ 2) * 1 := mul_le_mul_of_nonneg_left hq hnn
    _ ≤ D ^ 2 - (β + t * E) ^ 2 := by linarith

theorem cst_nonneg (t : ℝ) : 0 ≤ cst t := sq_nonneg _

theorem cst_le_one (h0 : 0 ≤ t) (h1 : t < 1) : cst t ≤ 1 := by
  unfold cst
  have : (1 - t) / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith) (by linarith)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lower bound on the softness of `j`** after observing `i` through the
BSC of reliability `t`. -/
theorem local_lower (h : Cells α β E) (h0 : 0 < t) (h1 : t < 1) :
    cst t * (1 - t) * t ^ 2 * (E - α * β) ^ 2 / 4 ≤
      (1 + t * α) / 2 * g ((β + t * E) / (1 + t * α)) +
        (1 - t * α) / 2 * g ((β - t * E) / (1 - t * α)) := by
  have hf := h.flip
  set k := E - α * β with hk
  have hDp := denom_ge h h0.le
  have hDm : 1 - t ≤ 1 - t * α := by
    have := denom_ge hf h0.le; linarith [show t * -α = -(t * α) by ring]
  have hDp' := denom_le h h0.le
  have hDm' : 1 - t * α ≤ 1 + t := by
    have := denom_le hf h0.le; linarith [show t * -α = -(t * α) by ring]
  set Dp := 1 + t * α
  set Dm := 1 - t * α
  have hDp0 : 0 < Dp := by linarith
  have hDm0 : 0 < Dm := by linarith
  set mp := (β + t * E) / Dp with hmp
  set mm := (β - t * E) / Dm with hmm
  have hc0 := cst_nonneg t
  have hc1 := cst_le_one h0.le h1
  -- posterior ratio bounds
  have rp : cst t * (1 - β ^ 2) ≤ 1 - mp ^ 2 := one_sub_msq h h0.le h1
  have rm : cst t * (1 - β ^ 2) ≤ 1 - mm ^ 2 := by
    have := one_sub_msq hf h0.le h1
    have e : (β + t * -E) / (1 + t * -α) = mm := by rw [hmm]; congr 1 <;> ring
    rwa [e] at this
  have hkb := h.k_sq
  have hb1 : 0 ≤ 1 - β ^ 2 := le_trans (sq_nonneg _) hkb
  have gp0 : 0 ≤ g mp := mul_nonneg (sq_nonneg _) (le_trans (mul_nonneg hc0 hb1) rp)
  have gm0 : 0 ≤ g mm := mul_nonneg (sq_nonneg _) (le_trans (mul_nonneg hc0 hb1) rm)
  have hwp : 0 ≤ Dp / 2 := by positivity
  have hwm : 0 ≤ Dm / 2 := by positivity
  -- the moves of the mean of `X_j`
  have ep : mp - β = t * k / Dp := by rw [hmp, hk]; field_simp; ring
  have em : mm - β = -(t * k / Dm) := by rw [hmm, hk]; field_simp; ring
  have ht2 : (1 - t) * t ^ 2 ≤ 1 := by nlinarith
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  by_cases hβ : β ^ 2 ≤ 1 / 4
  · -- Case 1: one of the two posterior means has magnitude at least `t |k|`.
    have hspread : (2 * t * |k|) ≤ |mp - mm| := by
      have e : mp - mm = t * k * (Dp + Dm) / (Dp * Dm) := by
        rw [show mp - mm = (mp - β) - (mm - β) by ring, ep, em]; field_simp; ring
      rw [e, abs_div, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by positivity : 0 < Dp + Dm),
        abs_of_pos (by positivity : 0 < Dp * Dm), le_div_iff₀ (by positivity)]
      have hsum : Dp + Dm = 2 := by simp only [Dp, Dm]; ring
      have hprod : Dp * Dm ≤ 1 := by simp only [Dp, Dm]; nlinarith [sq_nonneg (t * α)]
      rw [hsum]
      have : 0 ≤ t * |k| := mul_nonneg h0.le (abs_nonneg k)
      nlinarith
    have hbig : t * |k| ≤ |mp| ∨ t * |k| ≤ |mm| := by
      by_contra hne
      push_neg at hne
      have := abs_sub mp mm
      linarith
    have hsoft : ∀ m : ℝ, t * |k| ≤ |m| → cst t * (1 - β ^ 2) ≤ 1 - m ^ 2 →
        cst t * (3 / 4) * t ^ 2 * k ^ 2 ≤ g m := by
      intro m hm hr
      have hm2 : t ^ 2 * k ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs m, show t ^ 2 * k ^ 2 = (t * |k|) ^ 2 by rw [mul_pow, sq_abs]]
        exact pow_le_pow_left₀ (by positivity) hm 2
      have h34 : cst t * (3 / 4) ≤ 1 - m ^ 2 := by nlinarith
      unfold g
      have : 0 ≤ cst t * (3 / 4) := by positivity
      nlinarith [mul_le_mul hm2 h34 this (sq_nonneg m)]
    have hX : 0 ≤ cst t * (1 - t) * t ^ 2 * k ^ 2 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hA : cst t * (3 / 4) * t ^ 2 * k ^ 2 * ((1 - t) / 2) =
        3 / 8 * (cst t * (1 - t) * t ^ 2 * k ^ 2) := by ring
    have hgoal : cst t * (1 - t) * t ^ 2 * (E - α * β) ^ 2 / 4 =
        1 / 4 * (cst t * (1 - t) * t ^ 2 * k ^ 2) := by rw [hk]; ring
    rw [hgoal]
    rcases hbig with hb | hb
    · have := hsoft mp hb rp
      have hw : (1 - t) / 2 ≤ Dp / 2 := by linarith
      have : cst t * (3 / 4) * t ^ 2 * k ^ 2 * ((1 - t) / 2) ≤ Dp / 2 * g mp :=
        by rw [mul_comm (Dp / 2)]; exact mul_le_mul this hw (by linarith) gp0
      have : 0 ≤ Dm / 2 * g mm := mul_nonneg hwm gm0
      linarith [hX, hA]
    · have := hsoft mm hb rm
      have hw : (1 - t) / 2 ≤ Dm / 2 := by linarith
      have : cst t * (3 / 4) * t ^ 2 * k ^ 2 * ((1 - t) / 2) ≤ Dm / 2 * g mm :=
        by rw [mul_comm (Dm / 2)]; exact mul_le_mul this hw (by linarith) gm0
      have : 0 ≤ Dp / 2 * g mp := mul_nonneg hwp gp0
      linarith [hX, hA]
  · -- Case 2: the second moment of the posterior mean is at least `β² > 1/4`.
    push_neg at hβ
    have hmean : Dp / 2 * mp + Dm / 2 * mm = β := by
      have e1 : Dp / 2 * mp = (β + t * E) / 2 := by rw [hmp]; field_simp
      have e2 : Dm / 2 * mm = (β - t * E) / 2 := by rw [hmm]; field_simp
      rw [e1, e2]; ring
    have hw1 : Dp / 2 + Dm / 2 = 1 := by simp only [Dp, Dm]; ring
    have hsecond : β ^ 2 ≤ Dp / 2 * mp ^ 2 + Dm / 2 * mm ^ 2 := by
      have : Dp / 2 * mp ^ 2 + Dm / 2 * mm ^ 2 - (Dp / 2 * mp + Dm / 2 * mm) ^ 2 =
          Dp / 2 * (Dm / 2) * (mp - mm) ^ 2 := by
        have : Dm / 2 = 1 - Dp / 2 := by linarith
        rw [this]; ring
      rw [← hmean]
      nlinarith [mul_nonneg (mul_nonneg hwp hwm) (sq_nonneg (mp - mm))]
    have gp : cst t * k ^ 2 * mp ^ 2 ≤ g mp := by
      unfold g; nlinarith [mul_le_mul_of_nonneg_left hkb hc0, sq_nonneg mp]
    have gm : cst t * k ^ 2 * mm ^ 2 ≤ g mm := by
      unfold g; nlinarith [mul_le_mul_of_nonneg_left hkb hc0, sq_nonneg mm]
    have hck : 0 ≤ cst t * k ^ 2 := mul_nonneg hc0 hk2
    have : cst t * k ^ 2 * (1 / 4) ≤ Dp / 2 * g mp + Dm / 2 * g mm := by
      have h1 := mul_le_mul_of_nonneg_left gp hwp
      have h2 := mul_le_mul_of_nonneg_left gm hwm
      have h3 : cst t * k ^ 2 * (1 / 4) ≤ cst t * k ^ 2 * (Dp / 2 * mp ^ 2 + Dm / 2 * mm ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hck
      nlinarith
    have : cst t * (1 - t) * t ^ 2 * k ^ 2 / 4 ≤ cst t * k ^ 2 * (1 / 4) := by
      have := mul_le_mul_of_nonneg_left ht2 hck
      nlinarith
    linarith

/-- The variance created at `i` by a reliability-`ρ` observation of `j`. -/
noncomputable def varAt (α β E ρ : ℝ) : ℝ :=
  (1 + ρ * β) / 2 * ((α + ρ * E) / (1 + ρ * β) - α) ^ 2 +
    (1 - ρ * β) / 2 * ((α - ρ * E) / (1 - ρ * β) - α) ^ 2

theorem varAt_nonneg (h : Cells α β E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ varAt α β E ρ := by
  have hb := h.abs_beta; rw [abs_le] at hb
  unfold varAt
  have : 0 ≤ 1 + ρ * β := by nlinarith
  have : 0 ≤ 1 - ρ * β := by nlinarith
  positivity

/-- **Upper bound on the variance created at `i`.** -/
theorem local_upper (h : Cells α β E) (hρ0 : 0 ≤ ρ) (hρu : ρ ≤ u) (hu : u < 1) :
    varAt α β E ρ ≤ ρ ^ 2 * (E - α * β) ^ 2 / (1 - u) := by
  have hb := h.abs_beta; rw [abs_le] at hb
  have hp : 1 - u ≤ 1 + ρ * β := by nlinarith
  have hm : 1 - u ≤ 1 - ρ * β := by nlinarith
  have hu0 : 0 < 1 - u := by linarith
  have hp0 : 0 < 1 + ρ * β := by linarith
  have hm0 : 0 < 1 - ρ * β := by linarith
  have e1 : (1 + ρ * β) / 2 * ((α + ρ * E) / (1 + ρ * β) - α) ^ 2 =
      ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 + ρ * β)) := by field_simp; ring
  have e2 : (1 - ρ * β) / 2 * ((α - ρ * E) / (1 - ρ * β) - α) ^ 2 =
      ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 - ρ * β)) := by field_simp; ring
  unfold varAt
  rw [e1, e2]
  have hn : 0 ≤ ρ ^ 2 * (E - α * β) ^ 2 := by positivity
  have b1 : ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 + ρ * β)) ≤ ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 - u)) :=
    div_le_div_of_nonneg_left hn (by positivity) (by linarith)
  have b2 : ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 - ρ * β)) ≤ ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 - u)) :=
    div_le_div_of_nonneg_left hn (by positivity) (by linarith)
  have : ρ ^ 2 * (E - α * β) ^ 2 / (2 * (1 - u)) * 2 = ρ ^ 2 * (E - α * β) ^ 2 / (1 - u) := by
    field_simp
  linarith

/-- **Second moment decomposition** of the updated mean of `X_i`. -/
theorem local_second_moment (h : Cells α β E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 + ρ * β) / 2 * ((α + ρ * E) / (1 + ρ * β)) ^ 2 +
      (1 - ρ * β) / 2 * ((α - ρ * E) / (1 - ρ * β)) ^ 2 = α ^ 2 + varAt α β E ρ := by
  have hb := h.abs_beta; rw [abs_le] at hb
  have hp0 : 0 < 1 + ρ * β := by nlinarith
  have hm0 : 0 < 1 - ρ * β := by nlinarith
  unfold varAt
  field_simp
  ring

end LocalPair
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
