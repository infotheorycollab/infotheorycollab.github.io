import Mathlib

/-!
# Residual-state parameters `b_β ≤ g_β ≤ d_β` (Lemma 1, part 2)

Arithmetic, geometric and harmonic residual-state parameters of the two-receiver model,
equations (d-def), (g-def), (b-def) of the paper.
-/

open Real

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- `d_β = (Q₁ + Q₂ - 2β√(Q₁Q₂))/4`. -/
noncomputable def dBeta (Q1 Q2 β : ℝ) : ℝ := (Q1 + Q2 - 2 * β * Real.sqrt (Q1 * Q2)) / 4

/-- `g_β = √(Q₁Q₂)(1-β)/2`. -/
noncomputable def gBeta (Q1 Q2 β : ℝ) : ℝ := Real.sqrt (Q1 * Q2) * (1 - β) / 2

/-- `b_β`, with the convention `b_{-1} = Q₁` when `Q₁ = Q₂`. -/
noncomputable def bBeta (Q1 Q2 β : ℝ) : ℝ :=
  if β = -1 ∧ Q1 = Q2 then Q1
  else Q1 * Q2 * (1 - β ^ 2) / (Q1 + Q2 + 2 * β * Real.sqrt (Q1 * Q2))

lemma sqrt_mul_self_eq' {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) :
    Real.sqrt (Q1 * Q2) = Real.sqrt Q1 * Real.sqrt Q2 :=
  Real.sqrt_mul h1.le Q2

/-- `d_β - g_β = (√Q₁ - √Q₂)²/4`. -/
lemma dBeta_sub_gBeta {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (β : ℝ) :
    dBeta Q1 Q2 β - gBeta Q1 Q2 β = (Real.sqrt Q1 - Real.sqrt Q2) ^ 2 / 4 := by
  unfold dBeta gBeta
  rw [sqrt_mul_self_eq' h1 h2]
  have hs := Real.sq_sqrt h1.le
  have ht := Real.sq_sqrt h2.le
  nlinarith [hs, ht]

lemma sqrt_eq_iff_eq {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) :
    Real.sqrt Q1 = Real.sqrt Q2 ↔ Q1 = Q2 := by
  constructor
  · intro h
    have := congrArg (· ^ 2) h
    simpa [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le] using this
  · intro h; rw [h]

/-- Lemma 1(2): `g_β ≤ d_β`, with equality iff `Q₁ = Q₂`. -/
theorem gBeta_le_dBeta {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (β : ℝ) :
    gBeta Q1 Q2 β ≤ dBeta Q1 Q2 β := by
  have := dBeta_sub_gBeta h1 h2 β
  nlinarith [sq_nonneg (Real.sqrt Q1 - Real.sqrt Q2)]

theorem gBeta_eq_dBeta_iff {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (β : ℝ) :
    gBeta Q1 Q2 β = dBeta Q1 Q2 β ↔ Q1 = Q2 := by
  have h := dBeta_sub_gBeta h1 h2 β
  rw [← sqrt_eq_iff_eq h1 h2]
  constructor
  · intro he
    have : (Real.sqrt Q1 - Real.sqrt Q2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro he
    rw [he, sub_self] at h
    linarith

/-- In the non-degenerate branch, `g_β - b_β = √(Q₁Q₂)(1-β)(√Q₁-√Q₂)²/(2D₀)`. -/
lemma gBeta_sub_bBeta {Q1 Q2 β : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb : -1 < β) :
    gBeta Q1 Q2 β - bBeta Q1 Q2 β =
      Real.sqrt Q1 * Real.sqrt Q2 * (1 - β) * (Real.sqrt Q1 - Real.sqrt Q2) ^ 2 /
        (2 * (Q1 + Q2 + 2 * β * (Real.sqrt Q1 * Real.sqrt Q2))) := by
  have hne : ¬(β = -1 ∧ Q1 = Q2) := fun h => by linarith [h.1]
  unfold gBeta bBeta
  rw [if_neg hne, sqrt_mul_self_eq' h1 h2]
  set s := Real.sqrt Q1 with hsdef
  set t := Real.sqrt Q2 with htdef
  have hs : 0 < s := Real.sqrt_pos.mpr h1
  have ht : 0 < t := Real.sqrt_pos.mpr h2
  have hs2 : s ^ 2 = Q1 := Real.sq_sqrt h1.le
  have ht2 : t ^ 2 = Q2 := Real.sq_sqrt h2.le
  have hD : 0 < Q1 + Q2 + 2 * β * (s * t) := by
    rw [← hs2, ← ht2]; nlinarith [sq_nonneg (s - t), mul_pos hs ht]
  rw [← hs2, ← ht2] at hD ⊢
  rw [div_sub_div _ _ (two_ne_zero) hD.ne',
    div_eq_div_iff (mul_ne_zero two_ne_zero hD.ne') (mul_ne_zero two_ne_zero hD.ne')]
  ring

/-- Lemma 1(2): `0 ≤ b_β ≤ g_β ≤ d_β` for `Q₁, Q₂ > 0`, `β ∈ [-1, 1]`. -/
theorem bBeta_chain {Q1 Q2 β : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb1 : -1 ≤ β) (hb2 : β ≤ 1) :
    0 ≤ bBeta Q1 Q2 β ∧ bBeta Q1 Q2 β ≤ gBeta Q1 Q2 β ∧ gBeta Q1 Q2 β ≤ dBeta Q1 Q2 β := by
  refine ⟨?_, ?_, gBeta_le_dBeta h1 h2 β⟩
  · unfold bBeta
    split_ifs with h
    · exact h1.le
    · apply div_nonneg
      · have : 0 ≤ 1 - β ^ 2 := by nlinarith
        positivity
      · rw [sqrt_mul_self_eq' h1 h2]
        have hs2 := Real.sq_sqrt h1.le
        have ht2 := Real.sq_sqrt h2.le
        nlinarith [sq_nonneg (Real.sqrt Q1 - Real.sqrt Q2),
          mul_nonneg (Real.sqrt_nonneg Q1) (Real.sqrt_nonneg Q2)]
  · rcases eq_or_lt_of_le hb1 with hbe | hbl
    · subst hbe
      by_cases hq : Q1 = Q2
      · unfold bBeta gBeta
        rw [if_pos ⟨rfl, hq⟩, hq, Real.sqrt_mul_self h2.le]
        linarith
      · unfold bBeta gBeta
        rw [if_neg (fun h => hq h.2)]
        norm_num
    · have := gBeta_sub_bBeta h1 h2 hbl
      have hs := Real.sqrt_pos.mpr h1
      have ht := Real.sqrt_pos.mpr h2
      have hs2 := Real.sq_sqrt h1.le
      have ht2 := Real.sq_sqrt h2.le
      have hD : 0 < Q1 + Q2 + 2 * β * (Real.sqrt Q1 * Real.sqrt Q2) := by
        have hst := mul_pos hs ht
        have hb' : 0 < 1 + β := by linarith
        nlinarith [sq_nonneg (Real.sqrt Q1 - Real.sqrt Q2), mul_pos hst hb', hs2, ht2]
      have : 0 ≤ Real.sqrt Q1 * Real.sqrt Q2 * (1 - β) * (Real.sqrt Q1 - Real.sqrt Q2) ^ 2 /
          (2 * (Q1 + Q2 + 2 * β * (Real.sqrt Q1 * Real.sqrt Q2))) := by
        apply div_nonneg
        · have : 0 ≤ 1 - β := by linarith
          positivity
        · positivity
      linarith

/-- Lemma 1(2): `b_β = g_β` iff `Q₁ = Q₂` or `β = 1`. -/
theorem bBeta_eq_gBeta_iff {Q1 Q2 β : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb1 : -1 ≤ β)
    (hb2 : β ≤ 1) : bBeta Q1 Q2 β = gBeta Q1 Q2 β ↔ Q1 = Q2 ∨ β = 1 := by
  rcases eq_or_lt_of_le hb1 with hbe | hbl
  · subst hbe
    by_cases hq : Q1 = Q2
    · unfold bBeta gBeta
      rw [if_pos ⟨rfl, hq⟩, hq, Real.sqrt_mul_self h2.le]
      simp only [true_or, iff_true]
      ring
    · unfold bBeta gBeta
      rw [if_neg (fun h => hq h.2)]
      have : 0 < Real.sqrt (Q1 * Q2) := by positivity
      constructor
      · intro h; norm_num at h; linarith
      · rintro (h | h)
        · exact absurd h hq
        · norm_num at h
  · have h := gBeta_sub_bBeta h1 h2 hbl
    have hs := Real.sqrt_pos.mpr h1
    have ht := Real.sqrt_pos.mpr h2
    have hs2 := Real.sq_sqrt h1.le
    have ht2 := Real.sq_sqrt h2.le
    have hD : 0 < Q1 + Q2 + 2 * β * (Real.sqrt Q1 * Real.sqrt Q2) := by
      have hst := mul_pos hs ht
      have hb' : 0 < 1 + β := by linarith
      nlinarith [sq_nonneg (Real.sqrt Q1 - Real.sqrt Q2), mul_pos hst hb', hs2, ht2]
    rw [← sqrt_eq_iff_eq h1 h2]
    constructor
    · intro he
      have hz : Real.sqrt Q1 * Real.sqrt Q2 * (1 - β) * (Real.sqrt Q1 - Real.sqrt Q2) ^ 2 /
          (2 * (Q1 + Q2 + 2 * β * (Real.sqrt Q1 * Real.sqrt Q2))) = 0 := by linarith
      rw [div_eq_zero_iff] at hz
      rcases hz with hz | hz
      · rcases mul_eq_zero.mp hz with hz | hz
        · rcases mul_eq_zero.mp hz with hz | hz
          · exact absurd hz (by positivity)
          · right; linarith
        · left
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
          linarith
      · exact absurd hz (by positivity)
    · rintro (he | he)
      · rw [he, sub_self] at h
        simp at h
        linarith
      · subst he
        simp at h
        linarith

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
