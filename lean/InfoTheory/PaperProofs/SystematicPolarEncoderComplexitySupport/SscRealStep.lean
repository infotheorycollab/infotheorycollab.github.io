import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! The exact signs of the real-valued updates at a Rate-1 node. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A hard decision with a zero LLR decoded as zero. -/
noncomputable def hardBit (a : ℝ) : ZMod 2 := if a < 0 then 1 else 0

noncomputable def llrMinus (a b : ℝ) : ℝ :=
  2 * Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2))

noncomputable def llrPlus (a b : ℝ) (c : ZMod 2) : ℝ :=
  (if c = 0 then a else -a) + b

@[simp]
theorem llrMinus_zero_left (b : ℝ) : llrMinus 0 b = 0 := by
  simp [llrMinus, Real.artanh_zero]

private theorem tanh_mem (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

private theorem tanh_half_neg (a : ℝ) : Real.tanh (a / 2) < 0 ↔ a < 0 := by
  have h₀ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h := Real.artanh_lt_artanh_iff (tanh_mem (a / 2)) h₀
  rw [Real.artanh_tanh, Real.artanh_zero] at h
  exact h.symm.trans (by constructor <;> intro ha <;> linarith)

private theorem tanh_half_ne {a : ℝ} (ha : a ≠ 0) : Real.tanh (a / 2) ≠ 0 := by
  intro h
  have he := congrArg Real.artanh h
  rw [Real.artanh_tanh, Real.artanh_zero] at he
  exact ha (by linarith)

private theorem product_tanh_mem (a b : ℝ) :
    Real.tanh (a / 2) * Real.tanh (b / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  rw [abs_mul]
  calc
    _ ≤ |Real.tanh (a / 2)| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (b / 2)).le (abs_nonneg _)
    _ < _ := by simpa using Real.abs_tanh_lt_one (a / 2)

theorem llrMinus_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : llrMinus a b ≠ 0 := by
  intro h
  have h₀ : Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2)) = 0 := by
    dsimp [llrMinus] at h
    linarith
  have hz := congrArg Real.tanh h₀
  rw [Real.tanh_artanh (product_tanh_mem a b), Real.tanh_zero] at hz
  exact (mul_ne_zero (tanh_half_ne ha) (tanh_half_ne hb)) hz

private theorem llrMinus_neg (a b : ℝ) :
    llrMinus a b < 0 ↔ Real.tanh (a / 2) * Real.tanh (b / 2) < 0 := by
  have h₀ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h := Real.artanh_lt_artanh_iff (product_tanh_mem a b) h₀
  rw [Real.artanh_zero] at h
  unfold llrMinus
  have htwo : 2 * Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2)) < 0 ↔
      Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2)) < 0 := by
    constructor <;> intro he <;> linarith
  exact htwo.trans h

theorem hardBit_llrMinus {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hardBit (llrMinus a b) = hardBit a + hardBit b := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hta := (tanh_half_neg a).mpr ha
    rcases lt_or_gt_of_ne hb with hb | hb
    · have htb := (tanh_half_neg b).mpr hb
      have h : ¬llrMinus a b < 0 := fun h =>
        (not_lt_of_ge (mul_pos_of_neg_of_neg hta htb).le) ((llrMinus_neg a b).mp h)
      simp [hardBit, ha, hb, h, show (1 : ZMod 2) + 1 = 0 by decide]
    · have htb : 0 < Real.tanh (b / 2) :=
        lt_of_le_of_ne (le_of_not_gt (by simpa [tanh_half_neg] using hb.not_gt))
          (Ne.symm (tanh_half_ne hb.ne'))
      simp [hardBit, ha, hb.not_gt, (llrMinus_neg a b).mpr (mul_neg_of_neg_of_pos hta htb)]
  · have hta : 0 < Real.tanh (a / 2) :=
      lt_of_le_of_ne (le_of_not_gt (by simpa [tanh_half_neg] using ha.not_gt))
        (Ne.symm (tanh_half_ne ha.ne'))
    rcases lt_or_gt_of_ne hb with hb | hb
    · have htb := (tanh_half_neg b).mpr hb
      simp [hardBit, ha.not_gt, hb, (llrMinus_neg a b).mpr (mul_neg_of_pos_of_neg hta htb)]
    · have htb : 0 < Real.tanh (b / 2) :=
        lt_of_le_of_ne (le_of_not_gt (by simpa [tanh_half_neg] using hb.not_gt))
          (Ne.symm (tanh_half_ne hb.ne'))
      have h : ¬llrMinus a b < 0 := fun h =>
        (not_lt_of_ge (mul_pos hta htb).le) ((llrMinus_neg a b).mp h)
      simp [hardBit, ha.not_gt, hb.not_gt, h]

theorem rateOne_plus_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    llrPlus a b (hardBit (llrMinus a b)) ≠ 0 ∧
      hardBit (llrPlus a b (hardBit (llrMinus a b))) = hardBit b := by
  rw [hardBit_llrMinus ha hb]
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · have hp : a + b < 0 := by linarith
    simp [llrPlus, hardBit, ha, hb, hp.ne, hp, show (1 : ZMod 2) + 1 = 0 by decide]
  · have hp : 0 < -a + b := by linarith
    simp [llrPlus, hardBit, ha, hb.not_gt, hp.ne', hp.not_gt]
  · have hp : -a + b < 0 := by linarith
    simp [llrPlus, hardBit, ha.not_gt, hb, hp.ne, hp]
  · have hp : 0 < a + b := by linarith
    simp [llrPlus, hardBit, ha.not_gt, hb.not_gt, hp.ne', hp.not_gt]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
