import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic depth estimates with an arbitrary real kernel base. -/

open Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem kernelLogScale_eventually_bounds {b : ℝ} (hb : 2 ≤ b) (f : ℕ → ℝ) {β β' : ℝ}
    (hβ : 0 < β) (hβ' : β < β')
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ b ^ (β * (m : ℝ))) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ Real.logb b (m : ℝ) ∧ Real.logb b (m : ℝ) ≤ Real.logb b (m + f m) ∧
      Real.logb b (m + f m) ≤ β' * (m : ℝ) := by
  have hb₁ : 1 < b := by linarith only [hb]
  have hb₀ := zero_lt_one.trans hb₁
  have hLog := (Real.isLittleO_logb_id_atTop (b := b)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hGap := sub_pos.mpr hβ'
  filter_upwards [hf, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b,
    (tendsto_order.1 hLog).2 β hβ, eventually_ge_atTop ⌈1 / (β' - β)⌉₊] with m hfm hm hSlow hLarge
  have hm₀ := hb₀.trans_le hm
  have hmExp : (m : ℝ) ≤ b ^ (β * (m : ℝ)) := by
    have h : Real.logb b (m : ℝ) / m < β := hSlow
    exact (Real.logb_le_iff_le_rpow hb₁ hm₀).mp ((div_lt_iff₀ hm₀).mp h).le
  have hMono := Real.logb_le_logb_of_le hb₁ hb₀ hm
  rw [Real.logb_self_eq_one hb₁] at hMono
  have hUpper : Real.logb b (m + f m) ≤ 1 + β * (m : ℝ) := by
    have h₁ : (m : ℝ) + f m ≤ 2 * b ^ (β * (m : ℝ)) := by linarith only [hmExp, hfm.2]
    have h₂ := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hb₀.le (β * (m : ℝ)))
    have h := Real.logb_le_logb_of_le hb₁ (show 0 < (m : ℝ) + f m by linarith only [hm₀, hfm.1]) (h₁.trans h₂)
    rwa [Real.logb_mul hb₀.ne' (Real.rpow_pos_of_pos hb₀ _).ne',
      Real.logb_self_eq_one hb₁, Real.logb_rpow hb₀ hb₁.ne'] at h
  have hCeil : 1 / (β' - β) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLarge)
  refine ⟨hMono, Real.logb_le_logb_of_le hb₁ hm₀ (by linarith only [hfm.1]), ?_⟩
  nlinarith only [hUpper, (div_le_iff₀ hGap).mp hCeil]

theorem kernel_depth_necessary_margin {l j : ℕ} (hl : 2 ≤ l) {E A η v : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hη : 0 < η) (hη₁ : η ≤ 1) (hv : 0 ≤ v)
    (hDepth : j ≤ ⌊(1 - η) / E * A⌋₊) (hLarge : 4 * v / E ≤ η ^ 3 * A) :
    let d := η * A / 2
    0 < d ∧ (j : ℝ) * v / d ^ 2 ≤ η ∧
      (l : ℝ) ^ ((j : ℝ) * E + d) ≤ (l : ℝ) ^ ((1 - η / 2) * A) := by
  dsimp only
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hCoeff : 0 ≤ (1 - η) / E := div_nonneg (sub_nonneg.mpr hη₁) hE.le
  have hJR : (j : ℝ) ≤ (1 - η) / E * A :=
    (by exact_mod_cast hDepth : (j : ℝ) ≤ (⌊(1 - η) / E * A⌋₊ : ℕ)).trans
      (Nat.floor_le (mul_nonneg hCoeff hA.le))
  have hjE : (j : ℝ) * E ≤ (1 - η) * A := by
    have he : (1 - η) / E * A * E = (1 - η) * A := by field_simp [hE.ne']
    rw [← he]
    exact mul_le_mul_of_nonneg_right hJR hE.le
  have hjA : (j : ℝ) * E ≤ A := by nlinarith only [hjE, mul_nonneg hη.le hA.le]
  refine ⟨by positivity, ?_, Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hjE])⟩
  have hTerm : (j : ℝ) * v ≤ A * (v / E) := by
    rw [← mul_div_assoc, le_div_iff₀ hE]
    convert mul_le_mul_of_nonneg_right hjA hv using 1
    ring
  apply (div_le_iff₀ (show 0 < (η * A / 2) ^ 2 by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hLarge hA.le
  apply hTerm.trans
  apply (mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 4)).mp
  calc
    _ = (4 * v / E) * A := by ring
    _ ≤ η ^ 3 * A * A := h
    _ = _ := by ring

theorem kernel_depth_sufficient_margin {l s n : ℕ} (hl : 2 ≤ l) {E A η v : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hWarm : (s : ℝ) * E ≤ η * A / 4)
    (hDepth : ⌈(1 + η) / E * A⌉₊ ≤ s + n) (hLarge : 16 * v ≤ η ^ 3 * (n : ℝ) * E ^ 2) :
    let d := η * (n : ℝ) * E / 4
    0 < d ∧ (n : ℝ) * v / d ^ 2 ≤ η ∧ (l : ℝ) ^ A ≤ (l : ℝ) ^ ((n : ℝ) * E - d) := by
  dsimp only
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hDepthR : (1 + η) / E * A ≤ (s : ℝ) + n := (Nat.le_ceil _).trans (by exact_mod_cast hDepth)
  have hnE : (1 + 3 * η / 4) * A ≤ (n : ℝ) * E := by
    have h := mul_le_mul_of_nonneg_right hDepthR hE.le
    have he : (1 + η) / E * A * E = (1 + η) * A := by field_simp [hE.ne']
    rw [he] at h
    linarith only [h, hWarm, add_mul (s : ℝ) (n : ℝ) E]
  have hn : 0 < (n : ℝ) := by
    have h := (mul_pos (show 0 < 1 + 3 * η / 4 by positivity) hA).trans_le hnE
    exact pos_of_mul_pos_left h hE.le
  refine ⟨by positivity, ?_, Real.rpow_le_rpow_of_exponent_le hL ?_⟩
  · apply (div_le_iff₀ (show 0 < (η * (n : ℝ) * E / 4) ^ 2 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hLarge hn.le]
  · have hc : 0 ≤ 1 - η / 4 := by linarith only [hη₁]
    have h₁ : 1 ≤ (1 - η / 4) * (1 + 3 * η / 4) := by
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁), hη]
    have h₂ := mul_le_mul_of_nonneg_left hnE hc
    nlinarith only [h₂, mul_le_mul_of_nonneg_right h₁ hA.le]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
