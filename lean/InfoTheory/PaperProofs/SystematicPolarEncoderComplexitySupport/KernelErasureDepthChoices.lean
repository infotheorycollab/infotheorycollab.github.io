import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePotential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit logarithmic stage lengths for uniform erasure polarization. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def kernelErasureAmplifier (l : ℕ) : ℝ := 2 * (l : ℝ) ^ 3

noncomputable def kernelErasureSuffixDepth (l : ℕ) (M : ℝ) : ℕ :=
  ⌈16 * (l : ℝ) * Real.logb 2 (2 * M)⌉₊

noncomputable def kernelErasureEntranceDepth (l : ℕ) (m : ℝ) (n : ℕ) : ℕ :=
  ⌈(((n : ℝ) + 1) * Real.log (kernelErasureAmplifier l) + 2 * Real.log (2 * m)) /
      (-Real.log (kernelContractionFactor l))⌉₊

noncomputable def kernelErasureEntranceThreshold (l n : ℕ) : ℝ :=
  (1 / kernelErasureAmplifier l) ^ (2 * (n + 1))

private theorem kernelErasureAmplifier_pos {l : ℕ} (hl : 2 ≤ l) : 0 < kernelErasureAmplifier l := by
  have h : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  unfold kernelErasureAmplifier
  positivity

private theorem kernelErasureAmplifier_ge_two {l : ℕ} (hl : 2 ≤ l) : 2 ≤ kernelErasureAmplifier l := by
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlR 3
  unfold kernelErasureAmplifier
  linarith only [h]

private theorem exp_neg_twice_log {x : ℝ} (hx : 0 < x) : Real.exp (-(2 * Real.log x)) = 1 / x ^ 2 := by
  rw [Real.exp_neg, show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num,
    Real.exp_nat_mul, Real.exp_log hx, one_div]

/-- The entrance threshold is small enough for the entire suffix loss budget. -/
theorem kernelErasureEntranceThreshold_bounds {l : ℕ} (hl : 2 ≤ l) (n : ℕ) :
    let δ := kernelErasureEntranceThreshold l n
    0 < δ ∧ δ ≤ 1 / 4 ∧ (l : ℝ) ^ n * ((l : ℝ) ^ 2 * δ) ≤ 1 / 2 := by
  let L : ℝ := l
  let B := kernelErasureAmplifier l
  let δ := kernelErasureEntranceThreshold l n
  have hL₂ : 2 ≤ L := by dsimp only [L]; exact_mod_cast hl
  have hL : 0 < L := by linarith only [hL₂]
  have hB : 0 < B := kernelErasureAmplifier_pos hl
  have hB₂ : 2 ≤ B := kernelErasureAmplifier_ge_two hl
  have hb : (1 / B : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hB₂
  have hb₁ : (1 / B : ℝ) ≤ 1 := hb.trans (by norm_num)
  have hδ : 0 < δ := pow_pos (one_div_pos.mpr hB) _
  have hδ₁ : δ ≤ 1 / 4 := by
    calc
      _ ≤ (1 / B : ℝ) ^ 2 := pow_le_pow_of_le_one (one_div_nonneg.mpr hB.le) hb₁ (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (one_div_nonneg.mpr hB.le) hb _
      _ = _ := by norm_num
  refine ⟨hδ, hδ₁, ?_⟩
  have hδSmall : δ ≤ (1 / B : ℝ) ^ (n + 1) :=
    pow_le_pow_of_le_one (one_div_nonneg.mpr hB.le) hb₁ (by omega)
  have hBL : L ≤ B := by
    have hL₁ : (1 : ℝ) ≤ L := by linarith only [hL₂]
    have hSq : (1 : ℝ) ≤ L ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL₁ 2
    change L ≤ 2 * L ^ 3
    nlinarith only [mul_le_mul_of_nonneg_left hSq hL.le, pow_nonneg hL.le 3]
  have hPower : L ^ n * L ^ 2 * 2 ≤ B ^ (n + 1) := by
    have hPow := pow_le_pow_left₀ hL.le hBL n
    have hBase : L ^ 2 * 2 ≤ B := by
      change L ^ 2 * 2 ≤ 2 * L ^ 3
      nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1 by linarith only [hL₂])]
    rw [pow_succ B n, mul_assoc]
    exact mul_le_mul hPow hBase (by positivity) (pow_nonneg hB.le _)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδSmall (by positivity)) (by positivity)).trans
  rw [div_pow, one_pow, ← mul_assoc, mul_one_div, div_le_iff₀ (pow_pos hB _)]
  linarith only [hPower]

/-- The two rounded stage lengths make each probability contribution at
    most 1/(4m²), with the suffix long enough for the target exponent M. -/
theorem kernelErasureDepths_probability_bounds {l : ℕ} (hl : 2 ≤ l) {m M : ℝ} (hm : 2 ≤ m) (hM : m + 2 ≤ M)
    (s : ℕ) :
    let n := kernelErasureSuffixDepth l M
    let k := kernelErasureEntranceDepth l m n
    let δ := kernelErasureEntranceThreshold l n
    let ρ := kernelContractionFactor l
    k ≤ s →
      ρ ^ s / Real.sqrt δ ≤ 1 / (4 * m ^ 2) ∧
      Real.exp (-(n : ℝ) / (8 * l)) ≤ 1 / (4 * m ^ 2) ∧
      Real.logb 2 M ≤ (n : ℝ) / (2 * l) := by
  let L : ℝ := l
  let n := kernelErasureSuffixDepth l M
  let k := kernelErasureEntranceDepth l m n
  let δ := kernelErasureEntranceThreshold l n
  let ρ := kernelContractionFactor l
  let B := kernelErasureAmplifier l
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast (show 0 < l by omega)
  have hm₀ : 0 < m := by linarith only [hm]
  have hM₀ : 0 < M := by linarith only [hm, hM]
  have hb : 0 < B := kernelErasureAmplifier_pos hl
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := kernelContractionFactor_unit hl
  have hLogρ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog₂₁ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  change k ≤ s →
    ρ ^ s / Real.sqrt δ ≤ 1 / (4 * m ^ 2) ∧
    Real.exp (-(n : ℝ) / (8 * L)) ≤ 1 / (4 * m ^ 2) ∧
    Real.logb 2 M ≤ (n : ℝ) / (2 * L)
  intro hs
  have hSreal : (k : ℝ) ≤ s := by exact_mod_cast hs
  have hDepth : ((n : ℝ) + 1) * Real.log B + 2 * Real.log (2 * m) ≤ (s : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hLogρ).mp ((Nat.le_ceil _).trans hSreal)
  have hDepthN : 16 * L * Real.logb 2 (2 * M) ≤ (n : ℝ) := Nat.le_ceil _
  have hLogM : Real.logb 2 M ≤ Real.logb 2 (2 * M) :=
    Real.logb_le_logb_of_le (by norm_num) hM₀ (by linarith only [hM₀])
  have hLogM₀ : 0 ≤ Real.logb 2 (2 * M) := Real.logb_nonneg (by norm_num) (by linarith only [hm, hM])
  have hLogm : Real.log (2 * m) ≤ Real.logb 2 (2 * M) := by
    calc
      _ ≤ Real.log (2 * M) := Real.log_le_log (by positivity) (by linarith only [hM])
      _ ≤ _ := by
        unfold Real.logb
        apply (le_div_iff₀ hLog₂).mpr
        exact mul_le_of_le_one_right (Real.log_nonneg (by linarith only [hm, hM])) hLog₂₁
  have hTarget : Real.exp (-(2 * Real.log (2 * m))) = 1 / (4 * m ^ 2) := by
    rw [exp_neg_twice_log (show 0 < 2 * m by positivity), mul_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hSqrt : Real.sqrt δ = (1 / B : ℝ) ^ (n + 1) := by
      dsimp [δ, kernelErasureEntranceThreshold, B]
      rw [show 2 * (n + 1) = (n + 1) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    have hExp : (ρ ^ s) / Real.sqrt δ = Real.exp ((s : ℝ) * Real.log ρ + ((n : ℝ) + 1) * Real.log B) := by
      rw [hSqrt, Real.exp_add]
      rw [Real.exp_nat_mul, Real.exp_log hρ.1,
        show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast <;> rfl,
        Real.exp_nat_mul, Real.exp_log hb, div_pow, one_pow, div_div_eq_mul_div, div_one]
    rw [hExp, ← hTarget]
    apply Real.exp_le_exp.mpr
    linarith only [hDepth]
  · have he : 2 * Real.log (2 * m) ≤ (n : ℝ) / (8 * L) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * L)).mpr
      have h := mul_le_mul_of_nonneg_left hLogm (show 0 ≤ 16 * L by positivity)
      nlinarith only [h, hDepthN]
    rw [← hTarget]
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg he
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mpr
    nlinarith only [hDepthN, mul_le_mul_of_nonneg_right hLogM (show 0 ≤ 2 * L by positivity),
      mul_nonneg hLogM₀ hL.le]

/-- Both stages together have length at most a kernel-size-dependent
    multiple of log₂ M. -/
theorem kernelErasureDepths_log_bound {l : ℕ} (hl : 2 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m M : ℝ}, 2 ≤ m → m + 2 ≤ M →
      (let n := kernelErasureSuffixDepth l M
       let k := kernelErasureEntranceDepth l m n
       ((k + n : ℕ) : ℝ) ≤ C * Real.logb 2 M) := by
  let L : ℝ := l
  let B := kernelErasureAmplifier l
  let D := -Real.log (kernelContractionFactor l)
  let A := ((32 * L + 2) * Real.log B + 4) / D
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast (show 0 < l by omega)
  have hB : 0 < B := kernelErasureAmplifier_pos hl
  have hLogB : 0 ≤ Real.log B := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (kernelErasureAmplifier_ge_two hl))
  have hρ := kernelContractionFactor_unit hl
  have hD : 0 < D := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  refine ⟨32 * L + 2 + A, by linarith only [hL, hA], ?_⟩
  intro m M hm hM
  let x := Real.logb 2 M
  let n := kernelErasureSuffixDepth l M
  let k := kernelErasureEntranceDepth l m n
  have hm₀ : 0 < m := by linarith only [hm]
  have hM₀ : 0 < M := by linarith only [hM, hm]
  have hx : 1 ≤ x := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hm, hM] : 2 ≤ M)
    simpa only [x, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hLogProduct : Real.logb 2 (2 * M) = 1 + x := by
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hM₀.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hN : (n : ℝ) ≤ (32 * L + 1) * x := by
    have h₀ : 0 ≤ 16 * L * Real.logb 2 (2 * M) := by rw [hLogProduct]; positivity
    have h : (n : ℝ) ≤ 16 * L * (1 + x) + 1 := by
      have hCeil : (n : ℝ) ≤ 16 * L * Real.logb 2 (2 * M) + 1 := (Nat.ceil_lt_add_one h₀).le
      rwa [hLogProduct] at hCeil
    nlinarith only [h, hx, mul_nonneg hL.le (sub_nonneg.mpr hx)]
  have hLogM : Real.log (2 * m) ≤ 2 * x := by
    have h := Real.log_le_log (by positivity : 0 < 2 * m) (by linarith only [hM] : 2 * m ≤ 2 * M)
    have h₂ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have he : Real.log (2 * M) = (1 + x) * Real.log 2 := by
      rw [← hLogProduct, Real.logb, div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
    rw [he] at h
    have hUpper := mul_le_of_le_one_right (by linarith only [hx] : 0 ≤ 1 + x) h₂
    linarith only [h.trans hUpper, hx]
  have hK : (k : ℝ) ≤ A * x + 1 := by
    have hmLog : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith only [hm])
    have hNumerator : 0 ≤ ((n : ℝ) + 1) * Real.log B + 2 * Real.log (2 * m) := by positivity
    have h := (Nat.ceil_lt_add_one (div_nonneg hNumerator hD.le)).le
    change (k : ℝ) ≤ _ at h
    apply h.trans
    apply add_le_add_left
    have hN' : (n : ℝ) + 1 ≤ (32 * L + 2) * x := by linarith only [hN, hx]
    have hN'' := mul_le_mul_of_nonneg_right hN' hLogB
    have hUpper : ((n : ℝ) + 1) * Real.log B + 2 * Real.log (2 * m) ≤
        (((32 * L + 2) * Real.log B + 4) * x) := by nlinarith only [hN'', hLogM]
    convert div_le_div_of_nonneg_right hUpper hD.le using 1
    dsimp only [A]
    ring
  change ((k + n : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith only [hK, hN, hx]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
