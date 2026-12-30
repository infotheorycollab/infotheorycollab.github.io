import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPotentialTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTwoStage
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.EntropyContraction
import Mathlib.Algebra.Order.Floor.Semiring

/-! The explicit first-stage stopping probability in the two-stage polarization bound. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def entropyEntranceThreshold (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * (n + 2))

theorem entropyEntranceThreshold_pos (n : ℕ) : 0 < entropyEntranceThreshold n := by
  unfold entropyEntranceThreshold
  positivity

theorem entropyEntranceThreshold_le_quarter (n : ℕ) : entropyEntranceThreshold n ≤ 1 / 4 := by
  unfold entropyEntranceThreshold
  simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (show 2 ≤ 2 * (n + 2) by omega))

private theorem sqrtEntropyPotential_le_half {H : ℝ} : sqrtEntropyPotential H ≤ 1 / 2 := by
  unfold sqrtEntropyPotential
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · nlinarith [sq_nonneg (H - 1 / 2)]

private theorem sqrtEntropyPotential_lower_for_middle (n : ℕ) {H : ℝ}
    (hlo : entropyEntranceThreshold n < H) (hhi : entropyEntranceThreshold n < 1 - H) :
    (1 / 2 : ℝ) ^ (n + 3) ≤ sqrtEntropyPotential H := by
  let δ := entropyEntranceThreshold n
  have hd0 : 0 ≤ δ := (entropyEntranceThreshold_pos n).le
  have hd1 : δ ≤ 1 / 4 := entropyEntranceThreshold_le_quarter n
  have hp := mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr hhi.le)
  have hq := mul_nonneg hd0 (show 0 ≤ 3 / 4 - δ by linarith)
  have hlo0 : 0 ≤ H := hd0.trans hlo.le
  have hhi0 : 0 ≤ 1 - H := hd0.trans hhi.le
  unfold sqrtEntropyPotential
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hlo0 hhi0), ← pow_mul]
  have heq : (1 / 2 : ℝ) ^ ((n + 3) * 2) = δ / 4 := by
    dsimp [δ, entropyEntranceThreshold]
    rw [show (n + 3) * 2 = 2 * (n + 2) + 2 by omega, pow_add]
    norm_num [div_eq_mul_inv]
  rw [heq]
  nlinarith only [hp, hq]

private theorem polarFirstStage_power_bound {rho m : ℝ} (hrho : rho ∈ Set.Ioo (0 : ℝ) 1) (hm : 2 ≤ m)
    (k n : ℕ) (hk : (n + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / rho) ≤ (k : ℝ)) :
    rho ^ k * 2 ^ (n + 2) ≤ 1 / (4 * m ^ 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : 0 < m := by linarith
  have hlogρ : Real.log rho < 0 := Real.log_neg hrho.1 hrho.2
  have hden : 0 < InfoTheory.log2 (1 / rho) := by
    unfold InfoTheory.log2
    rw [one_div, Real.log_inv]
    exact div_pos (neg_pos.mpr hlogρ) hL
  have hlin := (div_le_iff₀ hden).1 hk
  unfold InfoTheory.log2 at hlin
  rw [one_div, Real.log_inv] at hlin
  have hmul := mul_le_mul_of_nonneg_right hlin hL.le
  rw [mul_assoc (k : ℝ), div_mul_cancel₀ _ hL.ne'] at hmul
  have hmul' : ((n : ℝ) + 2) * Real.log 2 + 2 * Real.log (2 * m) ≤ (k : ℝ) * -Real.log rho := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hL.ne'] at hmul
    linarith only [hmul]
  have hexp := Real.exp_le_exp.mpr (show ((k : ℝ) * Real.log rho + ((n + 2 : ℕ) : ℝ) * Real.log 2) ≤
      -((2 : ℕ) * Real.log (2 * m)) by push_cast; linarith only [hmul'])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hrho.1,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < 2 * m)] at hexp
  simpa only [one_div, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hexp

theorem polarFirstStage_fraction_le {Channel : Type*} (minus plus : Channel → Channel) (H : Channel → ℝ)
    {rho m : ℝ} (hrho : rho ∈ Set.Ioo (0 : ℝ) 1) (hm : 2 ≤ m)
    (hstep : ∀ U, (sqrtEntropyPotential (H (minus U)) + sqrtEntropyPotential (H (plus U))) / 2 ≤
      rho * sqrtEntropyPotential (H U))
    (k n : ℕ) (hk : (n + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / rho) ≤ (k : ℝ))
    (U : Channel) :
    wordEventFraction (fun w : Word k =>
      entropyEntranceThreshold n < H (syntheticPrefix minus plus U (List.ofFn w)) ∧
      entropyEntranceThreshold n < 1 - H (syntheticPrefix minus plus U (List.ofFn w))) ≤ 1 / (4 * m ^ 2) := by
  classical
  let event := fun w : Word k => entropyEntranceThreshold n < H (syntheticPrefix minus plus U (List.ofFn w)) ∧
    entropyEntranceThreshold n < 1 - H (syntheticPrefix minus plus U (List.ofFn w))
  let _ : DecidablePred event := Classical.decPred event
  let κ := (1 / 2 : ℝ) ^ (n + 3)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have h := polarPotential_fraction_le minus plus (fun U => sqrtEntropyPotential (H U))
    hrho.1.le hκ (fun U => Real.sqrt_nonneg _) (fun U => by linarith only [hstep U]) k U event
    (fun w hw => sqrtEntropyPotential_lower_for_middle n hw.1 hw.2)
  have hb : (1 / 2 : ℝ) / κ = (2 : ℝ) ^ (n + 2) := by
    dsimp [κ]
    rw [one_div, inv_pow, div_inv_eq_mul, show n + 3 = n + 2 + 1 by omega, pow_succ]
    norm_num
    ring
  calc
    wordEventFraction event ≤ rho ^ k * sqrtEntropyPotential (H U) / κ := h
    _ ≤ rho ^ k * (1 / 2) / κ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqrtEntropyPotential_le_half (pow_nonneg hrho.1.le _)) hκ.le
    _ = rho ^ k * 2 ^ (n + 2) := by rw [mul_div_assoc, hb]
    _ ≤ _ := polarFirstStage_power_bound hrho hm k n hk

noncomputable def polarSuffixDepth (M : ℝ) : ℕ := ⌈12 * InfoTheory.log2 (2 * M)⌉₊

noncomputable def polarPrefixDepth (rho m : ℝ) (n : ℕ) : ℕ :=
  ⌈(n + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / rho)⌉₊

/-- The two printed ceilings fit beneath a universal multiple of `log₂ M`. -/
theorem polarStageDepth_log_bound {rho : ℝ} (hrho : rho ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ m M : ℝ, 2 ≤ m → m + 2 ≤ M →
      polarPrefixDepth rho m (polarSuffixDepth M) + polarSuffixDepth M ≤ ⌈C * InfoTheory.log2 M⌉₊ := by
  let D := InfoTheory.log2 (1 / rho)
  let C := 26 + 31 / D
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by
    dsimp [D, InfoTheory.log2]
    rw [one_div, Real.log_inv]
    exact div_pos (neg_pos.mpr (Real.log_neg hrho.1 hrho.2)) hL
  refine ⟨C, by dsimp [C]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 31) hD.le], fun m M hm hM => ?_⟩
  let l := InfoTheory.log2 M
  let n := polarSuffixDepth M
  let k := polarPrefixDepth rho m n
  have hm0 : 0 < m := by linarith
  have hM0 : 0 < M := by linarith
  have hlog_two : InfoTheory.log2 2 = 1 := div_self hL.ne'
  have hlog_mul (x : ℝ) (hx : 0 < x) : InfoTheory.log2 (2 * x) = 1 + InfoTheory.log2 x := by
    unfold InfoTheory.log2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne', add_div, div_self hL.ne']
  have hlog_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : InfoTheory.log2 a ≤ InfoTheory.log2 b :=
    div_le_div_of_nonneg_right (Real.log_le_log ha hab) hL.le
  have hl : 1 ≤ l := hlog_two ▸ hlog_mono (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hlog_m := hlog_mono hm0 (show m ≤ M by linarith)
  have hlog_m1 : 1 ≤ InfoTheory.log2 m :=
    hlog_two ▸ hlog_mono (by norm_num : (0 : ℝ) < 2) hm
  have hn : (n : ℝ) ≤ 25 * l := by
    have hnonneg : 0 ≤ 12 * InfoTheory.log2 (2 * M) := by rw [hlog_mul M hM0]; linarith only [hl]
    have hceil := (Nat.ceil_lt_add_one hnonneg).le
    change (n : ℝ) ≤ _ at hceil
    rw [hlog_mul M hM0] at hceil
    linarith only [hceil, hl]
  have hkm : (k : ℝ) ≤ 31 * l / D + 1 := by
    have hknonneg : 0 ≤ (n + 2 + 2 * InfoTheory.log2 (2 * m)) / D := by
      rw [hlog_mul m hm0]
      apply div_nonneg _ hD.le
      linarith only [hlog_m1, Nat.cast_nonneg (α := ℝ) n]
    have hceil := (Nat.ceil_lt_add_one hknonneg).le
    change (k : ℝ) ≤ _ at hceil
    apply hceil.trans
    rw [hlog_mul m hm0]
    refine add_le_add (div_le_div_of_nonneg_right ?_ hD.le) le_rfl
    change (n : ℝ) + 2 + 2 * (1 + InfoTheory.log2 m) ≤ 31 * l
    linarith only [hn, hlog_m, hl]
  change k + n ≤ ⌈C * l⌉₊
  have heq : 31 * l / D = (31 / D) * l := by ring
  rw [heq] at hkm
  have hreal : ((k + n : ℕ) : ℝ) ≤ C * l := by
    push_cast
    dsimp [C]
    linarith only [hkm, hn, hl]
  exact_mod_cast hreal.trans (Nat.le_ceil (C * l))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
