import InfoTheory.PaperProofs.PauliHashingGapSupport.ChainAndEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Proposition 1: Wide-Range Recovery Bound for Independent Flips (Appendix A)

Formalizes Appendix A (`prop:recover`) of *"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Exact rotated Petz map Pauli multiplier `T_t(P_k) = (c cos(t a))^{|k|} P_k`
  (`rotatedPetz_multiplier_bb84`).
- Monotonicity and concavity of binary entropy in nats (`binEntNat_mono_half`,
  `binEntNat_scale_concavity`), plus `-2 ln F ≥ 1 - F^2` (`neg_two_log_ge_one_sub_sq`).
- Exact scalar maximization `2(1+s) h(x) - 2 A x ≤ 2(1+s) ln(1 + exp(-A/(1+s)))` on `[0, 1]`
  (`recovery_scalar_max`).
- Proposition 1 (`proposition1_local`, `proposition1_block`, `proposition1_capacity`),
  explicitly parameterized by the cited Junge et al. universal recovery and
  Tomamichel–Colbeck–Renner purified-distance contraction inputs.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Exact rotated Petz recovery Pauli multiplier -/

/-- Exact rotated Petz multiplier on BB84:
`∑_i √(p_i p_{i+k}) (p_i / p_{i+k})^{i t} = (c cos(t a))^{|k|}` where `c = 2 √(q(1-q))`
and `a = ln((1-q)/q)` (Appendix A, line 406). -/
theorem rotatedPetz_multiplier_bb84 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) (k : Fin 4) :
    let p := bb84Law q
    let a := Real.log ((1 - q) / q)
    let c := 2 * Real.sqrt (q * (1 - q))
    ∑ i : Fin 4,
      ((Real.sqrt (p i * p (pauliXor i k)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (p i / p (pauliXor i k)) : ℂ)) =
      (((c * Real.cos (t * a)) ^ pauliWeight k : ℝ) : ℂ) := by
  intro p a c
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_inv : Real.log (q / (1 - q)) = -a := by
    change Real.log (q / (1 - q)) = -Real.log ((1 - q) / q)
    rw [← Real.log_inv, inv_div]
  have hlog_sq : Real.log ((1 - q) ^ 2 / q ^ 2) = 2 * a := by
    rw [← div_pow, Real.log_pow]; push_cast; rfl
  have hlog_sq_inv : Real.log (q ^ 2 / (1 - q) ^ 2) = -(2 * a) := by
    rw [← div_pow, Real.log_pow, hlog_inv]; push_cast; ring
  have hcos : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) +
      Complex.exp (Complex.I * (t : ℂ) * (-(a : ℂ))) = 2 * (Real.cos (t * a) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (t : ℂ) * (a : ℂ) * Complex.I = Complex.I * (t : ℂ) * (a : ℂ) := by ring
    have h2 : -((t : ℂ) * (a : ℂ)) * Complex.I = Complex.I * (t : ℂ) * -(a : ℂ) := by ring
    push_cast
    rw [h1, h2]
    ring
  have hcos2 : Complex.exp (Complex.I * (t : ℂ) * (2 * (a : ℂ))) +
      Complex.exp (Complex.I * (t : ℂ) * -(2 * (a : ℂ))) + 2 =
      4 * ((Real.cos (t * a) : ℂ) ^ 2) := by
    have hsq := congrArg (fun z : ℂ => z ^ 2) hcos
    have he1 : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) ^ 2 =
        Complex.exp (Complex.I * (t : ℂ) * (2 * (a : ℂ))) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (Complex.I * (t : ℂ) * -(a : ℂ)) ^ 2 =
        Complex.exp (Complex.I * (t : ℂ) * -(2 * (a : ℂ))) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he3 : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * -(a : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    linear_combination hsq - he1 - he2 - 2 * he3
  have hs_q1q : Real.sqrt ((1 - q) ^ 2 * (q * (1 - q))) = (1 - q) * Real.sqrt (q * (1 - q)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1q.le]
  have hs_q1q' : Real.sqrt (q * (1 - q) * (1 - q) ^ 2) = (1 - q) * Real.sqrt (q * (1 - q)) := by
    rw [mul_comm, hs_q1q]
  have hs_q3 : Real.sqrt (q * (1 - q) * q ^ 2) = q * Real.sqrt (q * (1 - q)) := by
    rw [Real.sqrt_mul (mul_nonneg hq0.le h1q.le), Real.sqrt_sq hq0.le, mul_comm]
  have hs_q3' : Real.sqrt (q ^ 2 * (q * (1 - q))) = q * Real.sqrt (q * (1 - q)) := by
    rw [mul_comm, hs_q3]
  have hs_y : Real.sqrt ((1 - q) ^ 2 * q ^ 2) = q * (1 - q) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1q.le, Real.sqrt_sq hq0.le]; ring
  have hs_y' : Real.sqrt (q ^ 2 * (1 - q) ^ 2) = q * (1 - q) := by
    rw [mul_comm, hs_y]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · -- k = 0: weight 0, sum = ∑ p_i = 1
    rw [Fin.sum_univ_four]
    simp only [pauliXor_zero_right, pauliWeight, pow_zero, Complex.ofReal_one]
    have hdiv : ∀ i : Fin 4, p i / p i = 1 :=
      fun i => div_self (bb84Law_pos hq0 hq1 i).ne'
    have hsq : ∀ i : Fin 4, Real.sqrt (p i * p i) = p i :=
      fun i => Real.sqrt_mul_self (bb84Law_nonneg hq0.le hq1.le i)
    simp only [hdiv, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hsq]
    have hsum := bb84Law_sum q
    rw [Fin.sum_univ_four] at hsum
    exact_mod_cast hsum
  · -- k = 1 (X): weight 1
    rw [Fin.sum_univ_four]
    have hx0 : pauliXor 0 1 = 1 := rfl
    have hx1 : pauliXor 1 1 = 0 := rfl
    have hx2 : pauliXor 2 1 = 3 := rfl
    have hx3 : pauliXor 3 1 = 2 := rfl
    rw [hx0, hx1, hx2, hx3]
    have r0 : p 0 / p 1 = (1 - q) / q := by
      change (1 - q) ^ 2 / (q * (1 - q)) = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have r1 : p 1 / p 0 = q / (1 - q) := by
      change q * (1 - q) / (1 - q) ^ 2 = q / (1 - q); field_simp [h1q.ne']
    have r2 : p 2 / p 3 = (1 - q) / q := by
      change q * (1 - q) / q ^ 2 = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have r3 : p 3 / p 2 = q / (1 - q) := by
      change q ^ 2 / (q * (1 - q)) = q / (1 - q); field_simp [hq0.ne', h1q.ne']
    rw [r0, r1, r2, r3, hlog_inv]
    change (((Real.sqrt ((1 - q) ^ 2 * (q * (1 - q))) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * (1 - q) ^ 2) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * q ^ 2) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q ^ 2 * (q * (1 - q))) : ℝ) : ℂ) * _) = _
    rw [hs_q1q, hs_q1q', hs_q3, hs_q3']
    simp only [pauliWeight, pow_one, c]
    push_cast at hcos ⊢
    linear_combination (Real.sqrt (q * (1 - q)) : ℂ) * hcos
  · -- k = 2 (Z): weight 1
    rw [Fin.sum_univ_four]
    have hx0 : pauliXor 0 2 = 2 := rfl
    have hx1 : pauliXor 1 2 = 3 := rfl
    have hx2 : pauliXor 2 2 = 0 := rfl
    have hx3 : pauliXor 3 2 = 1 := rfl
    rw [hx0, hx1, hx2, hx3]
    have r0 : p 0 / p 2 = (1 - q) / q := by
      change (1 - q) ^ 2 / (q * (1 - q)) = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have r1 : p 1 / p 3 = (1 - q) / q := by
      change q * (1 - q) / q ^ 2 = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have r2 : p 2 / p 0 = q / (1 - q) := by
      change q * (1 - q) / (1 - q) ^ 2 = q / (1 - q); field_simp [h1q.ne']
    have r3 : p 3 / p 1 = q / (1 - q) := by
      change q ^ 2 / (q * (1 - q)) = q / (1 - q); field_simp [hq0.ne', h1q.ne']
    rw [r0, r1, r2, r3, hlog_inv]
    change (((Real.sqrt ((1 - q) ^ 2 * (q * (1 - q))) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * q ^ 2) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * (1 - q) ^ 2) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q ^ 2 * (q * (1 - q))) : ℝ) : ℂ) * _) = _
    rw [hs_q1q, hs_q1q', hs_q3, hs_q3']
    simp only [pauliWeight, pow_one, c]
    push_cast at hcos ⊢
    linear_combination (Real.sqrt (q * (1 - q)) : ℂ) * hcos
  · -- k = 3 (Y): weight 2
    rw [Fin.sum_univ_four]
    have hx0 : pauliXor 0 3 = 3 := rfl
    have hx1 : pauliXor 1 3 = 2 := rfl
    have hx2 : pauliXor 2 3 = 1 := rfl
    have hx3 : pauliXor 3 3 = 0 := rfl
    rw [hx0, hx1, hx2, hx3]
    have r0 : Real.log (p 0 / p 3) = 2 * a := hlog_sq
    have r1 : Real.log (p 1 / p 2) = 0 := by
      change Real.log (q * (1 - q) / (q * (1 - q))) = 0
      rw [div_self (mul_pos hq0 h1q).ne', Real.log_one]
    have r2 : Real.log (p 2 / p 1) = 0 := by
      change Real.log (q * (1 - q) / (q * (1 - q))) = 0
      rw [div_self (mul_pos hq0 h1q).ne', Real.log_one]
    have r3 : Real.log (p 3 / p 0) = -(2 * a) := hlog_sq_inv
    rw [r0, r1, r2, r3]
    have hs_mid : Real.sqrt (q * (1 - q) * (q * (1 - q))) = q * (1 - q) :=
      Real.sqrt_mul_self (mul_nonneg hq0.le h1q.le)
    change (((Real.sqrt ((1 - q) ^ 2 * q ^ 2) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * (q * (1 - q))) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q * (1 - q) * (q * (1 - q))) : ℝ) : ℂ) * _) +
      (((Real.sqrt (q ^ 2 * (1 - q) ^ 2) : ℝ) : ℂ) * _) = _
    rw [hs_y, hs_y', hs_mid]
    simp only [pauliWeight, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, c]
    have hcsq : (2 * Real.sqrt (q * (1 - q))) ^ 2 = 4 * (q * (1 - q)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hq0.le h1q.le)]; ring
    have hcsq' : (2 * Real.sqrt (q * (1 - q)) * Real.cos (t * a)) ^ 2 =
        4 * (q * (1 - q)) * Real.cos (t * a) ^ 2 := by
      rw [mul_pow, hcsq]
    rw [hcsq']
    push_cast at hcos2 ⊢
    linear_combination (q : ℂ) * (1 - (q : ℂ)) * hcos2

/-! ### Binary entropy monotonicity, concavity, and scalar maximization -/

/-- Binary entropy `binEntNat` is monotone increasing on `[0, 1/2]`. -/
theorem binEntNat_mono_half : MonotoneOn binEntNat (Set.Icc 0 (1 / 2)) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt binEntNat (Real.log ((1 - x) / x)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun s => -(s * Real.log s)) (-(1 * Real.log x + x * x⁻¹)) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).neg
    have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact hsub.mul (hsub.log h1x.ne')
    have h3 := h1.sub h2
    have heq : -(1 * Real.log x + x * x⁻¹) - ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) =
        Real.log ((1 - x) / x) := by
      rw [Real.log_div h1x.ne' hx0.ne']
      field_simp [hx0.ne', h1x.ne']; ring
    rw [heq] at h3
    exact h3
  have hcont : ContinuousOn binEntNat (Set.Icc 0 (1 / 2)) := by
    unfold binEntNat
    have hc1 : Continuous (fun x : ℝ => -(x * Real.log x)) := Real.continuous_mul_log.neg
    have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (hc1.sub hc2).continuousOn
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
  · intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    exact Real.log_nonneg ((one_le_div hx.1).mpr (by linarith [hx.2]))

/-- Elementary fidelity bound: `-2 ln F ≥ 1 - F^2` for `0 < F ≤ 1`. -/
theorem neg_two_log_ge_one_sub_sq {F : ℝ} (hF : 0 < F) :
    1 - F ^ 2 ≤ -2 * Real.log F := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hF hF)
  have hsq : Real.log (F * F) = 2 * Real.log F := by
    rw [← sq, Real.log_pow]; push_cast; rfl
  rw [hsq] at h
  nlinarith

/-- Exact scalar optimization in Appendix A (line 416):
for every `s ≥ 0`, `A : ℝ`, and `x ∈ [0, 1]`,
`2 (1 + s) h(x) - 2 A x ≤ 2 (1 + s) ln(1 + exp(-A / (1 + s)))`. -/
theorem recovery_scalar_max {s A x : ℝ} (hs : 0 ≤ s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * (1 + s) * binEntNat x - 2 * A * x ≤
      2 * (1 + s) * Real.log (1 + Real.exp (-A / (1 + s))) := by
  have h1s : 0 < 1 + s := by linarith
  let B := A / (1 + s)
  let eB := Real.exp (-B)
  have heB_pos : 0 < eB := Real.exp_pos (-B)
  have hden_pos : 0 < 1 + eB := by linarith
  let p := eB / (1 + eB)
  have hp_pos : 0 < p := div_pos heB_pos hden_pos
  have h1p_eq : 1 - p = 1 / (1 + eB) := by unfold p; field_simp [hden_pos.ne']; ring
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; positivity
  -- Show binEntNat x - B * x ≤ ln(1 + e^{-B}) via Gibbs inequality against Bern(p)
  have hgibbs : binEntNat x - B * x ≤ Real.log (1 + eB) := by
    have hterm1 : -(x * Real.log x) + x * Real.log p ≤ p - x := by
      by_cases hx : x = 0
      · subst hx; simp [hp_pos.le]
      · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
        have h := Real.log_le_sub_one_of_pos (div_pos hp_pos hxp)
        rw [Real.log_div hp_pos.ne' hxp.ne'] at h
        have hmul := mul_le_mul_of_nonneg_left h hxp.le
        have hcancel : x * (p / x - 1) = p - x := by field_simp [hxp.ne']
        linarith
    have hterm2 : -((1 - x) * Real.log (1 - x)) + (1 - x) * Real.log (1 - p) ≤ (1 - p) - (1 - x) := by
      by_cases hx : x = 1
      · subst hx; simp [h1p_pos.le]
      · have h1xp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 hx)
        have h := Real.log_le_sub_one_of_pos (div_pos h1p_pos h1xp)
        rw [Real.log_div h1p_pos.ne' h1xp.ne'] at h
        have hmul := mul_le_mul_of_nonneg_left h h1xp.le
        have hcancel : (1 - x) * ((1 - p) / (1 - x) - 1) = (1 - p) - (1 - x) := by
          field_simp [h1xp.ne']
        linarith
    have hlogp : Real.log p = -B - Real.log (1 + eB) := by
      unfold p; rw [Real.log_div heB_pos.ne' hden_pos.ne', show Real.log eB = -B from Real.log_exp (-B)]
    have hlog1p : Real.log (1 - p) = -Real.log (1 + eB) := by
      rw [h1p_eq, one_div, Real.log_inv]
    rw [hlogp] at hterm1
    rw [hlog1p] at hterm2
    unfold binEntNat
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgibbs (show 0 ≤ 2 * (1 + s) by linarith)
  have hB : 2 * (1 + s) * (B * x) = 2 * A * x := by unfold B; field_simp [h1s.ne']
  have heB_eq : eB = Real.exp (-A / (1 + s)) := by unfold eB B; rw [neg_div]
  rw [heB_eq] at hmul
  linarith

/-! ### Proposition 1: Local, block, and capacity bounds -/

/-- **Proposition 1** (`prop:recover`, local inequality):
Given the Holevo mixing bounds (`D_id - D_B ≤ 2 h(q d0^2)`, `D_B ≤ h(q d0^2) / q`) and
the Junge et al. rotated Petz recovery bound (`D_id - D_E ≥ (1 - c)^2 d0^2 / 4`) for
`0 < q < 1/2`, `0 ≤ d0 ≤ 1`, and any `s ≥ 0`,
`D_E - D_B + 2 q s D_B ≤ 2 (1 + s) ln(1 + exp(-A / (1 + s)))` where `A = (1 - c)^2 / (8 q)`. -/
theorem proposition1_local {q s d0 D_id D_B D_E : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hs : 0 ≤ s)
    (hd0_nn : 0 ≤ d0) (hd0_le1 : d0 ≤ 1)
    (hB_diff : D_id - D_B ≤ 2 * binEntNat (q * d0 ^ 2))
    (hB_le : D_B ≤ binEntNat (q * d0 ^ 2) / q)
    (hE_rec : (1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 * d0 ^ 2 / 4 ≤ D_id - D_E) :
    let c := 2 * Real.sqrt (q * (1 - q))
    let A := (1 - c) ^ 2 / (8 * q)
    D_E - D_B + 2 * q * s * D_B ≤ 2 * (1 + s) * Real.log (1 + Real.exp (-A / (1 + s))) := by
  intro c A
  let x := q * d0 ^ 2
  have hx0 : 0 ≤ x := mul_nonneg hq0.le (sq_nonneg d0)
  have hx1 : x ≤ 1 := by
    have : d0 ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2Ax : 2 * A * x = (1 - c) ^ 2 * d0 ^ 2 / 4 := by
    unfold A x c; field_simp [hq0.ne']; ring
  have h2qs : 2 * q * s * D_B ≤ 2 * s * binEntNat x := by
    have h := mul_le_mul_of_nonneg_left hB_le (show 0 ≤ 2 * q * s by positivity)
    have hcancel : 2 * q * s * (binEntNat x / q) = 2 * s * binEntNat x := by
      field_simp [hq0.ne']
    linarith
  have hstep1 : D_E - D_B + 2 * q * s * D_B ≤ 2 * (1 + s) * binEntNat x - 2 * A * x := by
    linarith [hB_diff, hE_rec, h2Ax, h2qs]
  exact hstep1.trans (recovery_scalar_max hs hx0 hx1)

/-- **Proposition 1** (`prop:recover`, block inequality):
`G + 2 q s L_B ≤ 2 n (1 + s) ln(1 + exp(-A / (1 + s)))` via Lemma 1 (`lemma1_telescoping`). -/
theorem proposition1_block {n : ℕ} {q s G L_B : ℝ}
    (hq0 : 0 < q) (hs : 0 ≤ s)
    (D_E D_B c_dpi : Fin n → ℝ)
    (htelescope : ∑ i : Fin n, (D_E i - D_B i) = G)
    (hLB_sum : ∑ i : Fin n, c_dpi i = L_B)
    (hdpi : ∀ i : Fin n, c_dpi i ≤ D_B i)
    (hlocal : ∀ i : Fin n,
      D_E i - D_B i + 2 * q * s * D_B i ≤
        2 * (1 + s) * Real.log (1 + Real.exp (-((1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 / (8 * q)) / (1 + s)))) :
    G + 2 * q * s * L_B ≤
      (n : ℝ) * (2 * (1 + s) *
        Real.log (1 + Real.exp (-((1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 / (8 * q)) / (1 + s)))) :=
  lemma1_telescoping (by positivity) D_E D_B c_dpi htelescope hLB_sum hdpi hlocal

/-- **Proposition 1** (`prop:recover`, capacity corollary):
Setting `s = 0` yields `Q - R_hash ≤ 2 ln(1 + exp(-A))`. -/
theorem proposition1_capacity {q R_hash : ℝ} (Qn : ℕ → ℝ) (Q : ℝ)
    (hQn_le : ∀ n, 0 < n → Qn n - R_hash ≤
      2 * Real.log (1 + Real.exp (-((1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 / (8 * q)))))
    (hQ_def : Q = sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = Qn n }) :
    Q - R_hash ≤
      2 * Real.log (1 + Real.exp (-((1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 / (8 * q)))) := by
  have hne : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Qn m }).Nonempty := ⟨Qn 1, 1, zero_lt_one, rfl⟩
  rw [hQ_def]
  have hQ_le : sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = Qn n } ≤
      R_hash + 2 * Real.log (1 + Real.exp (-((1 - 2 * Real.sqrt (q * (1 - q))) ^ 2 / (8 * q)))) := by
    refine csSup_le hne ?_
    rintro r ⟨m, hm, rfl⟩
    linarith [hQn_le m hm]
  linarith

end

end InfoTheory.PaperProofs.PauliHashingGap
