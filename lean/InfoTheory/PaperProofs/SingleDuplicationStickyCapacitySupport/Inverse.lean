import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Channel
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Inverting the single-duplication kernel on geometric outputs

For `y ≥ 0` we give the explicit solution `β_r(y)` of `Σ_{r ≤ s} β_r(y) W_r(s) = y^(s+1)`
(Lemma 2 of the paper).  With `b = (1-p) y / (2p)`, `D = b²/(1+2b)`, `J = 2(1+b)/(1+2b)`,
`t = 2b/(1+2b)` and `u = x c(x)` (`c` the Catalan series),

`β_r(y) = J (4 D p/q²)^(r+1) - (1-t) (-p/q²)^(r+1) Σ_d t^d [x^(r+1)] u^d`.

The proof is an identity of formal power series: `u (λ - λ²) = λ`, and the partial fractions
`1/(1+2bu) = J/(1+4Dx) - 1/(1+2b-2bu)`.
-/

open Finset PowerSeries

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

/-! ### The Catalan series -/

/-- The Catalan generating function over `ℝ`. -/
noncomputable def cR : ℝ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℝ) catalanSeries

lemma coeff_cR (n : ℕ) : coeff n cR = (catalan n : ℝ) := by
  simp [cR, catalanSeries_coeff]

lemma cR_eq : cR ^ 2 * X + 1 = cR := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
  exact h

/-- `u = x c(x)`. -/
noncomputable def uS : ℝ⟦X⟧ := X * cR

lemma uS_eq : uS - uS ^ 2 = X := by
  unfold uS; linear_combination (-X) * cR_eq

lemma constantCoeff_uS : constantCoeff uS = 0 := by
  simp [uS]

lemma hasSubst_uS : HasSubst uS := HasSubst.of_constantCoeff_zero' constantCoeff_uS

lemma coeff_cR_pow_nonneg (k n : ℕ) : 0 ≤ coeff n (cR ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (ih _) (by rw [coeff_cR]; positivity)

lemma coeff_uS_pow (k m : ℕ) :
    coeff m (uS ^ k) = if k ≤ m then coeff (m - k) (cR ^ k) else 0 := by
  rw [uS, mul_pow, coeff_X_pow_mul']

lemma coeff_uS_pow_nonneg (k m : ℕ) : 0 ≤ coeff m (uS ^ k) := by
  rw [coeff_uS_pow]; split_ifs
  · exact coeff_cR_pow_nonneg _ _
  · exact le_rfl

lemma coeff_uS_pow_of_lt {k m : ℕ} (h : m < k) : coeff m (uS ^ k) = 0 := by
  rw [coeff_uS_pow, if_neg (by omega)]

lemma coeff_succ_uS (m : ℕ) : coeff (m + 1) uS = (catalan m : ℝ) := by
  rw [uS, coeff_succ_X_mul, coeff_cR]

/-! ### Geometric series in `u` -/

/-- `Σ_k t^k x^k`. -/
noncomputable def GS (t : ℝ) : ℝ⟦X⟧ := mk fun k => t ^ k

lemma GS_mul (t : ℝ) : GS t * (1 - C t * X) = 1 := by
  ext n
  have e : GS t * (1 - C t * X) = GS t - C t * (GS t * X) := by ring
  rw [e]
  rcases n with _ | n
  · simp [GS, coeff_zero_mul_X]
  · rw [map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_one, GS, coeff_mk, coeff_mk,
      if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

/-- `Σ_k t^k u^k`. -/
noncomputable def GSu (t : ℝ) : ℝ⟦X⟧ := (GS t).subst uS

lemma substC (r : ℝ) : (C r : ℝ⟦X⟧).subst uS = C r := by
  rw [subst_C]; rfl

lemma GSu_mul (t : ℝ) : GSu t * (1 - C t * uS) = 1 := by
  have h := congrArg (substAlgHom hasSubst_uS) (GS_mul t)
  simp only [map_mul, map_sub, map_one] at h
  simp only [coe_substAlgHom] at h
  rw [subst_X hasSubst_uS, substC] at h
  exact h

lemma coeff_GSu (t : ℝ) (m : ℕ) :
    coeff m (GSu t) = ∑ d ∈ range (m + 1), t ^ d * coeff m (uS ^ d) := by
  rw [GSu, coeff_subst' hasSubst_uS]
  rw [finsum_eq_sum_of_support_subset (s := range (m + 1))]
  · refine sum_congr rfl fun d _ => ?_
    rw [GS, coeff_mk, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [coeff_uS_pow_of_lt (by omega), smul_zero]

lemma GSu_one : GSu 1 = cR := by
  have h1 := GSu_mul 1
  have h2 : cR * (1 - C 1 * uS) = 1 := by
    rw [map_one, one_mul, uS]; linear_combination -cR_eq
  have h3 : (GSu 1 - cR) * (1 - C 1 * uS) = 0 := by linear_combination h1 - h2
  have h4 : (1 - C 1 * uS : ℝ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [constantCoeff_uS] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4)

/-- `Σ_{d ≤ m} [x^m] u^d = Cat_m`. -/
lemma sum_coeff_uS_pow (m : ℕ) : ∑ d ∈ range (m + 1), coeff m (uS ^ d) = (catalan m : ℝ) := by
  have := coeff_GSu 1 m
  rw [GSu_one, coeff_cR] at this
  rw [this]; simp

/-- `S_m(t) = Σ_{d ≤ m} t^d [x^m] u^d`. -/
noncomputable def Ssum (t : ℝ) (m : ℕ) : ℝ := ∑ d ∈ range (m + 1), t ^ d * coeff m (uS ^ d)

lemma Ssum_le {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (m : ℕ) : Ssum t m ≤ catalan m := by
  rw [← sum_coeff_uS_pow, Ssum]
  exact sum_le_sum fun d _ => by
    have := coeff_uS_pow_nonneg d m
    have := pow_le_one₀ t0 t1 (n := d)
    nlinarith

lemma Ssum_ge {t : ℝ} (t0 : 0 ≤ t) (m : ℕ) : t * catalan m ≤ Ssum t (m + 1) := by
  rw [Ssum, ← coeff_succ_uS]
  have h := single_le_sum (f := fun d => t ^ d * coeff (m + 1) (uS ^ d))
    (fun d _ => mul_nonneg (pow_nonneg t0 d) (coeff_uS_pow_nonneg d _))
    (show 1 ∈ range (m + 1 + 1) by simp)
  simpa using h

/-! ### The substitution `x = λ - λ²` -/

variable {p : ℝ}

/-- `λ = -(p/q) z`. -/
noncomputable def lam (p : ℝ) : ℝ⟦X⟧ := C (-(p / (1 - p))) * X

/-- `φ = λ - λ²`, i.e. `x = -p w(z)/q²`. -/
noncomputable def phiS (p : ℝ) : ℝ⟦X⟧ := lam p - lam p ^ 2

lemma constantCoeff_phiS : constantCoeff (phiS p) = 0 := by simp [phiS, lam]

lemma hasSubst_phiS : HasSubst (phiS p) := HasSubst.of_constantCoeff_zero' constantCoeff_phiS

lemma uS_subst : uS.subst (phiS p) = lam p := by
  have hφ := hasSubst_phiS (p := p)
  set U : ℝ⟦X⟧ := uS.subst (phiS p) with hU
  have h1 : U - U ^ 2 = lam p - lam p ^ 2 := by
    have := congrArg (substAlgHom hφ) uS_eq
    simp only [map_sub, map_pow] at this
    simp only [coe_substAlgHom] at this
    rw [subst_X hφ] at this
    exact this
  have h2 : (U - lam p) * (1 - U - lam p) = 0 := by linear_combination h1
  have hU0 : constantCoeff U = 0 := by
    rw [hU, PowerSeries.constantCoeff_eq]
    exact constantCoeff_subst_eq_zero (by rw [← PowerSeries.constantCoeff_eq]; exact constantCoeff_phiS)
      _ constantCoeff_uS
  have h3 : (1 - U - lam p) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hU0, lam] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)

lemma substC_phi (r : ℝ) : (C r : ℝ⟦X⟧).subst (phiS p) = C r := by
  rw [subst_C]; rfl

/-! ### The partial-fraction identity -/

/-- `b = (1-p) y/(2p)`. -/
noncomputable def bb (p y : ℝ) : ℝ := (1 - p) * y / (2 * p)
noncomputable def Dc (b : ℝ) : ℝ := b ^ 2 / (1 + 2 * b)
noncomputable def Jc (b : ℝ) : ℝ := 2 * (1 + b) / (1 + 2 * b)
noncomputable def tc (b : ℝ) : ℝ := 2 * b / (1 + 2 * b)

/-- `J/(1+4Dx)`. -/
noncomputable def H1 (b : ℝ) : ℝ⟦X⟧ := mk fun m => Jc b * (-4 * Dc b) ^ m

lemma H1_mul (b : ℝ) : H1 b * (1 + C (4 * Dc b) * X) = C (Jc b) := by
  ext n
  have e : H1 b * (1 + C (4 * Dc b) * X) = H1 b + C (4 * Dc b) * (H1 b * X) := by ring
  rw [e]
  rcases n with _ | n
  · simp [H1, coeff_zero_mul_X]
  · rw [map_add, coeff_C_mul, coeff_succ_mul_X, coeff_C, H1, coeff_mk, coeff_mk,
      if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

/-- `G(x) = Σ_m g_m x^m` with `G (1 + 2bu) = -2bu`. -/
noncomputable def Gs (b : ℝ) : ℝ⟦X⟧ := H1 b - C (1 - tc b) * GSu (tc b) - 1

lemma Gs_mul {b : ℝ} (hb : 1 + 2 * b ≠ 0) :
    Gs b * (1 + 2 * C b * uS) = -(2 * C b * uS) := by
  have r1 : (1 + 2 * b) * Dc b = b ^ 2 := by unfold Dc; field_simp
  have r2 : (1 + 2 * b) * Jc b = 2 * (1 + b) := by unfold Jc; field_simp
  have r3 : (1 + 2 * b) * tc b = 2 * b := by unfold tc; field_simp
  have e1 : (1 + 2 * C b) * C (Dc b) = C b ^ 2 := by
    have := congrArg (C (R := ℝ)) r1; simpa [map_add, map_mul, map_pow, map_ofNat] using this
  have e2 : (1 + 2 * C b) * C (Jc b) = 2 * (1 + C b) := by
    have := congrArg (C (R := ℝ)) r2; simpa [map_add, map_mul, map_ofNat] using this
  have e3 : (1 + 2 * C b) * C (tc b) = 2 * C b := by
    have := congrArg (C (R := ℝ)) r3; simpa [map_add, map_mul, map_ofNat] using this
  have hH1 := H1_mul b
  have hG := GSu_mul (tc b)
  have hu := uS_eq
  rw [show C (4 * Dc b) = 4 * C (Dc b) by rw [map_mul, map_ofNat]] at hH1
  have PR : (1 + 2 * C b * uS) * (1 + 2 * C b - 2 * C b * uS) =
      (1 + 2 * C b) * (1 + 4 * C (Dc b) * X) := by
    linear_combination (4 * C b ^ 2) * hu - (4 * X) * e1
  have H2R : (1 - C (tc b)) * GSu (tc b) * (1 + 2 * C b - 2 * C b * uS) = 1 := by
    linear_combination ((1 - C (tc b)) * (1 + 2 * C b)) * hG +
      ((1 - C (tc b)) * GSu (tc b) * uS - 1) * e3
  have H1PR : H1 b * (1 + 2 * C b * uS) * (1 + 2 * C b - 2 * C b * uS) =
      (1 + 2 * C b * uS) + (1 + 2 * C b - 2 * C b * uS) := by
    linear_combination H1 b * PR + (1 + 2 * C b) * hH1 + e2
  have h0 : (H1 b * (1 + 2 * C b * uS) - (1 - C (tc b)) * GSu (tc b) * (1 + 2 * C b * uS) - 1) *
      (1 + 2 * C b - 2 * C b * uS) = 0 := by
    linear_combination H1PR - (1 + 2 * C b * uS) * H2R
  have hR : (1 + 2 * C b - 2 * C b * uS : ℝ⟦X⟧) ≠ 0 := by
    intro h
    have : (1 : ℝ) + 2 * b = 0 := by
      simpa [constantCoeff_uS, map_ofNat] using congrArg constantCoeff h
    exact hb this
  have h1 := (mul_eq_zero.1 h0).resolve_right hR
  unfold Gs
  rw [map_sub, map_one]
  linear_combination h1

/-! ### Coefficients of the composite -/

/-- `w(z) = q z + p z²`. -/
noncomputable def wS (p : ℝ) : ℝ⟦X⟧ := C (1 - p) * X + C p * X ^ 2

lemma phiS_eq (h1 : p ≠ 1) : phiS p = C (-(p / (1 - p) ^ 2)) * wS p := by
  have hq : (1 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold phiS lam wS
  have ha2 : C (-(p / (1 - p))) ^ 2 = -(C (-(p / (1 - p) ^ 2)) * C p) := by
    rw [← map_pow, ← map_mul, ← map_neg]; congr 1; field_simp
  have ha : C (-(p / (1 - p))) = C (-(p / (1 - p) ^ 2)) * C (1 - p) := by
    rw [← map_mul]; congr 1; field_simp
  rw [mul_pow, ha2, ha]; ring

/-- Binomial coefficients of `(q + p z)^n`. -/
lemma coeff_binom (n j : ℕ) :
    coeff j ((C (1 - p) + C p * X) ^ n) =
      if j ≤ n then (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0 := by
  rw [add_comm, add_pow, map_sum]
  have e : ∀ k ∈ range (n + 1), coeff j ((C p * X) ^ k * C (1 - p) ^ (n - k) * (n.choose k : ℝ⟦X⟧))
      = if j = k then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0 := by
    intro k _
    have : (C p * X) ^ k * C (1 - p) ^ (n - k) * (n.choose k : ℝ⟦X⟧) =
        C ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * X ^ k := by
      simp only [map_mul, map_pow, map_natCast]; ring
    rw [this, coeff_C_mul_X_pow]
  rw [sum_congr rfl e, sum_ite_eq]
  simp only [mem_range]
  split_ifs <;> first | rfl | omega

/-- The row of the kernel is the coefficient sequence of `w^(r+1)`. -/
lemma coeff_wS_pow (r s : ℕ) : coeff (s + 1) (wS p ^ (r + 1)) = W p r s := by
  have e : wS p ^ (r + 1) = X ^ (r + 1) * (C (1 - p) + C p * X) ^ (r + 1) := by
    unfold wS; rw [← mul_pow]; congr 1; ring
  rw [e, coeff_X_pow_mul']
  by_cases hrs : r ≤ s
  · rw [if_pos (by omega), show s + 1 - (r + 1) = s - r by omega, coeff_binom, W_eq hrs]
    by_cases h2 : s - r ≤ r + 1
    · rw [if_pos h2, show r + 1 - (s - r) = 2 * r + 1 - s by omega]
    · rw [if_neg h2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg (by omega), W_zero (by omega)]

lemma coeff_wS_pow_zero (s : ℕ) : coeff (s + 1) (wS p ^ 0) = 0 := by
  rw [pow_zero, coeff_one]; simp

lemma coeff_wS_pow_of_lt {d n : ℕ} (h : n < d) : coeff n (wS p ^ d) = 0 := by
  have e : wS p ^ d = X ^ d * (C (1 - p) + C p * X) ^ d := by
    unfold wS; rw [← mul_pow]; congr 1; ring
  rw [e, coeff_X_pow_mul', if_neg (by omega)]

/-- **Inverse coefficients** (Lemma 2): `β_r(y)` in closed form. -/
noncomputable def beta (p y : ℝ) (r : ℕ) : ℝ :=
  (Jc (bb p y) * (-4 * Dc (bb p y)) ^ (r + 1) - (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1)) *
    (-(p / (1 - p) ^ 2)) ^ (r + 1)

/-- **Lemma 2 (inversion).**  `Σ_{r ≤ s} β_r(y) W_r(s) = y^(s+1)` whenever `1 + 2b ≠ 0`. -/
theorem beta_out (h0 : 0 < p) (h1 : p < 1) {y : ℝ} (hb : 1 + 2 * bb p y ≠ 0) (s : ℕ) :
    ∑ r ∈ range (s + 1), beta p y r * W p r s = y ^ (s + 1) := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hp : p ≠ 0 := h0.ne'
  have hφ := hasSubst_phiS (p := p)
  -- the composite satisfies `Gφ (1 - y z) = y z`
  have e : 2 * C (bb p y) * lam p = -(C y * X) := by
    have h3 : 2 * bb p y * -(p / (1 - p)) = -y := by unfold bb; field_simp
    have h4 := congrArg (C (R := ℝ)) h3
    simp only [map_mul, map_ofNat] at h4
    rw [show C (-y) = -C y from map_neg C y] at h4
    unfold lam
    linear_combination X * h4
  have key : (Gs (bb p y)).subst (phiS p) * (1 - C y * X) = C y * X := by
    have h := congrArg (substAlgHom hφ) (Gs_mul hb)
    simp only [map_mul, map_add, map_neg, map_one, map_ofNat] at h
    simp only [coe_substAlgHom] at h
    rw [uS_subst, substC_phi, e] at h
    linear_combination h
  set Gφ : ℝ⟦X⟧ := (Gs (bb p y)).subst (phiS p) with hGφ
  -- hence its coefficients are `y^n`
  have c0 : coeff 0 Gφ = 0 := by
    have := congrArg (coeff 0) key
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  have hcoef : ∀ n, coeff (n + 1) Gφ = y ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have := congrArg (coeff (0 + 1)) key
      rw [mul_sub, mul_one, map_sub, show Gφ * (C y * X) = C y * (Gφ * X) by ring, coeff_C_mul,
        coeff_succ_mul_X, c0, coeff_C_mul, coeff_X] at this
      simpa using this
    | succ n ih =>
      have := congrArg (coeff (n + 1 + 1)) key
      rw [mul_sub, mul_one, map_sub, show Gφ * (C y * X) = C y * (Gφ * X) by ring, coeff_C_mul,
        coeff_succ_mul_X, ih, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero] at this
      rw [pow_succ]; linarith
  -- expand the composite
  have hexp : coeff (s + 1) Gφ = ∑ r ∈ range (s + 1), beta p y r * W p r s := by
    rw [hGφ, coeff_subst' hφ, finsum_eq_sum_of_support_subset (s := range (s + 1 + 1))]
    · rw [sum_range_succ']
      have h0term : coeff 0 (Gs (bb p y)) • coeff (s + 1) (phiS p ^ 0) = 0 := by
        simp [coeff_one]
      rw [h0term, add_zero]
      refine sum_congr rfl fun r _ => ?_
      rw [phiS_eq h1.ne, mul_pow, ← map_pow, coeff_C_mul, coeff_wS_pow, smul_eq_mul, beta, Gs,
        map_sub, map_sub, H1, coeff_mk, coeff_C_mul, coeff_GSu, coeff_one,
        if_neg (Nat.succ_ne_zero r), sub_zero, Ssum]
      ring
    · intro d hd
      rw [Function.mem_support] at hd
      simp only [coe_range, Set.mem_Iio]
      by_contra h
      apply hd
      rw [phiS_eq h1.ne, mul_pow, ← map_pow, coeff_C_mul, coeff_wS_pow_of_lt (by omega),
        mul_zero, smul_zero]
  rw [← hexp, hcoef]

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
