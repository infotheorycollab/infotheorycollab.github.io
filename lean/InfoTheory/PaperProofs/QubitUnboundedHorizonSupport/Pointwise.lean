import InfoTheory.PaperProofs.QubitLogDet
import InfoTheory.PaperProofs.QubitLogDetSupport.Resolvent
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Weights
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Traces

/-!
# Pointwise fourth-order bound for the log-determinant integrand

Let `A = √D (I + J) √D` and `B = √D (I + J ∘ C) √D` share the positive diagonal `D`.
For every `t > 0`, the integrand `log det (B + t) - log det (A + t)` is bounded by an explicit
sum over closed walks weighted by the integration factors `f_x(t) = d_x / (d_x + t)`
(Step 2 and the pointwise part of Step 3 of Lemma 3).
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit walk majorant of the integrand. -/
noncomputable def walkBound (d : ι → ℝ) (j : ι → ι → ℝ) (c : ι → ι → ℂ) (κ t : ℝ) : ℝ :=
  let f := fun x => factor (d x) t
  let kc := fun x y => (if x = y then 1 else 0) + j x y
  (1 / 2) * (∑ x, ∑ y, f x * f y * (j x y ^ 2 * (1 - ‖c x y‖ ^ 2))) +
  (2 / 3) * (∑ x, ∑ y, ∑ w, f x * f y * f w * (j x y * j y w * j w x)) +
  (1 / 4) * (∑ x, ∑ v, ∑ w, ∑ y, f x * f y * f w * f v * (j x y * j y w * j w v * j v x)) +
  (1 / 4) * κ * (∑ x, ∑ u, ∑ v, ∑ w, ∑ y,
    f y * f w * f v * (j x y * j y w * j w v * j v u * kc u x))

/-- Hypotheses on the two matrices: shared diagonal `d`, off-diagonal parts `j` and `j c`,
and an inverse of the kernel `I + j` with entrywise majorant `κ (I + j)`. -/
structure TwoMatrixData (d : ι → ℝ) (j : ι → ι → ℝ) (c : ι → ι → ℂ) (κ : ℝ)
    (MA MB : Matrix ι ι ℂ) (Kinv : ι → ι → ℂ) : Prop where
  hd : ∀ x, 0 < d x
  hj : ∀ x y, 0 ≤ j x y
  hjdiag : ∀ x, j x x = 0
  hjsym : ∀ x y, j x y = j y x
  hc : ∀ x y, ‖c x y‖ ≤ 1
  hcsym : ∀ x y, c y x = star (c x y)
  hMA : ∀ x y, MA x y = ((Real.sqrt (d x) * Real.sqrt (d y) : ℝ) : ℂ) *
    ((if x = y then 1 else 0) + (j x y : ℂ))
  hMB : ∀ x y, MB x y = ((Real.sqrt (d x) * Real.sqrt (d y) : ℝ) : ℂ) *
    ((if x = y then 1 else 0) + (j x y : ℂ) * c x y)
  hA : MA.PosSemidef
  hB : MB.PosSemidef
  hK : (Matrix.of fun x y => (((if x = y then 1 else 0) + j x y : ℝ) : ℂ)).PosDef
  hKinv : ∀ x z, ∑ y, (((if x = y then 1 else 0) + j x y : ℝ) : ℂ) * Kinv y z =
    if x = z then 1 else 0
  hκ : ∀ x y, ‖Kinv x y‖ ≤ κ * ((if x = y then 1 else 0) + j x y)

variable {d : ι → ℝ} {j : ι → ι → ℝ} {c : ι → ι → ℂ} {κ : ℝ} {MA MB : Matrix ι ι ℂ}
  {Kinv : ι → ι → ℂ}

private theorem sqrt_factor_sq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.sqrt (factor a t) ^ 2 = factor a t :=
  Real.sq_sqrt (factor_pos ha ht.le).le

private theorem normalized_eq (H : TwoMatrixData d j c κ MA MB Kinv) {M : Matrix ι ι ℂ}
    (J : ι → ι → ℂ) (hJ : ∀ x, J x x = 0)
    (hM : ∀ x y, M x y = ((Real.sqrt (d x) * Real.sqrt (d y) : ℝ) : ℂ) *
      ((if x = y then 1 else 0) + J x y)) {t : ℝ} (ht : 0 < t) :
    normalizedPerturbation d M t = scaled (fun x => Real.sqrt (factor (d x) t)) J := by
  have hG : normalizedPerturbation d M t =
      diagonal (fun i => (((Real.sqrt (t + d i))⁻¹ : ℝ) : ℂ)) *
        (M - diagonal fun i => (d i : ℂ)) *
        diagonal (fun i => (((Real.sqrt (t + d i))⁻¹ : ℝ) : ℂ)) := rfl
  rw [hG]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [scaled, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_apply, hM]
  have hdx := H.hd x; have hdy := H.hd y
  have hsx : Real.sqrt (factor (d x) t) = Real.sqrt (d x) * (Real.sqrt (t + d x))⁻¹ := by
    rw [factor, Real.sqrt_div hdx.le, add_comm, div_eq_mul_inv]
  have hsy : Real.sqrt (factor (d y) t) = Real.sqrt (d y) * (Real.sqrt (t + d y))⁻¹ := by
    rw [factor, Real.sqrt_div hdy.le, add_comm, div_eq_mul_inv]
  rw [hsx, hsy]
  by_cases hxy : x = y
  · subst hxy
    have hsq : (Real.sqrt (d x) * Real.sqrt (d x) : ℝ) = d x := Real.mul_self_sqrt hdx.le
    simp only [if_true, hJ, add_zero, mul_one, hsq, sub_self, mul_zero, zero_mul]
  · simp only [hxy, if_false, zero_add, sub_zero]
    push_cast
    ring

/-- The pointwise walk bound on the integrand of the log-determinant identity. -/
theorem logDet_shift_sub_le (H : TwoMatrixData d j c κ MA MB Kinv) {t : ℝ} (ht : 0 < t) :
    logDet (shift MB t) - logDet (shift MA t) ≤ walkBound d j c κ t := by
  set a : ι → ℝ := fun x => Real.sqrt (factor (d x) t) with ha_def
  have ha (x : ι) : 0 ≤ a x := Real.sqrt_nonneg _
  have ha2 (x : ι) : a x ^ 2 = factor (d x) t := sqrt_factor_sq (H.hd x) ht
  have hdnn (x : ι) : 0 ≤ d x := (H.hd x).le
  set JA : ι → ι → ℂ := fun x y => (j x y : ℂ)
  set JB : ι → ι → ℂ := fun x y => (j x y : ℂ) * c x y
  have hJA0 (x : ι) : JA x x = 0 := by simp [JA, H.hjdiag]
  have hJB0 (x : ι) : JB x x = 0 := by simp [JB, H.hjdiag]
  have hXA := normalized_eq H JA hJA0 H.hMA ht
  have hXB := normalized_eq H JB hJB0 H.hMB ht
  have hdiagA (x : ι) : MA x x = (d x : ℂ) := by
    rw [H.hMA]; simp [H.hjdiag, ← Complex.ofReal_mul, Real.mul_self_sqrt (hdnn x)]
  have hdiagB (x : ι) : MB x x = (d x : ℂ) := by
    rw [H.hMB]; simp [H.hjdiag, ← Complex.ofReal_mul, Real.mul_self_sqrt (hdnn x)]
  -- remainder bounds
  have rA := normalized_logDet_cubic_trace_bounds hdnn H.hA hdiagA ht
  have rB := normalized_logDet_cubic_trace_bounds hdnn H.hB hdiagB ht
  simp only at rA rB
  rw [hXA] at rA
  rw [hXB] at rB
  have eA := neg_logDet_normalizedPerturbation hdnn H.hA ht
  have eB := neg_logDet_normalizedPerturbation hdnn H.hB ht
  rw [hXA] at eA
  rw [hXB] at eB
  set XA := scaled a JA
  set XB := scaled a JB
  -- quadratic term
  have hquad : (XA ^ 2).trace.re - (XB ^ 2).trace.re =
      ∑ x, ∑ y, factor (d x) t * factor (d y) t * (j x y ^ 2 * (1 - ‖c x y‖ ^ 2)) := by
    rw [trace_sq_scaled_re, trace_sq_scaled_re, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [ha2, ha2]
    simp only [JA, JB]
    rw [H.hcsym x y, H.hjsym y x]
    have hcc : c x y * star (c x y) = ((‖c x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e : (j x y : ℂ) * c x y * ((j x y : ℂ) * star (c x y)) =
        ((j x y ^ 2 * ‖c x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (j x y : ℂ) * c x y * ((j x y : ℂ) * star (c x y)) =
        (j x y : ℂ) ^ 2 * (c x y * star (c x y)) by ring, hcc]
      push_cast; ring
    rw [e, Complex.ofReal_re, show ((j x y : ℂ) * (j x y : ℂ)).re = j x y ^ 2 by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring]
    ring
  -- cubic terms
  have hjnorm (x y : ι) : ‖JA x y‖ ≤ j x y := by
    simp [JA, Complex.norm_real, abs_of_nonneg (H.hj x y)]
  have hjnormB (x y : ι) : ‖JB x y‖ ≤ j x y := by
    simp only [JB, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H.hj x y)]
    exact mul_le_of_le_one_right (H.hj x y) (H.hc x y)
  have hcubeA := abs_trace_cube_le ha JA j hjnorm
  have hcubeB := abs_trace_cube_le ha JB j hjnormB
  simp only [ha2] at hcubeA hcubeB
  -- quartic term
  have hfour := trace_four_re_le ha JA j hjnorm
  simp only [ha2] at hfour
  -- resolvent term
  set kc : ι → ι → ℝ := fun x y => (if x = y then 1 else 0) + j x y with hkc
  set P := scaled a (fun x y => (kc x y : ℂ))
  have hapos (x : ι) : 0 < a x := Real.sqrt_pos.2 (factor_pos (H.hd x) ht.le)
  set b : ι → ℝ := fun x => (a x)⁻¹
  have hab (x : ι) : a x * b x = 1 := mul_inv_cancel₀ (hapos x).ne'
  have hXAherm : XA.IsHermitian := by
    ext x y
    simp only [XA, scaled, JA, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, H.hjsym y x]
    ring
  have hPinv : P * scaled b Kinv = 1 := by
    ext x z
    simp only [P, scaled, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have e : ∀ y, ((a x * a y : ℝ) : ℂ) * (kc x y : ℂ) * (((b y * b z : ℝ) : ℂ) * Kinv y z) =
        ((a x * b z : ℝ) : ℂ) * ((kc x y : ℂ) * Kinv y z) := by
      intro y
      have := hab y
      have e2 : ((a x * a y : ℝ) : ℂ) * (((b y * b z : ℝ) : ℂ)) = ((a x * b z : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        calc a x * a y * (b y * b z) = a x * b z * (a y * b y) := by ring
          _ = a x * b z := by rw [this, mul_one]
      calc _ = ((a x * a y : ℝ) : ℂ) * (((b y * b z : ℝ) : ℂ)) * ((kc x y : ℂ) * Kinv y z) := by
            ring
        _ = _ := by rw [e2]
    simp_rw [e, ← Finset.mul_sum]
    have hk := H.hKinv x z
    simp only [kc] at hk ⊢
    rw [hk]
    split_ifs with hxz
    · subst hxz; rw [hab]; simp
    · simp
  have hPpd : P.PosDef := by
    have hD : (diagonal fun x => ((a x : ℝ) : ℂ)).PosDef :=
      PosDef.diagonal fun x => Complex.zero_lt_real.mpr (hapos x)
    have hU := hD.posSemidef.posDef_iff_isUnit.mp hD
    have hPe : P = star (diagonal fun x => ((a x : ℝ) : ℂ)) *
        (Matrix.of fun x y => (((if x = y then 1 else 0) + j x y : ℝ) : ℂ)) *
        (diagonal fun x => ((a x : ℝ) : ℂ)) := by
      ext x y
      simp [P, scaled, kc, Matrix.mul_diagonal, Matrix.diagonal_mul, star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose]
      ring
    rw [hPe]
    exact hU.posDef_star_left_conjugate_iff.mpr H.hK
  have hdiff : (1 + XA - P).PosSemidef := by
    have he : 1 + XA - P = diagonal fun x => ((1 - factor (d x) t : ℝ) : ℂ) := by
      ext x y
      simp only [XA, P, scaled, JA, kc, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true, H.hjdiag, add_zero, Complex.ofReal_zero, mul_zero]
        rw [← ha2 x]; push_cast; ring
      · simp only [hxy, if_false, zero_add]
        push_cast; ring
    rw [he]
    exact PosSemidef.diagonal fun x => Complex.zero_le_real.mpr
      (by linarith [factor_le_one (H.hd x) ht.le])
  have hinv := trace_fourth_mul_inv_antitone hXAherm hPpd hdiff
  rw [Matrix.inv_eq_right_inv hPinv] at hinv
  have hres := trace_four_mul_re_le ha hab JA Kinv j (fun x y => κ * kc x y) hjnorm
    (fun x y => by simpa [kc] using H.hκ x y)
  simp only [ha2] at hres
  have hκpull : (∑ x, ∑ u, ∑ v, ∑ w, ∑ y, factor (d y) t * factor (d w) t * factor (d v) t *
      (j x y * j y w * j w v * j v u * (κ * kc u x))) =
      κ * ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, factor (d y) t * factor (d w) t * factor (d v) t *
        (j x y * j y w * j w v * j v u * kc u x) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hκpull] at hres
  have h1 := rA.2
  have h2 := rB.1
  have h3 := neg_abs_le ((XA ^ 3).trace.re)
  have h4 := le_abs_self ((XB ^ 3).trace.re)
  simp only [walkBound]
  simp only [hkc] at hres
  linarith [eA, eB, hinv, hquad, hcubeA, hcubeB, hfour, hres]

end InfoTheory.PaperProofs.QubitUnboundedHorizon
