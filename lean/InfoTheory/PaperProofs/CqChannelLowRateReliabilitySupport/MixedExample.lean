import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaStrict
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryWindow

/-!
# Proposition 3: a full-rank noncommuting qubit channel with an explicit exact window

`ρ_x = (64 |ψ_x⟩⟨ψ_x| + |ψ_x^⊥⟩⟨ψ_x^⊥|)/65` with `ψ_0 = (1, 0)`, `ψ_1 = (4/5, 3/5)`, that is
`ρ_0 = diag(64, 1)/65` and `ρ_1 = [[1033, 756], [756, 592]]/1625`.

* `mixW_det`, `mixW_not_commute`: both outputs have full rank and do not commute.
* `mixW_z`: `z = 1184/1625`; `mixW_mom_third`: `f_0(1/3) = f_1(1/3) = 244/325`.
* `mixW_reduction`: `E_± = F_±` for `0 < R ≤ 0.075 ln 2` (given Holevo (2000), eq. (7)).
* `mixW_window`: `E_-(R) = E_+(R) = ln(3250/2809) - R` for `0.055 ln 2 ≤ R ≤ 0.086 ln 2`
  (given Holevo (2000), eq. (7)).
-/

open scoped BigOperators Matrix ComplexOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- The unit vectors `ψ_0 = (1, 0)`, `ψ_1 = (4/5, 3/5)`. -/
noncomputable def mixPsi : Bool → Fin 2 → ℂ
  | false => ![1, 0]
  | true => ![4 / 5, 3 / 5]

/-- `ρ_x = (I + 63 |ψ_x⟩⟨ψ_x|)/65 = (64 |ψ_x⟩⟨ψ_x| + |ψ_x^⊥⟩⟨ψ_x^⊥|)/65`. -/
noncomputable def mixRho (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 65 : ℝ) : ℂ) • (1 + ((63 : ℝ) : ℂ) • Matrix.vecMulVec (mixPsi x) (star (mixPsi x)))

lemma mixRho_apply (x : Bool) (i j : Fin 2) : mixRho x i j =
    (1 / 65) * ((if i = j then 1 else 0) + 63 * (mixPsi x i * star (mixPsi x j))) := by
  change ((1 / 65 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
    ((63 : ℝ) : ℂ) * (mixPsi x i * star (mixPsi x j))) = _
  rw [Matrix.one_apply]; push_cast; rfl

lemma mixRho_false : mixRho false = !![64 / 65, 0; 0, 1 / 65] := by
  ext i j
  rw [mixRho_apply]
  fin_cases i <;> fin_cases j <;> simp [mixPsi] <;> norm_num

lemma mixRho_true : mixRho true = !![1033 / 1625, 756 / 1625; 756 / 1625, 592 / 1625] := by
  ext i j
  rw [mixRho_apply]
  fin_cases i <;> fin_cases j <;> simp [mixPsi] <;> norm_num

/-- The example channel. -/
noncomputable def mixW : CQChannel Bool 2 where
  ρ := mixRho
  psd x := by
    unfold mixRho
    refine Matrix.PosSemidef.smul (Matrix.PosSemidef.one.add
      ((Matrix.posSemidef_vecMulVec_self_star _).smul ?_)) ?_
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 63)
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 65)
  trace_one x := by
    cases x
    · rw [mixRho_false, Matrix.trace_fin_two]; simp; norm_num
    · rw [mixRho_true, Matrix.trace_fin_two]; simp; norm_num

lemma mixW_false : mixW.ρ false = !![64 / 65, 0; 0, 1 / 65] := mixRho_false
lemma mixW_true : mixW.ρ true = !![1033 / 1625, 756 / 1625; 756 / 1625, 592 / 1625] := mixRho_true

/-- Both outputs have full rank. -/
theorem mixW_det (x : Bool) : (mixW.ρ x).det = 64 / 4225 := by
  cases x
  · rw [mixW_false, Matrix.det_fin_two]; simp; norm_num
  · rw [mixW_true, Matrix.det_fin_two]; simp; norm_num

/-- The outputs do not commute. -/
theorem mixW_not_commute : mixW.ρ false * mixW.ρ true ≠ mixW.ρ true * mixW.ρ false := by
  intro h
  have h1 := congrFun (congrFun h 0) 1
  rw [mixW_false, mixW_true] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
  norm_num at h1

lemma mixW_sq (x : Bool) :
    mixW.ρ x * mixW.ρ x = mixW.ρ x - ((64 / 4225 : ℝ) : ℂ) • 1 := by
  cases x
  · rw [mixW_false]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [mixW_true]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The eigenvalues are `1/65` and `64/65`. -/
lemma mixW_eLam (x : Bool) (a : Fin 2) : eLam mixW x a = 1 / 65 ∨ eLam mixW x a = 64 / 65 := by
  have hsq : mixW.ρ x * mixW.ρ x = eU mixW x * Matrix.diagonal
      ((fun a => (eLam mixW x a : ℂ)) * fun a => (eLam mixW x a : ℂ)) * (eU mixW x)ᴴ := by
    conv_lhs => rw [rho_eq mixW x]
    exact conj_diag_mul mixW x _ _
  have hconj : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (eU mixW x)ᴴ * (eU mixW x * M * (eU mixW x)ᴴ) * eU mixW x = M := by
    intro M
    simp only [Matrix.mul_assoc]
    rw [eU_star_mul, Matrix.mul_one, ← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul]
  have h0 := congrArg (fun A => (eU mixW x)ᴴ * A * eU mixW x) (mixW_sq x)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    eU_star_mul] at h0
  rw [hsq, hconj] at h0
  conv_rhs at h0 => rw [rho_eq mixW x, hconj]
  have h1 := congrFun (congrFun h0 a) a
  simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Pi.mul_apply, smul_eq_mul, mul_one] at h1
  have h2 : eLam mixW x a * eLam mixW x a = eLam mixW x a - 64 / 4225 := by exact_mod_cast h1
  have h3 : (eLam mixW x a - 1 / 65) * (eLam mixW x a - 64 / 65) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · left; linarith
  · right; linarith

/-- `∑_{r,s} p_r q_s |⟨e_{xr}|e_{x̄s}⟩|² = Tr(ρ_x ρ_{x̄}) = 66704/105625`. -/
lemma mixW_pq (x : Bool) :
    ∑ r, ∑ s, eLam mixW x r * eLam mixW (!x) s * ‖ov mixW x (!x) r s‖ ^ 2 = 66704 / 105625 := by
  rw [← trace_conj_diag_mul, ← rho_eq, ← rho_eq]
  cases x
  · simp only [Bool.not_false]
    rw [mixW_false, mixW_true, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · simp only [Bool.not_true]
    rw [mixW_false, mixW_true, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

lemma mixW_col (x : Bool) (s : Fin 2) : ∑ r, ‖ov mixW x (!x) r s‖ ^ 2 = 1 := by
  rw [← sum_norm_ov_sq mixW (!x) x s]
  exact Finset.sum_congr rfl fun r _ => by rw [norm_ov_swap]

/-- Sum of a product of affine functions of the eigenvalues. -/
lemma mixW_affine (x : Bool) (A B A' B' : ℝ) :
    ∑ r, ∑ s, (A + B * eLam mixW x r) * (A' + B' * eLam mixW (!x) s) *
      ‖ov mixW x (!x) r s‖ ^ 2 =
      2 * A * A' + A * B' + B * A' + B * B' * (66704 / 105625) := by
  have h1 : ∑ r, ∑ s, ‖ov mixW x (!x) r s‖ ^ 2 = 2 := by
    simp only [sum_norm_ov_sq]; simp
  have h2 : ∑ r, ∑ s, eLam mixW x r * ‖ov mixW x (!x) r s‖ ^ 2 = 1 := by
    simp only [← Finset.mul_sum, sum_norm_ov_sq, mul_one, sum_eLam]
  have h3 : ∑ r, ∑ s, eLam mixW (!x) s * ‖ov mixW x (!x) r s‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mixW_col, mul_one, sum_eLam]
  calc _ = A * A' * (∑ r, ∑ s, ‖ov mixW x (!x) r s‖ ^ 2)
        + B * A' * (∑ r, ∑ s, eLam mixW x r * ‖ov mixW x (!x) r s‖ ^ 2)
        + A * B' * (∑ r, ∑ s, eLam mixW (!x) s * ‖ov mixW x (!x) r s‖ ^ 2)
        + B * B' * (∑ r, ∑ s, eLam mixW x r * eLam mixW (!x) s * ‖ov mixW x (!x) r s‖ ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          ring
    _ = _ := by rw [h1, h2, h3, mixW_pq]; ring

lemma pw_pos_eq {t : ℝ} (ht : 0 < t) (s : ℝ) : pw t s = t ^ s := by
  unfold pw; rw [if_neg ht.ne']

/-- `64^{k/6} = 2^k`. -/
lemma rpow_64 {s : ℝ} {k : ℕ} (hs : s = k / 6) : (64 : ℝ) ^ s = 2 ^ k := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), hs,
    show (6 : ℝ) * (k / 6) = k by ring, Real.rpow_natCast]

/-- On the two eigenvalues, `p^{k/6}` is an affine function of `p`. -/
lemma mixW_pw (x : Bool) (a : Fin 2) {s : ℝ} {k : ℕ} (hs : s = k / 6) :
    pw (eLam mixW x a) s = (1 / 65 : ℝ) ^ s * (1 - (2 ^ k - 1) / 63) +
      (1 / 65 : ℝ) ^ s * ((2 ^ k - 1) * 65 / 63) * eLam mixW x a := by
  rcases mixW_eLam x a with h | h
  · rw [h, pw_pos_eq (by norm_num)]; ring
  · rw [h, pw_pos_eq (by norm_num), show (64 / 65 : ℝ) = 64 * (1 / 65) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), rpow_64 hs]; ring

/-- Coordinate moments of the example at exponents `j/6`, `k/6` with `j + k = 6`. -/
lemma mixW_momC (x : Bool) {s t : ℝ} {j k : ℕ} (hs : s = j / 6) (ht : t = k / 6)
    (hst : s + t = 1) :
    momC mixW x (!x) s t =
      (1 / 65) * (2 + (2 ^ j - 1) + (2 ^ k - 1) + (2 ^ j - 1) * (2 ^ k - 1) * (16 / 25)) := by
  unfold momC
  simp only [mixW_pw x _ hs, mixW_pw (!x) _ ht]
  rw [mixW_affine]
  have h : (1 / 65 : ℝ) ^ s * (1 / 65 : ℝ) ^ t = 1 / 65 := by
    rw [← Real.rpow_add (by norm_num), hst, Real.rpow_one]
  linear_combination (2 + ((2 : ℝ) ^ j - 1) + (2 ^ k - 1) +
    (2 ^ j - 1) * (2 ^ k - 1) * (16 / 25)) * h

/-- `z = 1184/1625`. -/
theorem mixW_z : zB mixW = 1184 / 1625 := by
  have h := momC_half mixW false true
  have h2 := mixW_momC false (s := 1 / 2) (t := 1 / 2) (j := 3) (k := 3) (by norm_num) (by norm_num)
    (by norm_num)
  unfold zB
  rw [← h]
  rw [Bool.not_false] at h2
  rw [h2]; norm_num

/-- `f_0(1/3) = f_1(1/3) = 244/325`. -/
theorem mixW_mom_third (x : Bool) : mom mixW x (1 / 3) = 244 / 325 := by
  rw [mom_eq, mixW_momC x (j := 4) (k := 2) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ## Rational bounds for logarithms -/

lemma log_ge_series {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : y = (1 + x) / (1 - x)) :
    2 * (x + x ^ 3 / 3) ≤ Real.log y := by
  have h := Real.sum_range_le_log_div hx0 hx1 2
  rw [hy]; simp [Finset.sum_range_succ] at h; norm_num at h; linarith

lemma log_le_series {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : y = (1 + x) / (1 - x)) :
    Real.log y ≤ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (1 - x ^ 2)) := by
  have h := Real.log_div_le_sum_range_add hx0 hx1 3
  rw [hy]; simp [Finset.sum_range_succ] at h; norm_num at h; linarith

lemma log_a_ge : (1458 / 10000 : ℝ) ≤ Real.log (3250 / 2809) := by
  have := log_ge_series (x := 441 / 6059) (y := 3250 / 2809) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢; linarith

lemma log_d_le : Real.log (1625 / 1184) ≤ 3167 / 10000 := by
  have := log_le_series (x := 441 / 2809) (y := 1625 / 1184) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢; linarith

lemma log_m_ge : (2866 / 10000 : ℝ) ≤ Real.log (325 / 244) := by
  have := log_ge_series (x := 81 / 569) (y := 325 / 244) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢; linarith

lemma log_54_le : Real.log (5 / 4) ≤ 2232 / 10000 := by
  have := log_le_series (x := 1 / 9) (y := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

/-! ## Constants of the example -/

lemma mixW_a : aB mixW = Real.log (3250 / 2809) := by
  unfold aB; rw [mixW_z, ← Real.log_inv]; norm_num

lemma mixW_d0 : d0B mixW = Real.log (1625 / 1184) := by
  unfold d0B; rw [mixW_z, ← Real.log_inv]; norm_num

/-- `κ_{1/3} = 2 - 3 ln(325/244) / (2 ln(1625/1184))`. -/
theorem mixW_kappa : kappaU mixW (1 / 3) =
    2 - 3 * Real.log (325 / 244) / (2 * Real.log (1625 / 1184)) := by
  have hz0 : 0 < zB mixW := by rw [mixW_z]; norm_num
  have hz1 : zB mixW < 1 := by rw [mixW_z]; norm_num
  obtain ⟨hMN, hN, -, -, hk, -, -, -, -⟩ := prop1b mixW hz0 hz1
  rw [hk, hMN, hN, mixW_mom_third, mixW_mom_third, max_self, mixW_d0,
    show (244 / 325 : ℝ) = (325 / 244)⁻¹ by norm_num, Real.log_inv]
  ring

/-- `h(τ(q)) ≤ 0.055 ln 2` for the example. -/
lemma mixW_R1 : Real.binEntropy (tauB (zB mixW / (1 + zB mixW))) ≤ 55 / 1000 * Real.log 2 := by
  have hq : zB mixW / (1 + zB mixW) = 1184 / 2809 := by rw [mixW_z]; norm_num
  rw [hq]
  have hτ : tauB (1184 / 2809) ≤ 1 / 160 := by
    unfold tauB
    have : (79 / 160 : ℝ) ≤ √(1184 / 2809 * (1 - 1184 / 2809)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hτ0 := (tauB_mem (w := 1184 / 2809) (by norm_num) (by norm_num)).1
  have hmono : Real.binEntropy (tauB (1184 / 2809)) ≤ Real.binEntropy (1 / 160) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hτ0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hτ
  refine hmono.trans ?_
  rw [Real.binEntropy]
  have h1 : Real.log ((1 / 160 : ℝ)⁻¹) = 7 * Real.log 2 + Real.log (5 / 4) := by
    rw [show ((1 / 160 : ℝ)⁻¹) = 2 ^ 7 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 : Real.log ((1 - 1 / 160 : ℝ)⁻¹) ≤ 1 / 159 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - 1 / 160 : ℝ)⁻¹ by norm_num)
    refine this.trans ?_; norm_num
  rw [h1]
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  have h5 := log_54_le
  norm_num at h2 ⊢
  linarith

/-- **Proposition 3**, low rates (given Holevo (2000), eq. (7)): `E_± = F_±` for
`0 < R ≤ 0.075 ln 2`. -/
theorem mixW_reduction (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R)
    (hR2 : R ≤ 75 / 1000 * Real.log 2) :
    Eminus mixW R = Fminus mixW R ∧ Eplus mixW R = Fplus mixW R := by
  have hz0 : 0 < zB mixW := by rw [mixW_z]; norm_num
  have hz1 : zB mixW < 1 := by rw [mixW_z]; norm_num
  refine binary_E_eq_F mixW hz0 hz1 hH hR (hR2.trans ?_)
  have hk := kbin_le mixW hz0 hz1 (1 / 3) (by norm_num) (by norm_num)
  rw [mixW_kappa] at hk
  have hd := log_d_le
  have hd0 : 0 < Real.log (1625 / 1184) := Real.log_pos (by norm_num)
  have hm := log_m_ge
  have ha := log_a_ge
  have h1 : 13574 / 10000 ≤ 3 * Real.log (325 / 244) / (2 * Real.log (1625 / 1184)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 3574 / 10000 ≤ 1 - kbin mixW := by linarith
  have h3 := Real.log_two_lt_d9
  rw [mixW_a]
  nlinarith [mul_le_mul h2 ha (by norm_num) (by linarith)]

/-- **Proposition 3**, exact window (given Holevo (2000), eq. (7)): for
`0.055 ln 2 ≤ R ≤ 0.086 ln 2`, `E_-(R) = E_+(R) = ln(3250/2809) - R`. -/
theorem mixW_window (hH : HolevoSRMBound) {R : ℝ}
    (hR1 : 55 / 1000 * Real.log 2 ≤ R) (hR2 : R ≤ 86 / 1000 * Real.log 2) :
    Eminus mixW R = ((Real.log (3250 / 2809) - R : ℝ) : EReal) ∧
      Eplus mixW R = ((Real.log (3250 / 2809) - R : ℝ) : EReal) := by
  have hz0 : 0 < zB mixW := by rw [mixW_z]; norm_num
  have hz1 : zB mixW < 1 := by rw [mixW_z]; norm_num
  rw [← mixW_a]
  refine binary_exact_window mixW hz0 hz1 hH (mixW_R1.trans hR1) (hR2.trans ?_)
  have hk := kbin_le mixW hz0 hz1 (1 / 3) (by norm_num) (by norm_num)
  rw [mixW_kappa] at hk
  have hd0 : 0 < Real.log (1625 / 1184) := Real.log_pos (by norm_num)
  have hkd : kbin mixW * Real.log (1625 / 1184) ≤
      2 * Real.log (1625 / 1184) - 3 / 2 * Real.log (325 / 244) := by
    refine (mul_le_mul_of_nonneg_right hk hd0.le).trans (le_of_eq ?_)
    field_simp
  have hq : zB mixW / (1 + zB mixW) = 1184 / 2809 := by rw [mixW_z]; norm_num
  rw [hq, mixW_d0, mixW_a]
  have h3 := Real.log_two_lt_d9
  linarith [log_d_le, log_m_ge, log_a_ge]

end InfoTheory.PaperProofs.CqChannelLowRateReliability
