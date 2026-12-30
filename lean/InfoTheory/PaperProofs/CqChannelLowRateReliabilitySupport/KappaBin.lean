import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaStrict
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.MixedExample

/-!
# Proposition 1(d): `κ_bin = κ_{1/3}`, and the printed hypotheses on the channel

* `mom_third_le_interp`: `f_x(1/3) ≤ f_{x̄}(2u)^{1/3} f_x(u)^{2/3}` (log-convexity of
  `s ↦ f_x(s)` at the points `1 - 2u` and `u`, since `(1 - 2u)/3 + 2u/3 = 1/3`).  No full-rank
  assumption is used; at `2u = 1` the factor `f_{x̄}(1)` is `Tr(Π_{x̄} ρ_x)`.
* `kappa_third_le_kappaU`: `κ_{1/3} ≤ κ_u` for every `u`.
* `kbin_eq_third`, `kbin_closed_form`: `κ_bin = κ_{1/3} = 2 + 3 ln max_x f_x(1/3) / (2 d₀)`.
* `mixW_kbin`: the value of `κ_bin` in the example of Proposition 3.
* `zB_pos_iff`, `zB_lt_one_iff`, `zB_lt_one_of_not_commute`: `0 < z` iff `Tr(ρ_0 ρ_1) ≠ 0`, `z < 1`
  iff `ρ_0 ≠ ρ_1`; in particular `z < 1` for a noncommuting pair.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d)

/-! ## The interpolation inequality -/

/-- Pointwise Hölder identity with weights `1/3, 2/3`. -/
lemma term_interp {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (u : ℝ) :
    pw p (2 / 3) * pw q (1 / 3) * c =
      (pw p (2 * u) * pw q (1 - 2 * u) * c) ^ (1 / 3 : ℝ) *
        (pw p (1 - u) * pw q u * c) ^ (2 / 3 : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [pw_zero_left, zero_mul]
    rw [Real.zero_rpow (by norm_num)]; simp
  rcases hq.eq_or_lt with rfl | hq'
  · simp only [pw_zero_left, zero_mul, mul_zero]
    rw [Real.zero_rpow (by norm_num)]; simp
  simp only [pw, if_neg hp'.ne', if_neg hq'.ne']
  rw [Real.mul_rpow (by positivity) hc, Real.mul_rpow (by positivity) hc,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp, ← Real.rpow_mul hq, ← Real.rpow_mul hp, ← Real.rpow_mul hq]
  have e1 : p ^ (2 / 3 : ℝ) = p ^ (2 * u * (1 / 3) : ℝ) * p ^ ((1 - u) * (2 / 3) : ℝ) := by
    rw [← Real.rpow_add hp']; congr 1; ring
  have e2 : q ^ (1 / 3 : ℝ) = q ^ ((1 - 2 * u) * (1 / 3) : ℝ) * q ^ (u * (2 / 3) : ℝ) := by
    rw [← Real.rpow_add hq']; congr 1; ring
  have e3 : c = c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add' hc (by norm_num)]; norm_num
  rw [e1, e2]
  conv_lhs => rw [e3]
  ring

/-- `f_x(1/3) ≤ f_{x̄}(2u)^{1/3} f_x(u)^{2/3}`. -/
theorem mom_third_le_interp (x : Bool) (u : ℝ)
    (hA : 0 < mom W (!x) (2 * u)) (hB : 0 < mom W x u) :
    mom W x (1 / 3) ≤ mom W (!x) (2 * u) ^ (1 / 3 : ℝ) * mom W x u ^ (2 / 3 : ℝ) := by
  have eA : mom W (!x) (2 * u) = momC W x (!x) (2 * u) (1 - 2 * u) := by
    rw [mom_eq, Bool.not_not, ← momC_swap W x (!x)]
  have eB : mom W x u = momC W x (!x) (1 - u) u := mom_eq W x u
  have e3 : mom W x (1 / 3) = momC W x (!x) (2 / 3) (1 / 3) := by
    rw [mom_eq]; norm_num
  rw [eA] at hA ⊢
  rw [eB] at hB ⊢
  rw [e3]
  set A := momC W x (!x) (2 * u) (1 - 2 * u)
  set B := momC W x (!x) (1 - u) u
  set K := A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)
  have hK : 0 < K := by positivity
  set a : Fin d → Fin d → ℝ := fun r s =>
    pw (eLam W x r) (2 * u) * pw (eLam W (!x) s) (1 - 2 * u) * ‖ov W x (!x) r s‖ ^ 2
  set b : Fin d → Fin d → ℝ := fun r s =>
    pw (eLam W x r) (1 - u) * pw (eLam W (!x) s) u * ‖ov W x (!x) r s‖ ^ 2
  have ha : ∀ r s, 0 ≤ a r s := fun r s =>
    mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
      (sq_nonneg _)
  have hb : ∀ r s, 0 ≤ b r s := fun r s =>
    mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
      (sq_nonneg _)
  have hpt : ∀ r s, pw (eLam W x r) (2 / 3) * pw (eLam W (!x) s) (1 / 3) *
      ‖ov W x (!x) r s‖ ^ 2 ≤ K * ((1 / 3) * (a r s / A) + (2 / 3) * (b r s / B)) := by
    intro r s
    rw [term_interp (eLam_nonneg W _ _) (eLam_nonneg W _ _) (sq_nonneg _) u]
    have h1 : a r s = A * (a r s / A) := by field_simp
    have h2 : b r s = B * (b r s / B) := by field_simp
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 3) (w₂ := 2 / 3)
      (p₁ := a r s / A) (p₂ := b r s / B) (by norm_num) (by norm_num)
      (div_nonneg (ha r s) hA.le) (div_nonneg (hb r s) hB.le) (by norm_num)
    change a r s ^ (1 / 3 : ℝ) * b r s ^ (2 / 3 : ℝ) ≤ _
    rw [h1, h2, Real.mul_rpow hA.le (div_nonneg (ha r s) hA.le),
      Real.mul_rpow hB.le (div_nonneg (hb r s) hB.le)]
    rw [← h1, ← h2]
    calc A ^ (1 / 3 : ℝ) * (a r s / A) ^ (1 / 3 : ℝ) * (B ^ (2 / 3 : ℝ) * (b r s / B) ^ (2 / 3 : ℝ))
        = K * ((a r s / A) ^ (1 / 3 : ℝ) * (b r s / B) ^ (2 / 3 : ℝ)) := by simp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgm hK.le
  calc momC W x (!x) (2 / 3) (1 / 3)
      ≤ ∑ r, ∑ s, K * ((1 / 3) * (a r s / A) + (2 / 3) * (b r s / B)) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hpt r s
    _ = K * ((1 / 3) * ((∑ r, ∑ s, a r s) / A) + (2 / 3) * ((∑ r, ∑ s, b r s) / B)) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div, mul_add]
    _ = K := by
        have hA' : (∑ r, ∑ s, a r s) = A := rfl
        have hB' : (∑ r, ∑ s, b r s) = B := rfl
        rw [hA', hB', div_self hA.ne', div_self hB.ne']; ring

/-! ## `κ_bin = κ_{1/3}` -/

/-- Every moment is positive when `z > 0`. -/
lemma mom_pos (hz0 : 0 < zB W) (x : Bool) (s : ℝ) : 0 < mom W x s := by
  have h := mom_mul_ge W s
  have h2 : 0 < zB W ^ 2 := by positivity
  refine lt_of_le_of_ne (mom_nonneg W x s) fun h0 => ?_
  cases x <;> rw [← h0] at h <;> simp at h <;> linarith

/-- `κ_{1/3} ≤ κ_u` for every `u`. -/
theorem kappa_third_le_kappaU (hz0 : 0 < zB W) (hz1 : zB W < 1) (u : ℝ) :
    kappaU W (1 / 3) ≤ kappaU W u := by
  obtain ⟨hMN, hN, hlo, -, hk, -, -, -, -⟩ := prop1b W hz0 hz1
  have hd := d0B_pos W hz0 hz1
  obtain ⟨x, hx⟩ : ∃ x, Mu W (1 / 3) = mom W x (1 / 3) := by
    rw [hMN, hN]
    rcases max_choice (mom W false (1 / 3)) (mom W true (1 / 3)) with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, h1⟩
  have hA := mom_pos W hz0 (!x) (2 * u)
  have hB := mom_pos W hz0 x u
  have hM : mom W (!x) (2 * u) ≤ Mu W u := by
    unfold Mu
    cases x
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hNu : mom W x u ≤ Nu W u := by
    unfold Nu
    cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlog : Real.log (Mu W (1 / 3)) ≤
      1 / 3 * Real.log (Mu W u) + 2 / 3 * Real.log (Nu W u) := by
    have h1 := Real.log_le_log (mom_pos W hz0 x (1 / 3)) (mom_third_le_interp W x u hA hB)
    rw [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
      Real.log_rpow hA, Real.log_rpow hB] at h1
    have h2 := Real.log_le_log hA hM
    have h3 := Real.log_le_log hB hNu
    rw [hx]; linarith
  refine le_trans ?_ (le_max_right _ _)
  rw [hk]
  have h4 : 3 * Real.log (Mu W (1 / 3)) / (2 * d0B W) =
      (3 / 2 * Real.log (Mu W (1 / 3))) / d0B W := by field_simp
  rw [h4]
  have := div_le_div_of_nonneg_right (c := d0B W)
    (show 3 / 2 * Real.log (Mu W (1 / 3)) ≤ Real.log (Mu W u) / 2 + Real.log (Nu W u) by
      linarith) hd.le
  linarith

/-- **Proposition 1(d)**: the infimum over `u` is attained at `u = 1/3`. -/
theorem kbin_eq_third (hz0 : 0 < zB W) (hz1 : zB W < 1) : kbin W = kappaU W (1 / 3) := by
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
  exact le_antisymm (kbin_le W hz0 hz1 (1 / 3) (by norm_num) (by norm_num))
    (le_ciInf fun u => kappa_third_le_kappaU W hz0 hz1 u)

/-- **Proposition 1(d)**, closed form: `κ_bin = 2 + 3 ln max_x f_x(1/3) / (2 d₀)`. -/
theorem kbin_closed_form (hz0 : 0 < zB W) (hz1 : zB W < 1) :
    kbin W = 2 + 3 * Real.log (max (mom W false (1 / 3)) (mom W true (1 / 3))) /
      (2 * d0B W) := by
  obtain ⟨hMN, hN, -, -, hk, -, -, -, -⟩ := prop1b W hz0 hz1
  rw [kbin_eq_third W hz0 hz1, hk, hMN, hN]

/-- `κ_bin` of the example in Proposition 3. -/
theorem mixW_kbin : kbin mixW =
    2 - 3 * Real.log (325 / 244) / (2 * Real.log (1625 / 1184)) := by
  rw [kbin_eq_third mixW (by rw [mixW_z]; norm_num) (by rw [mixW_z]; norm_num), mixW_kappa]

/-! ## The printed hypotheses: distinct, nonorthogonal, noncommuting -/

/-- `Tr(ρ_0 ρ_1)` in coordinates. -/
lemma trace_rho_mul :
    (W.ρ false * W.ρ true).trace.re =
      ∑ r, ∑ s, eLam W false r * eLam W true s * ‖ov W false true r s‖ ^ 2 := by
  conv_lhs => rw [rho_eq W false, rho_eq W true]
  exact trace_conj_diag_mul W false true _ _

/-- `z > 0` iff the outputs are nonorthogonal, `Tr(ρ_0 ρ_1) ≠ 0`. -/
theorem zB_pos_iff : 0 < zB W ↔ (W.ρ false * W.ρ true).trace ≠ 0 := by
  have him : (W.ρ false * W.ρ true).trace = (((W.ρ false * W.ρ true).trace.re : ℝ) : ℂ) := by
    have h := trace_mul_nonneg (W.psd false) (W.psd true)
    exact (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h))
  have hiff : zB W = 0 ↔ (W.ρ false * W.ρ true).trace.re = 0 := by
    have hz : zB W = ∑ r, ∑ s, √(eLam W false r) * √(eLam W true s) *
        ‖ov W false true r s‖ ^ 2 := affinity_eq W false true
    rw [hz, trace_rho_mul]
    have n1 : ∀ r s, 0 ≤ √(eLam W false r) * √(eLam W true s) * ‖ov W false true r s‖ ^ 2 :=
      fun r s => by positivity
    have n2 : ∀ r s, 0 ≤ eLam W false r * eLam W true s * ‖ov W false true r s‖ ^ 2 :=
      fun r s => mul_nonneg (mul_nonneg (eLam_nonneg W _ _) (eLam_nonneg W _ _)) (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun s _ => n1 r s,
      Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun s _ => n2 r s]
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => n1 r s,
      Finset.sum_eq_zero_iff_of_nonneg fun s _ => n2 r s]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    simp only [mul_eq_zero, Real.sqrt_eq_zero (eLam_nonneg W _ _)]
  have h0 : 0 ≤ zB W := affinity_nonneg W false true
  rw [h0.lt_iff_ne', Ne, hiff, him]
  simp

/-- `z < 1` iff the outputs are distinct (equality case of `2 - 2z = Tr (√ρ_0 - √ρ_1)²`). -/
theorem zB_lt_one_iff : zB W < 1 ↔ W.ρ false ≠ W.ρ true := by
  set S := CFC.sqrt (W.ρ false) with hS
  set T := CFC.sqrt (W.ρ true) with hT
  have hSS : S * S = W.ρ false :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (W.psd false))
  have hTT : T * T = W.ρ true :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (W.psd true))
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W.ρ false))).1
  have hTH : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W.ρ true))).1
  have hz : zB W = (S * T).trace.re := rfl
  have key : ((S - T)ᴴ * (S - T)).trace.re = 2 - 2 * zB W := by
    rw [Matrix.conjTranspose_sub, hSH, hTH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hSS, hTT, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, W.trace_one, W.trace_one,
      Matrix.trace_mul_comm T S, hz]
    simp only [Complex.sub_re, Complex.one_re]; ring
  have hnn := trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self (S - T))
  rw [key] at hnn
  constructor
  · intro h heq
    have h1 : zB W = 1 := by
      have : zB W = affinity W false false := by unfold zB affinity; rw [heq]
      rw [this, affinity_self]
    linarith
  · intro hne
    refine lt_of_le_of_ne (by linarith) fun h1 => hne ?_
    have h0 : ((S - T)ᴴ * (S - T)).trace = 0 := by
      have hp := (Matrix.posSemidef_conjTranspose_mul_self (S - T)).trace_nonneg
      have := Complex.eq_re_of_ofReal_le (r := 0) (by simpa only [Complex.ofReal_zero] using hp)
      rw [this, key, h1]; norm_num
    have h2 : S - T = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
    rw [← hSS, ← hTT, sub_eq_zero.mp h2]

/-- A noncommuting pair has `z < 1`. -/
theorem zB_lt_one_of_not_commute
    (hnc : W.ρ false * W.ρ true ≠ W.ρ true * W.ρ false) : zB W < 1 :=
  (zB_lt_one_iff W).mpr fun h => hnc (by rw [h])

/-- **Corollary 1** in the printed form: noncommuting, nonorthogonal outputs (given Holevo (2000),
eq. (7)). -/
theorem noncommuting_reduction' (hno : (W.ρ false * W.ρ true).trace ≠ 0)
    (hnc : W.ρ false * W.ρ true ≠ W.ρ true * W.ρ false) (hH : HolevoSRMBound) :
    0 < (1 - kbin W) * aB W ∧ ∀ R, 0 < R → R ≤ (1 - kbin W) * aB W →
      Eminus W R = Fminus W R ∧ Eplus W R = Fplus W R :=
  noncommuting_reduction W ((zB_pos_iff W).mpr hno) (zB_lt_one_of_not_commute W hnc) hnc hH

end InfoTheory.PaperProofs.CqChannelLowRateReliability
