import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountExtraction

/-! Local Gaussian flatness from the gamma-weighted Gaussian norm. -/

open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_gamma_weight_near_peak {p θ B x h : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hB : 0 < B)
    (hh : h ≤ 1 / 8) (k : ℕ)
    (hx : |x - 2 * Real.sqrt (θ * B)| ≤ h * (2 * Real.sqrt (θ * B)))
    (hk : 36 * (k : ℝ) * h ^ 2 ≤ 1) :
    0 < x ∧ Real.exp (2 * (k : ℝ) * fractionalGammaHeight p θ θ - 1) ≤
      gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k (x ^ 2 / 4) := by
  let s := 2 * Real.sqrt (θ * B)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 4 * θ * B := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  let z := x / s
  have hz : |z - 1| ≤ h := by
    have heq : z - 1 = (x - s) / s := by dsimp only [z]; field_simp
    rw [heq, abs_div, abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr hx
  have hzlo : (7 / 8 : ℝ) ≤ z := by linarith only [(abs_le.mp hz).1, hh]
  have hzhi : z ≤ 9 / 8 := by linarith only [(abs_le.mp hz).2, hh]
  have hz₀ : 0 < z := by linarith only [hzlo]
  have hx₀ : 0 < x := (div_pos_iff_of_pos_right hs).mp hz₀
  refine ⟨hx₀, ?_⟩
  let v := z ^ 2
  have hv : (1 / 2 : ℝ) ≤ v := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) hzlo 2
    dsimp [v]
    linarith only [h]
  have hv₀ : 0 < v := by linarith only [hv]
  have hvsq : v = (x ^ 2 / 4 / B) / θ := by
    dsimp only [v, z]
    rw [div_pow, hs_sq]
    ring
  have hdev : |v - 1| ≤ 3 * h := by
    change |z ^ 2 - 1| ≤ 3 * h
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith only [hzlo] : 0 ≤ z + 1), mul_comm 3 h]
    exact mul_le_mul hz (by linarith only [hzhi]) (by linarith only [hzlo])
      ((abs_nonneg _).trans hz)
  have hvlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hv₀)
  rw [Real.log_inv] at hvlog
  have hlog : (v - 1) - Real.log v ≤ (v - 1) ^ 2 / v := by
    have heq : (v - 1) + (v⁻¹ - 1) = (v - 1) ^ 2 / v := by field_simp [hv₀.ne']; ring
    linarith only [hvlog, heq]
  have hdeficit : (v - 1) - Real.log v ≤ 18 * h ^ 2 := by
    have hsq : (v - 1) ^ 2 ≤ (3 * h) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdev 2
    apply hlog.trans
    apply (div_le_iff₀ hv₀).mpr
    have hs' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 18 * h ^ 2 by positivity)
    nlinarith only [hsq, hs']
  let t := x ^ 2 / 4 / B
  have ht : 0 < t := by dsimp [t]; positivity
  have hheight : fractionalGammaHeight p θ θ - fractionalGammaHeight p θ t =
      (v - 1) - Real.log v := by
    have hlog_eq : Real.log (θ / p) - Real.log (t / p) = -Real.log v := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv, hvsq]
      change Real.log ((θ / p) / (t / p)) = Real.log (t / θ)⁻¹
      congr 1
      field_simp
    have hlin : (p - θ) / θ - (p - t) / θ = v - 1 := by
      rw [hvsq]
      change _ = t / θ - 1
      field_simp
      ring
    unfold fractionalGammaHeight
    linarith only [hlog_eq, hlin]
  rw [fractionalGammaInput_eq_exp_height hp hθ hB (by positivity : 0 < x ^ 2 / 4)]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hdeficit (show 0 ≤ 2 * (k : ℝ) by positivity)
  change 2 * (k : ℝ) * fractionalGammaHeight p θ θ - 1 ≤ 2 * (k : ℝ) * fractionalGammaHeight p θ t
  rw [← hheight] at h
  nlinarith only [h, hk]

/-- A pointwise lower weight bound transfers the weighted squared-integral
estimate to an unweighted estimate on a smaller spatial window. -/
theorem local_gaussian_sq_of_weighted {I J : Set ℝ} (hI : MeasurableSet I)
    (hJ : MeasurableSet J) (hJI : J ⊆ I) {χ G : ℝ → ℝ} {C K : ℝ}
    (hG : IntegrableOn (fun x => G x ^ 2) J)
    (hχ : ∀ x ∈ J, Real.exp K ≤ χ x)
    (hχG : IntegrableOn (fun x => (Real.sqrt (χ x) * G x) ^ 2) I)
    (hbound : (∫ x in I, (Real.sqrt (χ x) * G x) ^ 2) ≤ C) :
    (∫ x in J, G x ^ 2) ≤ C * Real.exp (-K) := by
  have hb : Real.exp K * (∫ x in J, G x ^ 2) ≤ (∫ x in J, (Real.sqrt (χ x) * G x) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hG.const_mul _) (hχG.mono_set hJI)
      ((ae_restrict_mem hJ).mono fun x hx => ?_)
    change Real.exp K * G x ^ 2 ≤ (Real.sqrt (χ x) * G x) ^ 2
    rw [mul_pow, Real.sq_sqrt ((Real.exp_nonneg _).trans (hχ x hx))]
    exact mul_le_mul_of_nonneg_right (hχ x hx) (sq_nonneg _)
  have hle : Real.exp K * (∫ x in J, G x ^ 2) ≤ C :=
    hb.trans ((setIntegral_mono_set hχG
      ((ae_restrict_mem hI).mono fun _ _ => sq_nonneg _) (Eventually.of_forall hJI)).trans hbound)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hle

/-- Removing the peak-height weight on the Gaussian window centered at the
corresponding fractional intensity. -/
theorem fractional_local_gaussian_of_weighted {B p θ h C : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hB : 0 < B) (hh : h ≤ 1 / 8) (k : ℕ)
    (hk : 36 * (k : ℝ) * h ^ 2 ≤ 1)
    {I : Set ℝ} (hI : MeasurableSet I) (G : ℝ → ℝ) :
    let s := 2 * Real.sqrt (θ * B)
    let J := Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ))
    let χ (x : ℝ) := gammaInputWeight (fractionalGammaNorm p θ B k)
      (fractionalGammaScale θ B k) k (x ^ 2 / 4)
    B ^ (1 / 4 : ℝ) ≤ h * s →
    J ⊆ I →
    IntegrableOn (fun x => G x ^ 2) J →
    IntegrableOn (fun x => (Real.sqrt (χ x) * G x) ^ 2) I →
    (∫ x in I, (Real.sqrt (χ x) * G x) ^ 2) ≤ C →
    (∫ x in J, G x ^ 2) ≤ (C * Real.exp 1) *
      Real.exp (-(2 * (k : ℝ) * fractionalGammaHeight p θ θ)) := by
  intro s J χ hwidth hJI hG hχG hupper
  have hw (x : ℝ) (hx : x ∈ J) :
      Real.exp (2 * (k : ℝ) * fractionalGammaHeight p θ θ - 1) ≤ χ x := by
    have hx' : |x - s| ≤ B ^ (1 / 4 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    exact (fractional_gamma_weight_near_peak hp hθ hB hh k (hx'.trans hwidth) hk).2
  have hb := local_gaussian_sq_of_weighted hI measurableSet_Icc hJI hG hw hχG hupper
  refine hb.trans_eq ?_
  rw [neg_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  ring

run_cmd do
  for result in #[``fractional_gamma_weight_near_peak, ``local_gaussian_sq_of_weighted,
      ``fractional_local_gaussian_of_weighted] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
