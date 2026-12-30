import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.DiscreteGaussian
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Entropy scale of the centered discrete Gaussian

The normalizer follows from Poisson summation. Finite dilation inequalities for
the underlying Gaussian summands then bound the normalized second moment on
both sides without differentiating an infinite series.
-/

open Filter Topology Asymptotics

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private noncomputable def centeredDGNorm (σ : ℝ) : ℝ :=
  ∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))

private noncomputable def centeredDGEnergy (σ : ℝ) : ℝ :=
  (∑' j : ℤ, ((j : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))) /
    centeredDGNorm σ

private theorem centeredDGNorm_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun j : ℤ => Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))) := by
  have hs := summable_exp_neg_mul_sq (c := 1 / (2 * σ ^ 2)) (by positivity)
  exact hs.congr fun j => by congr 1; ring

private theorem centeredDGEnergy_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun j : ℤ => ((j : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))) := by
  have hs := (summable_sq_mul_exp_neg_mul_sq (c := 1 / (2 * σ ^ 2)) (by positivity)).div_const
    (2 * σ ^ 2)
  refine hs.congr fun j => ?_
  have he : -(1 / (2 * σ ^ 2)) * (j : ℝ) ^ 2 = -(j : ℝ) ^ 2 / (2 * σ ^ 2) := by ring
  rw [he]
  ring

private theorem centeredDGNorm_pos {σ : ℝ} (hσ : 0 < σ) : 0 < centeredDGNorm σ := by
  have h := (centeredDGNorm_summable hσ).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  have h' : (1 : ℝ) ≤ centeredDGNorm σ := by simpa [centeredDGNorm] using h
  linarith

private theorem centeredDG_entropy_eq_normalizer_add_energy {σ : ℝ} (hσ : 0 < σ) :
    (centeredDG σ hσ).entropy = Real.log (centeredDGNorm σ) + centeredDGEnergy σ := by
  let P := centeredDG σ hσ
  let Z := centeredDGNorm σ
  have hZpos : 0 < Z := centeredDGNorm_pos hσ
  have hpoint (j : ℤ) :
      entTerm (P.pmf j) = Real.log Z * P.pmf j +
        (((j : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))) / Z := by
    have hp : 0 < P.pmf j := div_pos (Real.exp_pos _) hZpos
    unfold entTerm
    rw [ite_eq_right (not_le.mpr hp)]
    change
      -(Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) *
          Real.log (Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) = _
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    change _ = Real.log Z * (Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) + _
    ring
  change (∑' j : ℤ, entTerm (P.pmf j)) = _
  simp_rw [hpoint]
  rw [(P.summable.mul_left _).tsum_add ((centeredDGEnergy_summable hσ).div_const Z),
    tsum_mul_left, P.tsum_one, mul_one, tsum_div_const]
  rfl

private theorem centeredDGNorm_poisson {σ : ℝ} (hσ : 0 < σ) :
    centeredDGNorm σ = σ * Real.sqrt (2 * Real.pi) *
      ∑' j : ℤ, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * (j : ℝ) ^ 2) := by
  have hnorm : centeredDGNorm σ = theta3 (Real.sqrt 2 * σ) := by
    apply tsum_congr
    intro j
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnorm, theta3_poisson (by positivity : 0 < Real.sqrt 2 * σ)]
  have hfac : Real.sqrt 2 * σ * Real.sqrt Real.pi = σ * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hfac, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply congrArg (fun total : ℝ => σ * Real.sqrt (2 * Real.pi) * total)
  apply tsum_congr
  intro j
  congr 1
  ring

private theorem centeredDGNorm_ratio_tendsto :
    Tendsto (fun σ : ℝ => centeredDGNorm σ / (σ * Real.sqrt (2 * Real.pi))) atTop (𝓝 1) := by
  let u (σ : ℝ) (j : ℤ) := Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * (j : ℝ) ^ 2)
  have hsum : Tendsto (fun σ : ℝ => ∑' j : ℤ, u σ j) atTop
      (𝓝 (∑' j : ℤ, if j = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (f := u)
      (summable_exp_neg_mul_sq (c := 2 * Real.pi ^ 2) (by positivity)) ?_ ?_
    · intro j
      by_cases hj : j = 0
      · subst j
        simp [u]
      · simp only [hj, ite_false]
        have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
        have hc : 0 < 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by positivity
        have hpow : Tendsto (fun σ : ℝ => σ ^ 2) atTop atTop :=
          tendsto_pow_atTop (by decide)
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hpow.const_mul_atTop hc)).congr ?_
        intro σ
        dsimp only [Function.comp_apply, u]
        congr 1
        ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ j
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hs : (1 : ℝ) ≤ σ ^ 2 := by nlinarith only [hσ, sq_nonneg (σ - 1)]
      have hj : 0 ≤ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hs hj]
  simp only [tsum_ite_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  rw [centeredDGNorm_poisson hσ]
  exact (mul_div_cancel_left₀ _ (by positivity : σ * Real.sqrt (2 * Real.pi) ≠ 0)).symm

private theorem centeredDGNorm_scaled_ratio_tendsto {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun σ : ℝ => centeredDGNorm (ρ * σ) / centeredDGNorm σ) atTop (𝓝 ρ) := by
  let R (σ : ℝ) := centeredDGNorm σ / (σ * Real.sqrt (2 * Real.pi))
  have hR : Tendsto R atTop (𝓝 1) := centeredDGNorm_ratio_tendsto
  have hR' : Tendsto (fun σ : ℝ => R (ρ * σ)) atTop (𝓝 1) :=
    hR.comp (tendsto_id.const_mul_atTop hρ)
  have hratio : Tendsto (fun σ : ℝ => ρ * (R (ρ * σ) / R σ)) atTop (𝓝 ρ) := by
    have hh := (hR'.div hR one_ne_zero).const_mul ρ
    change Tendsto (fun σ : ℝ => ρ * (R (ρ * σ) / R σ)) atTop
      (𝓝 (ρ * (1 / 1))) at hh
    simpa only [div_one, mul_one] using hh
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  dsimp only [R]
  have hZ := (centeredDGNorm_pos hσ).ne'
  have hden : σ * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hden' : ρ * σ * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hZ, hden, hden', hρ.ne'] <;> ring

private theorem centeredDGEnergy_dilation_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 1 < ρ) :
    (1 - centeredDGNorm (σ / ρ) / centeredDGNorm σ) / (ρ ^ 2 - 1) ≤ centeredDGEnergy σ ∧
      centeredDGEnergy σ ≤
        (centeredDGNorm (ρ * σ) / centeredDGNorm σ - 1) / (1 - 1 / ρ ^ 2) := by
  have hρ₀ : 0 < ρ := lt_trans zero_lt_one hρ
  have hρsq : 1 < ρ ^ 2 := by nlinarith only [hρ, sq_nonneg (ρ - 1)]
  let t (j : ℤ) := (j : ℝ) ^ 2 / (2 * σ ^ 2)
  let a (j : ℤ) := Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))
  let small (j : ℤ) := Real.exp (-(j : ℝ) ^ 2 / (2 * (σ / ρ) ^ 2))
  let big (j : ℤ) := Real.exp (-(j : ℝ) ^ 2 / (2 * (ρ * σ) ^ 2))
  let d := ρ ^ 2 - 1
  let e := 1 - 1 / ρ ^ 2
  have hd : 0 < d := sub_pos.mpr hρsq
  have he : 0 < e := sub_pos.mpr ((div_lt_one (by positivity)).mpr hρsq)
  have hs : Summable (fun j => t j * a j) := centeredDGEnergy_summable hσ
  have ha : Summable a := centeredDGNorm_summable hσ
  have hsmall : Summable small := centeredDGNorm_summable (div_pos hσ hρ₀)
  have hbig : Summable big := centeredDGNorm_summable (mul_pos hρ₀ hσ)
  have hlow (j : ℤ) : a j - small j ≤ d * (t j * a j) := by
    have hrel : small j = a j * Real.exp (-d * t j) := by
      dsimp only [small, a, d, t]
      rw [← Real.exp_add]
      congr 1
      field_simp [hσ.ne', hρ₀.ne'] <;> ring
    have hexp : 1 - Real.exp (-d * t j) ≤ d * t j := by
      linarith only [Real.add_one_le_exp (-d * t j)]
    rw [hrel]
    calc
      a j - a j * Real.exp (-d * t j) = a j * (1 - Real.exp (-d * t j)) := by ring
      _ ≤ a j * (d * t j) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = d * (t j * a j) := by ring
  have hupp (j : ℤ) : e * (t j * a j) ≤ big j - a j := by
    have hrel : big j = a j * Real.exp (e * t j) := by
      dsimp only [big, a, e, t]
      rw [← Real.exp_add]
      congr 1
      field_simp [hσ.ne', hρ₀.ne'] <;> ring
    have hexp : e * t j ≤ Real.exp (e * t j) - 1 := by linarith only [Real.add_one_le_exp (e * t j)]
    rw [hrel]
    calc
      e * (t j * a j) = a j * (e * t j) := by ring
      _ ≤ a j * (Real.exp (e * t j) - 1) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = a j * Real.exp (e * t j) - a j := by ring
  have hlo := (ha.sub hsmall).tsum_le_tsum hlow (hs.mul_left d)
  have hup := (hs.mul_left e).tsum_le_tsum hupp (hbig.sub ha)
  rw [ha.tsum_sub hsmall, tsum_mul_left] at hlo
  rw [hbig.tsum_sub ha, tsum_mul_left] at hup
  have hZ : 0 < centeredDGNorm σ := centeredDGNorm_pos hσ
  have hleft := div_le_div_of_nonneg_right hlo hZ.le
  have hright := div_le_div_of_nonneg_right hup hZ.le
  change (centeredDGNorm σ - centeredDGNorm (σ / ρ)) / centeredDGNorm σ ≤
    d * (∑' j : ℤ, t j * a j) / centeredDGNorm σ at hleft
  change e * (∑' j : ℤ, t j * a j) / centeredDGNorm σ ≤
    (centeredDGNorm (ρ * σ) - centeredDGNorm σ) / centeredDGNorm σ at hright
  rw [sub_div, div_self hZ.ne', mul_div_assoc] at hleft hright
  constructor
  · apply (div_le_iff₀ hd).mpr
    simpa [centeredDGEnergy, t, a, mul_comm d] using hleft
  · apply (le_div_iff₀ he).mpr
    simpa [centeredDGEnergy, t, a, mul_comm e] using hright

private theorem centeredDGEnergy_tendsto :
    Tendsto centeredDGEnergy atTop (𝓝 (1 / 2 : ℝ)) := by
  let l (ρ : ℝ) := 1 / (ρ * (ρ + 1))
  let u (ρ : ℝ) := ρ ^ 2 / (ρ + 1)
  have hl : Tendsto l (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hden : (1 : ℝ) * (1 + 1) ≠ 0 := by norm_num
    have hc : ContinuousAt l 1 :=
      continuousAt_const.div (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) hden
    have hv : l 1 = (1 / 2 : ℝ) := by norm_num [l]
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hden : (1 : ℝ) + 1 ≠ 0 := by norm_num
    have hc : ContinuousAt u 1 :=
      (continuousAt_id.pow 2).div (continuousAt_id.add continuousAt_const) hden
    have hv : u 1 = (1 / 2 : ℝ) := by norm_num [u]
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlow (ρ : ℝ) (hρ : 1 < ρ) :
      Tendsto (fun σ : ℝ => (1 - centeredDGNorm (σ / ρ) / centeredDGNorm σ) / (ρ ^ 2 - 1))
        atTop (𝓝 (l ρ)) := by
    have hρ₀ : 0 < ρ := lt_trans zero_lt_one hρ
    have hρsq : 1 < ρ ^ 2 := by nlinarith only [hρ, sq_nonneg (ρ - 1)]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (centeredDGNorm_scaled_ratio_tendsto (inv_pos.mpr hρ₀))
    have hin := hsub.div_const (ρ ^ 2 - 1)
    have hval : (1 - ρ⁻¹) / (ρ ^ 2 - 1) = l ρ := by
      dsimp only [l]
      field_simp [(sub_pos.mpr hρsq).ne', hρ₀.ne', (by positivity : ρ + 1 ≠ 0)] <;> ring
    simpa only [← div_eq_inv_mul, hval] using hin
  have hupp (ρ : ℝ) (hρ : 1 < ρ) :
      Tendsto (fun σ : ℝ => (centeredDGNorm (ρ * σ) / centeredDGNorm σ - 1) / (1 - 1 / ρ ^ 2))
        atTop (𝓝 (u ρ)) := by
    have hρ₀ : 0 < ρ := lt_trans zero_lt_one hρ
    have hρsq : 1 < ρ ^ 2 := by nlinarith only [hρ, sq_nonneg (ρ - 1)]
    have he : 0 < 1 - 1 / ρ ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hρsq)
    have hsub := (centeredDGNorm_scaled_ratio_tendsto hρ₀).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hin := hsub.div_const (1 - 1 / ρ ^ 2)
    have hval : (ρ - 1) / (1 - 1 / ρ ^ 2) = u ρ := by
      dsimp only [u]
      field_simp [he.ne', hρ₀.ne', (by positivity : ρ + 1 ≠ 0)] <;> ring
    rwa [hval] at hin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have he : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), a < l ρ := hl.eventually (Ioi_mem_nhds ha)
    obtain ⟨ρ, hlρ, hρ⟩ := (he.and self_mem_nhdsWithin).exists
    have hh := (hlow ρ hρ).eventually (Ioi_mem_nhds hlρ)
    filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with σ hσ₁ hσ₂
    exact hσ₁.trans_le (centeredDGEnergy_dilation_bounds hσ₂ hρ).1
  · intro b hb
    have he : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), u ρ < b := hu.eventually (Iio_mem_nhds hb)
    obtain ⟨ρ, huρ, hρ⟩ := (he.and self_mem_nhdsWithin).exists
    have hh := (hupp ρ hρ).eventually (Iio_mem_nhds huρ)
    filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with σ hσ₁ hσ₂
    exact (centeredDGEnergy_dilation_bounds hσ₂ hρ).2.trans_lt hσ₁

/-- The centered discrete Gaussian entropy is asymptotic to the matching
continuous Gaussian entropy, with additive error tending to zero. -/
theorem centeredDG_entropy_asymptotic :
    Tendsto (fun σ : ℝ => if hσ : 0 < σ then
      (centeredDG σ hσ).entropy - (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) else 0)
      atTop (𝓝 0) := by
  have hlog : Tendsto
      (fun σ : ℝ => Real.log (centeredDGNorm σ / (σ * Real.sqrt (2 * Real.pi))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp centeredDGNorm_ratio_tendsto
  have he : Tendsto (fun σ : ℝ => centeredDGEnergy σ - 1 / 2) atTop (𝓝 0) := by
    simpa only [sub_self] using
      centeredDGEnergy_tendsto.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hh := hlog.add he
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  simp only [dif_pos hσ]
  rw [centeredDG_entropy_eq_normalizer_add_energy hσ]
  have hZ := (centeredDGNorm_pos hσ).ne'
  have hunit : (0 : ℝ) < σ * Real.sqrt (2 * Real.pi) := by positivity
  rw [Real.log_div hZ hunit.ne']
  have hlogs : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) =
      Real.log (σ * Real.sqrt (2 * Real.pi)) + 1 / 2 := by
    have hEq : 2 * Real.pi * Real.exp 1 * σ ^ 2 = (σ * Real.sqrt (2 * Real.pi)) ^ 2 * Real.exp 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      ring
    rw [hEq, Real.log_mul (pow_ne_zero _ hunit.ne') (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    norm_num
    <;> ring
  rw [hlogs]
  ring

private noncomputable def centeredDGDeficit (σ : ℝ) : ℝ :=
  (1 / 2) * Real.log 2 - (1 / 2) * binEnt (dgWeight σ)

private noncomputable def centeredDGExponent (σ : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * σ ^ 2

private theorem centeredDGExponent_tendsto : Tendsto centeredDGExponent atTop atTop :=
  (tendsto_pow_atTop (show 2 ≠ 0 by decide)).const_mul_atTop (by positivity)

private theorem centeredDGDeficit_relative_tendsto :
    Tendsto (fun σ : ℝ => centeredDGDeficit σ / (4 * Real.exp (-centeredDGExponent σ)))
      atTop (𝓝 1) := by
  let e (σ : ℝ) := Real.exp (-centeredDGExponent σ)
  have he : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp centeredDGExponent_tendsto
  have ho : (fun σ : ℝ => centeredDGDeficit σ - 4 * e σ) =O[atTop] (fun σ : ℝ => e σ ^ 2) := by
    unfold centeredDGDeficit e centeredDGExponent
    have hsq (σ : ℝ) : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2)) ^ 2 =
        Real.exp (-4 * Real.pi ^ 2 * σ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hneg (σ : ℝ) : -(2 * Real.pi ^ 2 * σ ^ 2) = -2 * Real.pi ^ 2 * σ ^ 2 := by ring
    simp_rw [hsq, hneg]
    exact discreteGaussian_deficit_asymptotic
  have hsmall : (fun σ : ℝ => e σ ^ 2) =o[atTop] (fun σ => 4 * e σ) := by
    refine (isLittleO_iff_tendsto (fun σ h => absurd h (mul_pos (by norm_num) (Real.exp_pos _)).ne')).mpr ?_
    have hscale := he.div_const (4 : ℝ)
    rw [zero_div] at hscale
    exact hscale.congr fun σ => by
      have he₀ : e σ ≠ 0 := (Real.exp_pos _).ne'
      field_simp [he₀] <;> ring
  have ht := (ho.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add ht
  rw [add_zero] at hh
  exact hh.congr fun σ => by
    have he₀ : e σ ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he₀] <;> ring

private theorem centeredDGDeficit_log_tendsto :
    Tendsto (fun σ : ℝ => Real.log (4 / centeredDGDeficit σ) / centeredDGExponent σ)
      atTop (𝓝 1) := by
  let R (σ : ℝ) := centeredDGDeficit σ / (4 * Real.exp (-centeredDGExponent σ))
  have hR : Tendsto R atTop (𝓝 1) := centeredDGDeficit_relative_tendsto
  have hlog : Tendsto (fun σ : ℝ => Real.log (R σ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hR
  have hinv : Tendsto (fun σ : ℝ => (centeredDGExponent σ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp centeredDGExponent_tendsto
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.mul hinv)
  rw [zero_mul, sub_zero] at hs
  refine hs.congr' ?_
  have hRpos : ∀ᶠ σ in atTop, 0 < R σ := hR.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hRpos, eventually_gt_atTop (0 : ℝ)] with σ hRσ hσ
  have hE : 0 < centeredDGExponent σ := by unfold centeredDGExponent; positivity
  have hexp : Real.exp (centeredDGExponent σ) * (4 * Real.exp (-centeredDGExponent σ)) = 4 := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrewrite : 4 / centeredDGDeficit σ = Real.exp (centeredDGExponent σ) / R σ := by
    dsimp only [R]
    rw [div_div_eq_mul_div, hexp]
  rw [hrewrite, Real.log_div (Real.exp_pos _).ne' hRσ.ne', Real.log_exp, sub_div,
    div_self hE.ne', div_eq_mul_inv]

/-- Logarithmic form of the entropy-parameterized order-one deficit asymptotic.
The argument of the deficit is the actual centered discrete Gaussian law. -/
theorem centeredDG_deficit_entropy_scale :
    Tendsto (fun σ : ℝ => if hσ : 0 < σ then
      let P := centeredDG σ hσ
      Real.log (4 / ((1 / 2) * Real.log 2 - ((P.conv P).entropy - P.entropy))) /
        (Real.pi * Real.exp (2 * P.entropy - 1))
      else 1) atTop (𝓝 1) := by
  let E (σ : ℝ) := if hσ : 0 < σ then
    (centeredDG σ hσ).entropy - (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) else 0
  have hE : Tendsto E atTop (𝓝 0) := centeredDG_entropy_asymptotic
  have hExp : Tendsto (fun σ => Real.exp (2 * E σ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun σ => 2 * E σ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE.const_mul 2
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp ht
  have hh := centeredDGDeficit_log_tendsto.div hExp one_ne_zero
  rw [div_self one_ne_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  simp only [dif_pos hσ, centeredDGDeficit]
  rw [(discreteGaussian_centered_exact hσ).1]
  have ha : 0 < 2 * Real.pi * Real.exp 1 * σ ^ 2 := by positivity
  have heq : centeredDGExponent σ * Real.exp (2 * E σ) =
      Real.pi * Real.exp (2 * (centeredDG σ hσ).entropy - 1) := by
    have hexp : 2 * E σ = 2 * (centeredDG σ hσ).entropy - 1 +
        Real.log (Real.exp 1 / (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
      simp only [E, dif_pos hσ]
      rw [Real.log_div (Real.exp_pos _).ne' ha.ne', Real.log_exp]
      ring
    rw [hexp, Real.exp_add, Real.exp_log (div_pos (Real.exp_pos _) ha)]
    unfold centeredDGExponent
    field_simp [(Real.exp_pos (1 : ℝ)).ne', hσ.ne', Real.pi_ne_zero] <;> ring
  change Real.log (4 / centeredDGDeficit σ) / centeredDGExponent σ /
    Real.exp (2 * E σ) = _
  rw [div_div, heq]
  rfl

/-- The order-one deficit in its exponential entropy-scale form. -/
theorem centeredDG_deficit_entropy_asymptotic :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (σ : ℝ) (hσ : 0 < σ),
        let P := centeredDG σ hσ
        (1 / 2) * Real.log 2 - ((P.conv P).entropy - P.entropy) =
          4 * Real.exp (-(Real.pi * Real.exp (2 * P.entropy - 1) * (1 + err σ))) := by
  let ratio (σ : ℝ) := if hσ : 0 < σ then
    let P := centeredDG σ hσ
    Real.log (4 / ((1 / 2) * Real.log 2 - ((P.conv P).entropy - P.entropy))) /
      (Real.pi * Real.exp (2 * P.entropy - 1))
    else 1
  have hratio : Tendsto ratio atTop (𝓝 1) := centeredDG_deficit_entropy_scale
  refine ⟨fun σ => ratio σ - 1, ?_, ?_⟩
  · simpa only [sub_self] using hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · intro σ hσ
    let P := centeredDG σ hσ
    let deficit := (1 / 2) * Real.log 2 - ((P.conv P).entropy - P.entropy)
    let scale := Real.pi * Real.exp (2 * P.entropy - 1)
    change deficit = 4 * Real.exp (-(scale * (1 + (ratio σ - 1))))
    have hdeficit : 0 < deficit := by
      unfold deficit P
      rw [(discreteGaussian_centered_exact hσ).1]
      exact sub_pos.mpr (discreteGaussian_centered_exact hσ).2
    have hscale : scale ≠ 0 := by dsimp [scale]; positivity
    have hratioσ : ratio σ = Real.log (4 / deficit) / scale := by
      simp only [ratio, dite_eq_left hσ]
      rfl
    rw [hratioσ, add_comm (1 : ℝ), sub_add_cancel, mul_div_cancel₀ _ hscale,
      Real.exp_neg, Real.exp_log (div_pos (by norm_num) hdeficit)]
    field_simp [hdeficit.ne']

run_cmd do
  for result in #[``centeredDG_entropy_asymptotic, ``centeredDG_deficit_entropy_scale,
      ``centeredDG_deficit_entropy_asymptotic] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
