import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Extremizers
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.ScaleMixture

/-! # Non-commuting relative-entropy collapse (Theorem 1) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- `log v + (1 + m²)/v - 1 ≥ 0`, in the normalization used below. -/
theorem log_add_inv_ge {v : ℝ} (hv : 0 < v) (m : ℝ) :
    1 / 2 ≤ 1 / 2 * log v + (1 + m ^ 2) / (2 * v) := by
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at h1
  have h2 : (1 + m ^ 2) / (2 * v) = 1 / 2 * (v⁻¹ + m ^ 2 * v⁻¹) := by field_simp
  have h3 : 0 ≤ m ^ 2 * v⁻¹ := by positivity
  rw [h2]
  linarith

/-- Among nondegenerate real Gaussians, the standard one minimizes the relative entropy of a
law with mean zero and second moment one. -/
theorem klDiv_stdGaussian_le_gaussianReal {Y : Measure ℝ} (h : IsAdm Y) (hm : ∫ y, y ∂Y = 0)
    (hv : ∫ y, y ^ 2 ∂Y = 1) (m : ℝ) {v : NNReal} (hv0 : v ≠ 0) :
    klDiv Y (stdGaussian ℝ) ≤ klDiv Y (gaussianReal m v) := by
  have := h.prob
  by_cases htop : klDiv Y (gaussianReal m v) = ∞
  · rw [htop]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv0
  have hsq : Integrable (fun y : ℝ => y ^ 2) Y := by simpa using h.sq
  have hid : Integrable (fun y : ℝ => y) Y := by
    refine (hsq.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, norm_eq_abs]
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, abs_nonneg y]
  have hG : gaussianReal m v = volume.withDensity (gaussianPDF m v) := gaussianReal_of_var_ne_zero m hv0
  have hsp := (llr_withDensity_split h.ac (F := gaussianPDF m v) (measurable_gaussianPDF m v)
    (by rw [lintegral_gaussianPDF_eq_one m hv0]; exact ENNReal.one_ne_top)
    (ae_of_all _ fun x => (gaussianPDF_pos m hv0 x).ne')).2
  rw [← hG] at hsp
  have hlog : ∀ y, log (gaussianPDF m v y).toReal =
      -(1 / 2) * log (2 * π * v) - (y - m) ^ 2 / (2 * v) := fun y => by
    rw [toReal_gaussianPDF, gaussianPDFReal, log_mul (by positivity) (exp_pos _).ne', log_inv,
      log_sqrt (by positivity), log_exp]
    ring
  have hq : Integrable (fun y : ℝ => (y - m) ^ 2 / (2 * v)) Y := by
    have : (fun y : ℝ => (y - m) ^ 2 / (2 * v)) =
        fun y => (y ^ 2 - 2 * m * y + m ^ 2) / (2 * v) := by ext y; ring
    rw [this]
    exact ((hsq.sub (hid.const_mul _)).add (integrable_const _)).div_const _
  have hqi : ∫ y, (y - m) ^ 2 / (2 * v) ∂Y = (1 + m ^ 2) / (2 * v) := by
    have : (fun y : ℝ => (y - m) ^ 2 / (2 * v)) =
        fun y => (y ^ 2 - 2 * m * y + m ^ 2) / (2 * v) := by ext y; ring
    have a1 : ∫ y, (y ^ 2 - 2 * m * y) ∂Y = ∫ y, y ^ 2 ∂Y - ∫ y, 2 * m * y ∂Y :=
      integral_sub hsq (hid.const_mul (2 * m))
    have a2 : ∫ y, (y ^ 2 - 2 * m * y + m ^ 2) ∂Y =
        ∫ y, (y ^ 2 - 2 * m * y) ∂Y + ∫ _y, m ^ 2 ∂Y :=
      integral_add (hsq.sub (hid.const_mul (2 * m))) (integrable_const _)
    rw [this, integral_div, a2, a1, integral_const_mul, hm, hv]
    simp
  have e1 : (klDiv Y (gaussianReal m v)).toReal =
      -dEnt Y + 1 / 2 * log (2 * π * v) + (1 + m ^ 2) / (2 * v) := by
    rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])]
    have : llr Y (gaussianReal m v) =ᵐ[Y] fun y =>
        llr Y volume y - (-(1 / 2) * log (2 * π * v) - (y - m) ^ 2 / (2 * v)) := by
      filter_upwards [hsp] with y hy
      rw [hy, hlog]; ring
    have a1 : ∫ y, (-(1 / 2) * log (2 * π * v) - (y - m) ^ 2 / (2 * v)) ∂Y =
        ∫ _y, -(1 / 2) * log (2 * π * v) ∂Y - ∫ y, (y - m) ^ 2 / (2 * v) ∂Y :=
      integral_sub (integrable_const _) hq
    have a2 : ∫ y, (llr Y volume y -
          (-(1 / 2) * log (2 * π * v) - (y - m) ^ 2 / (2 * v))) ∂Y =
        ∫ y, llr Y volume y ∂Y - ∫ y, (-(1 / 2) * log (2 * π * v) - (y - m) ^ 2 / (2 * v)) ∂Y :=
      integral_sub h.ent ((integrable_const _).sub hq)
    rw [integral_congr_ae this, a2, a1, hqi, dEnt]
    simp
    ring
  have e2 := h.dEnt_eq
  have hg : log (gaussNorm ℝ) = 1 / 2 * log (2 * π) := by
    rw [Datum.log_gaussNorm]; simp
  have hs2 : ∫ x : ℝ, ‖x‖ ^ 2 ∂Y = 1 := by simpa using hv
  rw [hg, hs2] at e2
  rw [← ENNReal.toReal_le_toReal h.kl_ne_top htop, e1]
  have e3 : log (2 * π * v) = log (2 * π) + log v := log_mul (by positivity) hv'.ne'
  have e4 := log_add_inv_ge hv' m
  rw [e3]
  linarith

section Functional
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A unit vector gives a coisometric functional. -/
theorem coisometry_inner {e : V} (he : ‖e‖ = 1) :
    (innerSL ℝ e : V →L[ℝ] ℝ) ∘L (ContinuousLinearMap.adjoint (innerSL ℝ e : V →L[ℝ] ℝ)) =
      ContinuousLinearMap.id ℝ ℝ := by
  ext
  have h : ContinuousLinearMap.adjoint (innerSL ℝ e : V →L[ℝ] ℝ) 1 = e := by
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [h, innerSL_apply_apply, real_inner_self_eq_norm_sq, he, one_pow]

end Functional

/-- Scalar lower bound for the one-dimensional mixture. -/
theorem gkl_twoScale_real_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (1 - 3 * ε / 2) * log (1 / ε) - binEntropy ε ≤ gkl (twoScale ℝ ε) := by
  rw [gkl_twoScale h0 h1]
  have a := twoScale_neg_mean_log_gt h0 h1
  have b := labelInfo_le_binEntropy (scaleGauss ℝ ε) (scaleGauss ℝ (broadScale ε)) h0
    (by linarith)
  simp only [Module.finrank_self, Nat.cast_one, one_mul]
  linarith

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

/-- Along a unit vector of `U`, every admissible extremizer is a nondegenerate Gaussian. -/
theorem IsGeom.extremizer_marginal_gaussian (hV : ValdimarssonCharacterization ι V H)
    (hG : D.IsGeom) {e : V} (he : e ∈ D.dep) (he0 : e ≠ 0) {ν : Measure V}
    (hν : ν ∈ D.extremizers) :
    ∃ (m : ℝ) (v : NNReal), v ≠ 0 ∧ ν.map (fun x => ⟪e, x⟫) = gaussianReal m v :=
  (hG.blockForm hV hν).gauss.map_inner he he0

theorem exists_unit_mem {K : Submodule ℝ V} (h : K ≠ ⊥) : ∃ e ∈ K, ‖e‖ = 1 := by
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨e, he⟩ := exists_norm_eq K zero_le_one
  exact ⟨e, e.2, he⟩

theorem ne_zero_of_norm_one {e : V} (he : ‖e‖ = 1) : e ≠ 0 := by
  rintro rfl; simp at he

/-- **Theorem 1, lower bound.** If `U ≠ 0`, the two-scale mixture is far from every extremizer
in relative entropy. -/
theorem IsGeom.klE_twoScale_ge (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ENNReal.ofReal ((1 - 3 * ε / 2) * log (1 / ε) - binEntropy ε) ≤ D.klE (twoScale V ε) := by
  obtain ⟨e, he, hn⟩ := exists_unit_mem hU
  have hY : (twoScale V ε).map (fun x => ⟪e, x⟫) = twoScale ℝ ε :=
    twoScale_map h0 h1 (innerSL ℝ e) (coisometry_inner hn)
  refine le_iInf₂ fun ν hν => ?_
  obtain ⟨m, v, hv0, hν'⟩ := hG.extremizer_marginal_gaussian hV he (ne_zero_of_norm_one hn) hν
  have := twoScale_prob (V := V) h0 h1
  have := hν.1.prob
  have ha := isAdm_twoScale (V := ℝ) h0 h1
  calc ENNReal.ofReal ((1 - 3 * ε / 2) * log (1 / ε) - binEntropy ε)
      ≤ ENNReal.ofReal (gkl (twoScale ℝ ε)) := ENNReal.ofReal_le_ofReal (gkl_twoScale_real_ge h0 h1)
    _ = klDiv (twoScale ℝ ε) (stdGaussian ℝ) := ENNReal.ofReal_toReal ha.kl_ne_top
    _ ≤ klDiv (twoScale ℝ ε) (gaussianReal m v) := by
        refine klDiv_stdGaussian_le_gaussianReal ha (integral_twoScale_id h0 h1) ?_ m hv0
        have := integral_twoScale_inner (V := ℝ) h0 h1 1 1
        simpa [sq] using this
    _ = klDiv ((twoScale V ε).map (fun x => ⟪e, x⟫)) (ν.map (fun x => ⟪e, x⟫)) := by
        rw [hY, hν']
    _ ≤ klDiv (twoScale V ε) ν := klDiv_map_le _ _ (by fun_prop)

/-- **Theorem 1 (geometric coordinates), exponent.** -/
theorem IsGeom.stabExp_kl_noncommuting (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) : D.stabExp D.klE = 0 := by
  have hC := (one_lt_sum_c hG.coisom hG.resolve (Or.inl hU)).le
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine stabExp_eq_zero one_pos (fun ε => twoScale V ε) ?_ ?_
    (hG.tendsto_deficit_twoScale hC) ?_
  · filter_upwards [hev] with ε hε using isAdm_twoScale hε.1 hε.2
  · filter_upwards [hev] with ε hε
    exact deficit_nonneg (isAdm_twoScale hε.1 hε.2) hG.BL_ne_top
  · filter_upwards [hev, twoScale_kl_lower_tendsto_atTop.eventually_ge_atTop 1] with ε hε h1
    exact (ENNReal.ofReal_le_ofReal h1).trans (hG.klE_twoScale_ge hV hU hε.1 hε.2)

/-- The relative entropy of the mixture to the extremizer set diverges. -/
theorem IsGeom.tendsto_klE_twoScale (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) :
    Tendsto (fun ε => D.klE (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ∞) := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp twoScale_kl_lower_tendsto_atTop) ?_
  filter_upwards [hev] with ε hε using hG.klE_twoScale_ge hV hU hε.1 hε.2

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
