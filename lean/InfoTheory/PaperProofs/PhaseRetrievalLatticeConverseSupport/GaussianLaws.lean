import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.BetaTail
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianConcentration
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Core Gaussian distribution laws:
    1. Standard real Gaussian vector density and orthogonal invariance.
    2. Chi-square law of squared standard normal (`Z² ~ Gamma(1/2, 1/2)`).
    3. Gamma convolution + Beta ratio law (`(X + Y, X / (X + Y)) ~ Gamma(a+b, r) × Beta(a, b)`).
    4. Squared Euclidean norm of `N(0, I_n)` is `χ²_n = Gamma(n/2, 1/2)`.
    5. Projection ratio `‖P₀ g‖² / ‖g‖² ~ Beta(k/2, (m-1-k)/2)` for deterministic rank-`k` projector `P₀`. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-- 1D chi-square(1) law: if `Z ~ N(0, 1)`, then `Z² ~ Gamma(1/2, 1/2)`. -/
theorem map_sq_gaussianReal_zero_one :
    Measure.map (fun t : ℝ => t ^ 2) (gaussianReal 0 1) = gammaMeasure (1 / 2) (1 / 2) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs.preimage (by fun_prop)), gammaMeasure, withDensity_apply _ hs]
  -- Split the preimage into (0, ∞) and (-∞, 0) (0 has volume 0)
  have hzero_vol : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  have hsplit : (∫⁻ t in (fun t : ℝ => t ^ 2) ⁻¹' s, gaussianPDF 0 1 t) =
      (∫⁻ t in (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0, gaussianPDF 0 1 t) +
      (∫⁻ t in (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Iio 0, gaussianPDF 0 1 t) := by
    have hdisj : Disjoint ((fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0)
        ((fun t : ℝ => t ^ 2) ⁻¹' s ∩ Iio 0) :=
      Disjoint.mono inter_subset_right inter_subset_right (by
        rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩; exact lt_asymm (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2))
    rw [← lintegral_union ((hs.preimage (by fun_prop)).inter measurableSet_Iio) hdisj]
    refine Measure.restrict_congr_set ?_ |> fun h => by rw [h]
    have hae : ((Ioi (0 : ℝ) ∪ Iio 0 : Set ℝ) =ᵐ[volume] Set.univ) := by
      rw [ae_eq_univ]
      have hcompl : (Ioi (0 : ℝ) ∪ Iio 0)ᶜ = {0} := by
        ext x; simp [ne_iff_lt_or_gt]
      rw [hcompl]; exact hzero_vol
    filter_upwards [hae] with x hx
    simp only [mem_inter_iff, mem_union, mem_preimage, mem_Ioi, mem_Iio]
    have hx' : 0 < x ∨ x < 0 := lt_or_gt_of_ne (Ne.symm (by simpa using hx))
    tauto
  -- Symmetry t ↦ -t shows the two halves are equal
  have hsym : (∫⁻ t in (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Iio 0, gaussianPDF 0 1 t) =
      (∫⁻ t in (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0, gaussianPDF 0 1 t) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' ((fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0) =
        (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Iio 0 := by
      ext t; simp
    have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (gaussianPDF 0 1) ((fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0)
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setLIntegral_congr_fun ((hs.preimage (by fun_prop)).inter measurableSet_Iio) fun t _ => ?_
    simp [gaussianPDF, gaussianPDFReal]
  rw [hsplit, hsym, ← two_mul]
  -- Change of variables u = t^2 on Ioi 0: f(u) = √u maps (s ∩ Ioi 0) bijectively onto (sq ⁻¹' s ∩ Ioi 0)
  have himg : Real.sqrt '' (s ∩ Ioi 0) = (fun t : ℝ => t ^ 2) ⁻¹' s ∩ Ioi 0 := by
    ext t
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hus, hu0⟩, rfl⟩
      exact ⟨by rwa [Real.sq_sqrt hu0.le], Real.sqrt_pos.mpr hu0⟩
    · rintro ⟨ht, ht0⟩
      exact ⟨t ^ 2, ⟨ht, sq_pos_of_pos ht0⟩, Real.sqrt_sq ht0.le⟩
  have hderiv : ∀ u ∈ s ∩ Ioi 0, HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt u)) (s ∩ Ioi 0) u :=
    fun u hu => (Real.hasDerivAt_sqrt hu.2.ne').hasDerivWithinAt
  have hinj : InjOn Real.sqrt (s ∩ Ioi 0) :=
    fun u₁ hu₁ u₂ hu₂ h => Real.sqrt_inj hu₁.2.le hu₂.2.le |>.mp h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi) hderiv hinj,
    ← lintegral_const_mul _ (by fun_prop)]
  -- Also RHS restricts to s ∩ Ioi 0 since gammaPDF = 0 on Iio 0 and {0} has volume 0
  have hrhs : (∫⁻ u in s, gammaPDF (1 / 2) (1 / 2) u) =
      ∫⁻ u in s ∩ Ioi 0, gammaPDF (1 / 2) (1 / 2) u := by
    have hpart : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
      ext u; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
      rcases lt_or_ge 0 u with h | h <;> tauto
    have hdisj : Disjoint (s ∩ Ioi 0) (s ∩ Iic 0) :=
      Disjoint.mono inter_subset_right inter_subset_right (by
        rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩; linarith [Set.mem_Ioi.mp h1, Set.mem_Iic.mp h2])
    conv_lhs => rw [hpart]
    rw [lintegral_union (hs.inter measurableSet_Iic) hdisj]
    have h0 : ∫⁻ u in s ∩ Iic 0, gammaPDF (1 / 2) (1 / 2) u = 0 := by
      have hle : (∫⁻ u in s ∩ Iic 0, gammaPDF (1 / 2) (1 / 2) u) ≤
          ∫⁻ u in Iic 0, gammaPDF (1 / 2) (1 / 2) u := lintegral_mono_set inter_subset_right
      have hzero : ∫⁻ u in Iic 0, gammaPDF (1 / 2) (1 / 2) u = 0 := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
          setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
          lintegral_zero]
      exact le_antisymm (hle.trans_eq hzero) zero_le
    rw [h0, add_zero]
  rw [hrhs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun u hu => ?_
  have hu0 : 0 < u := hu.2
  rw [gammaPDF_of_nonneg hu0.le, gaussianPDF,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, Real.sq_sqrt hu0.le,
    one_div (2 * Real.sqrt u),
    abs_of_pos (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hu0))),
    Real.Gamma_one_half_eq]
  rw [Real.sqrt_mul zero_le_two, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  field_simp [hsq2.ne', hsqpi.ne', hsqu.ne']

/-- Helper: `stdRealGaussianVec n` has explicit density `(2π)^{-n/2} exp(-‖x‖²/2)` w.r.t. `volume`. -/
theorem stdRealGaussianVec_eq_withDensity (n : ℕ) :
    stdRealGaussianVec n = volume.withDensity (fun x : Fin n → ℝ =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-(realEnergy x / 2)))) := by
  induction n with
  | zero =>
    ext s _
    have hpi : stdRealGaussianVec 0 = volume := by
      unfold stdRealGaussianVec
      change Measure.pi (fun _ : Fin 0 => gaussianReal 0 1) = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
      congr 1; funext i; exact Fin.elim0 i
    rw [hpi]
    simp [realEnergy]
  | succ k ih =>
    -- Compare via `piFinSuccAbove 0`
    have hmp_g := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    have hmp_v := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    ext s hs
    have h1 : stdRealGaussianVec (k + 1) s =
        ((gaussianReal 0 1).prod (stdRealGaussianVec k)) (e '' s) := by
      unfold stdRealGaussianVec
      have := hmp_g.measure_preimage_emb e.measurableEmbedding (e '' s)
      rw [Set.preimage_image_eq s e.injective] at this
      exact this
    let g1 : ℝ → ℝ≥0∞ := gaussianPDF 0 1
    let g2 : (Fin k → ℝ) → ℝ≥0∞ := fun y =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-((k : ℝ) / 2)) * Real.exp (-(realEnergy y / 2)))
    have hg1 : Measurable g1 := measurable_gaussianPDF 0 1
    have hg2 : Measurable g2 := by
      unfold g2 realEnergy
      refine Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp ?_))
      exact ((Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).pow_const 2).div_const 2).neg
    have hprod_wd :
        ((gaussianReal 0 1).prod (stdRealGaussianVec k)) =
          ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))).withDensity
            (fun p : ℝ × (Fin k → ℝ) => g1 p.1 * g2 p.2) := by
      refine Measure.prod_eq (μ := gaussianReal 0 1) (ν := stdRealGaussianVec k) fun s t hs ht => ?_
      have hmeas_p : Measurable (fun p : ℝ × (Fin k → ℝ) => g1 p.1 * g2 p.2) :=
        (hg1.comp measurable_fst).mul (hg2.comp measurable_snd)
      rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
        lintegral_prod _ hmeas_p.aemeasurable]
      have hinner : ∀ x : ℝ, (∫⁻ y in t, g1 x * g2 y) = g1 x * ∫⁻ y in t, g2 y :=
        fun x => lintegral_const_mul (g1 x) hg2
      simp_rw [hinner]
      rw [lintegral_mul_const _ hg1, gaussianReal_of_var_ne_zero 0 one_ne_zero, ih,
        withDensity_apply _ hs, withDensity_apply _ ht]
    rw [h1, hprod_wd,
      withDensity_apply _ (e.measurableEmbedding.measurableSet_image.mpr hs),
      withDensity_apply _ hs]
    have h2 := hmp_v.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin k → ℝ) =>
        gaussianPDF 0 1 p.1 * ENNReal.ofReal ((2 * Real.pi) ^ (-((k : ℝ) / 2)) *
          Real.exp (-(realEnergy p.2 / 2))))
      (e '' s)
    rw [Set.preimage_image_eq s e.injective] at h2
    have hvol_prod : ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) =
        (volume : Measure ℝ).prod (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) := rfl
    rw [hvol_prod, ← h2]
    refine setLIntegral_congr_fun hs fun x _ => ?_
    simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    have henergy : realEnergy x = (x 0) ^ 2 + realEnergy (Fin.tail x) := by
      unfold realEnergy; rw [Fin.sum_univ_succ]; rfl
    rw [henergy]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hpow : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (-((k : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_add h2pi]
      congr 1; push_cast; ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2) *
          ((2 * Real.pi) ^ (-((k : ℝ) / 2)) * Real.exp (-(realEnergy (Fin.tail x) / 2)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (-((k : ℝ) / 2))) *
            (Real.exp (-(x 0) ^ 2 / 2) * Real.exp (-(realEnergy (Fin.tail x) / 2))) := by ring
      _ = (2 * Real.pi) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) *
            Real.exp (-(((x 0) ^ 2 + realEnergy (Fin.tail x)) / 2)) := by
            rw [hpow, ← Real.exp_add]; congr 2; ring

/-- Orthogonal invariance of `stdRealGaussianVec n`: if `Oᵀ * O = 1`, then
    `O *ᵥ X` has the same distribution as `X ~ N(0, I_n)`. -/
theorem stdRealGaussianVec_map_orthogonal {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ)
    (hO : Oᵀ * O = 1) :
    Measure.map (fun x => O *ᵥ x) (stdRealGaussianVec n) = stdRealGaussianVec n := by
  have hdet_sq : O.det ^ 2 = 1 := by
    calc O.det ^ 2 = Oᵀ.det * O.det := by rw [sq, det_transpose]
      _ = (Oᵀ * O).det := (det_mul _ _).symm
      _ = 1 := by rw [hO, det_one]
  have habs_det : |O.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq, Real.sqrt_one]
  have hdet_ne : LinearMap.det (Matrix.toLin' O) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h0; rw [h0, zero_pow two_ne_zero] at hdet_sq; norm_num at hdet_sq
  have hmeas_O : Measurable (fun x : Fin n → ℝ => O *ᵥ x) :=
    (Matrix.toLin' O).continuous_of_finiteDimensional.measurable
  have hvol_mp : MeasurePreserving (fun x => O *ᵥ x) volume volume := by
    refine ⟨hmeas_O, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas_O hs]
    change volume ((Matrix.toLin' O) ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearMap volume hdet_ne s, LinearMap.det_toLin', abs_inv,
      habs_det, inv_one, ENNReal.ofReal_one, one_mul]
  have henergy : ∀ x : Fin n → ℝ, realEnergy (O *ᵥ x) = realEnergy x := by
    intro x
    have hdot : ∀ u : Fin n → ℝ, realEnergy u = dotProduct u u := fun u => by
      unfold realEnergy dotProduct; congr 1; ext i; ring
    calc
      realEnergy (O *ᵥ x) = dotProduct (O *ᵥ x) (O *ᵥ x) := hdot _
      _ = dotProduct (x ᵥ* Oᵀ) (O *ᵥ x) := by rw [vecMul_transpose]
      _ = dotProduct x (Oᵀ *ᵥ (O *ᵥ x)) := by rw [← dotProduct_mulVec]
      _ = dotProduct x ((Oᵀ * O) *ᵥ x) := by rw [mulVec_mulVec]
      _ = dotProduct x x := by rw [hO, one_mulVec]
      _ = realEnergy x := (hdot x).symm
  rw [stdRealGaussianVec_eq_withDensity n]
  ext s hs
  rw [Measure.map_apply hmeas_O hs,
    withDensity_apply _ (hs.preimage hmeas_O),
    withDensity_apply _ hs]
  have hcomp := hvol_mp.setLIntegral_comp_preimage_emb
    ((Matrix.toLin' O).equivOfDetNeZero hdet_ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y : Fin n → ℝ => ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      Real.exp (-(realEnergy y / 2)))) s
  rw [← hcomp]
  refine setLIntegral_congr_fun (hs.preimage hmeas_O) fun x _ => ?_
  change ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-(realEnergy x / 2))) =
    ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-(realEnergy (O *ᵥ x) / 2)))
  rw [henergy x]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
