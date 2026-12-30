import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMoments
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Gibbs

/-! Gaussian squared-error information bounds for arbitrary joint laws. -/

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open InfoTheory.PaperProofs.CascadeRateDistortion
open InfoTheory.PaperProofs.GaussianDhtAffineBridge (integral_log_le_klDiv_add_log)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem gaussianDensity_pos {n : ℕ} {s : ℝ} (hs : 0 < s) (x : E n) :
    0 < gaussianBlockDensity s x := by
  unfold gaussianBlockDensity
  positivity

private theorem gaussian_density_ratio {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (c : E n) :
    let f := fun x : E n => gaussianBlockDensity t (x - c) / gaussianBlockDensity s x
    Integrable f (gaussianBlock n s) ∧ (∫ x, f x ∂gaussianBlock n s) = 1 := by
  intro f
  let p := gaussianBlockDensity (E := E n) s
  let q := fun x : E n => gaussianBlockDensity t (x - c)
  have hp : Measurable p := (continuous_gaussianBlockDensity s).measurable
  have hq : Measurable q :=
    (continuous_gaussianBlockDensity t).measurable.comp (measurable_id.sub_const c)
  have hpPos : ∀ x, 0 < p x := gaussianDensity_pos hs
  have hqNonneg : ∀ x, 0 ≤ q x := fun x => (gaussianDensity_pos ht (x - c)).le
  letI : IsProbabilityMeasure ((volume : Measure (E n)).withDensity fun x => ENNReal.ofReal (q x)) :=
    cascade_isotropic_reference_prob ht c
  have hqInt : Integrable q volume := by
    simpa using (cascade_integrable_density_mul volume q hq hqNonneg).mp
      (integrable_const (1 : ℝ))
  have hqOne : (∫ x, q x ∂volume) = 1 := by
    simpa using (cascade_integral_density_mul volume q hq hqNonneg (fun _ => (1 : ℝ))).symm
  have hCancel : (fun x => p x * f x) = q := by
    funext x
    change p x * (q x / p x) = q x
    field_simp [(hpPos x).ne']
  rw [gaussianBlock_eq_density n hs]
  change Integrable f (volume.withDensity fun x => ENNReal.ofReal (p x)) ∧
    (∫ x, f x ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) = 1
  rw [cascade_integrable_density_mul volume p hp (fun x => (hpPos x).le),
    cascade_integral_density_mul volume p hp (fun x => (hpPos x).le), hCancel]
  exact ⟨hqInt, hqOne⟩

/-- Every positive reference variance gives an information lower bound. -/
theorem gaussian_information_ge_reference {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (P : Measure (Y × E n)) [IsProbabilityMeasure P] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hSource : P.snd = gaussianBlock n s)
    (f : Y → E n) (hf : Measurable f)
    (hError : Integrable (fun z => ‖z.2 - f z.1‖ ^ 2) P)
    (hFinite : klDiv P (P.fst.prod P.snd) ≠ ∞) :
    (n : ℝ) / 2 * Real.log (s / t) + (n : ℝ) / 2 -
      (∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P) / (2 * t) ≤ (klDiv P (P.fst.prod P.snd)).toReal := by
  let g : Y × E n → ℝ := fun z =>
    gaussianBlockDensity t (z.2 - f z.1) / gaussianBlockDensity s z.2
  have hg : Measurable g :=
    ((continuous_gaussianBlockDensity t).measurable.comp
      (measurable_snd.sub (hf.comp measurable_fst))).div
      ((continuous_gaussianBlockDensity s).measurable.comp measurable_snd)
  have hgPos (z : Y × E n) : 0 < g z :=
    div_pos (gaussianDensity_pos ht _) (gaussianDensity_pos hs _)
  have hSlice (y : Y) : Integrable (fun x => g (y, x)) P.snd ∧
      (∫ x, g (y, x) ∂P.snd) = 1 := by
    rw [hSource]
    exact gaussian_density_ratio hs ht (f y)
  have hgInt : Integrable g (P.fst.prod P.snd) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun y => (hSlice y).1, ?_⟩
    have hOne : (fun y => ∫ x, ‖g (y, x)‖ ∂P.snd) = fun _ => (1 : ℝ) := by
      funext y
      have hAbs : (fun x => ‖g (y, x)‖) = fun x => g (y, x) := by
        funext x
        exact Real.norm_of_nonneg (hgPos (y, x)).le
      rw [hAbs]
      exact (hSlice y).2
    rw [hOne]
    exact integrable_const 1
  have hgOne : (∫ z, g z ∂P.fst.prod P.snd) = 1 := by
    rw [integral_prod g hgInt]
    simp only [(hSlice _).2, integral_const, probReal_univ, one_smul]
  have hSourceMoment : Integrable (fun z : Y × E n => ‖z.2‖ ^ 2) P := by
    have hMeas : Measurable (fun x : E n => ‖x‖ ^ 2) := continuous_norm.measurable.pow_const 2
    apply (integrable_map_measure hMeas.aestronglyMeasurable measurable_snd.aemeasurable).mp
    change Integrable (fun x : E n => ‖x‖ ^ 2) P.snd
    rw [hSource]
    exact integrable_gaussianBlock_norm_sq n s
  have hSourceValue : (∫ z : Y × E n, ‖z.2‖ ^ 2 ∂P) = (n : ℝ) * s := by
    rw [← integral_map measurable_snd.aemeasurable
      (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
    change (∫ x, ‖x‖ ^ 2 ∂P.snd) = _
    rw [hSource, integral_gaussianBlock_norm_sq n hs.le]
  have hLog (z : Y × E n) : Real.log (g z) =
      ((n : ℝ) / 2 * Real.log (s / t) + ‖z.2‖ ^ 2 / (2 * s)) - ‖z.2 - f z.1‖ ^ 2 / (2 * t) := by
    have hBase : 2 * Real.pi ≠ 0 := by positivity
    change Real.log (gaussianBlockDensity t (z.2 - f z.1) / gaussianBlockDensity s z.2) = _
    rw [Real.log_div (gaussianDensity_pos ht _).ne' (gaussianDensity_pos hs _).ne',
      cascade_gaussian_density_log ht, cascade_gaussian_density_log hs,
      Real.log_div hs.ne' ht.ne', Real.log_mul hBase hs.ne', Real.log_mul hBase ht.ne']
    ring
  have hLogInt : Integrable (fun z => Real.log (g z)) P := by
    simp_rw [hLog]
    exact ((integrable_const _).add (hSourceMoment.div_const _)).sub (hError.div_const _)
  have h := (integral_log_le_klDiv_add_log hFinite hg (fun z => (hgPos z).le)
    hgInt (Filter.Eventually.of_forall hgPos) hLogInt).2
  simp only [hgOne, Real.log_one, add_zero] at h
  simp_rw [hLog] at h
  let c := (n : ℝ) / 2 * Real.log (s / t)
  have hV : Integrable (fun z : Y × E n => ‖z.2‖ ^ 2 / (2 * s)) P :=
    hSourceMoment.div_const _
  have hD : Integrable (fun z : Y × E n => ‖z.2 - f z.1‖ ^ 2 / (2 * t)) P :=
    hError.div_const _
  have hSum : Integrable (fun z : Y × E n => c + ‖z.2‖ ^ 2 / (2 * s)) P :=
    (integrable_const c).add hV
  change (∫ z, c + ‖z.2‖ ^ 2 / (2 * s) - ‖z.2 - f z.1‖ ^ 2 / (2 * t) ∂P) ≤ _ at h
  rw [integral_sub hSum hD, integral_add (integrable_const c) hV] at h
  simp only [integral_div, integral_const, probReal_univ, one_smul, hSourceValue] at h
  have hHalf : (n : ℝ) * s / (2 * s) = (n : ℝ) / 2 := by field_simp [hs.ne']
  simpa only [hHalf, c] using h

/-- Finite information rules out zero squared error for a nondegenerate Gaussian.
The usual Gaussian distortion bound then follows by choosing the reference
variance equal to the actual normalized distortion. -/
theorem gaussian_information_ge_distortion {n : ℕ} (hn : 0 < n) {Y : Type*}
    [MeasurableSpace Y] (P : Measure (Y × E n)) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) (hSource : P.snd = gaussianBlock n s) (f : Y → E n) (hf : Measurable f)
    (hError : Integrable (fun z => ‖z.2 - f z.1‖ ^ 2) P)
    (hFinite : klDiv P (P.fst.prod P.snd) ≠ ∞) :
    let d := (∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P) / (n : ℝ)
    0 < d ∧ (n : ℝ) / 2 * Real.log (s / d) ≤ (klDiv P (P.fst.prod P.snd)).toReal := by
  intro d
  let M := (klDiv P (P.fst.prod P.snd)).toReal
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hErr : 0 ≤ ∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 < d := by
    apply lt_of_le_of_ne (div_nonneg hErr hN.le)
    intro hZero
    have hErrZero : (∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P) = 0 :=
      (div_eq_zero_iff.mp hZero.symm).resolve_right hN.ne'
    let x := 2 * (M + 1) / (n : ℝ)
    let t := s / Real.exp x
    have ht : 0 < t := div_pos hs (Real.exp_pos x)
    have hRatio : s / t = Real.exp x := by
      dsimp only [t]
      field_simp [hs.ne', (Real.exp_pos x).ne']
    have h := gaussian_information_ge_reference P hs ht hSource f hf hError hFinite
    rw [hRatio, Real.log_exp, hErrZero, zero_div, sub_zero] at h
    have hScale : (n : ℝ) / 2 * x = M + 1 := by
      dsimp only [x]
      field_simp [hN.ne']
    rw [hScale] at h
    change M + 1 + (n : ℝ) / 2 ≤ M at h
    linarith
  refine ⟨hd, ?_⟩
  have h := gaussian_information_ge_reference P hs hd hSource f hf hError hFinite
  have hScale : (∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P) / (2 * d) = (n : ℝ) / 2 := by
    have hEq : (n : ℝ) * d = ∫ z, ‖z.2 - f z.1‖ ^ 2 ∂P := by
      dsimp only [d]
      field_simp [hN.ne']
    rw [← hEq]
    field_simp [hd.ne']
  simpa only [hScale, add_sub_cancel_right] using h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
