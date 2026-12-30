import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Elementary estimates for the standard normal distribution function -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

lemma Phi_eq (x : ℝ) : Phi x = (gaussianReal 0 1).real (Iic x) := by
  rw [Phi, cdf_eq_real]

lemma Phi_mono : Monotone Phi := monotone_cdf _
lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := cdf_nonneg _ _
lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := cdf_le_one _ _

lemma pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    simp only [NNReal.coe_one]
    linarith [Real.pi_gt_d2]
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    simp only [NNReal.coe_one]
    have := sq_nonneg (x - 0)
    linarith
  exact mul_le_one₀ h1 (Real.exp_pos _).le h2

lemma Phi_sub {a b : ℝ} (hab : a ≤ b) :
    Phi b - Phi a = ∫ x in Ioc a b, gaussianPDFReal 0 1 x := by
  have hd : Disjoint (Iic a) (Ioc a b) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx (not_le.2 hx'.1)
  have : (gaussianReal 0 1).real (Iic b) =
      (gaussianReal 0 1).real (Iic a) + (gaussianReal 0 1).real (Ioc a b) := by
    rw [← measureReal_union hd measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab]
  rw [Phi_eq, Phi_eq, this, add_sub_cancel_left, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _

lemma Phi_sub_le_of_bound {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ x ∈ Ioc a b, gaussianPDFReal 0 1 x ≤ B) : Phi b - Phi a ≤ B * (b - a) := by
  rw [Phi_sub hab]
  calc _ ≤ ∫ _ in Ioc a b, B :=
        setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (by simp) measurableSet_Ioc hB
    _ = _ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

lemma Phi_sub_ge_of_bound {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ x ∈ Ioc a b, B ≤ gaussianPDFReal 0 1 x) : B * (b - a) ≤ Phi b - Phi a := by
  rw [Phi_sub hab]
  calc _ = ∫ _ in Ioc a b, B := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    _ ≤ _ := setIntegral_mono_on (by simp) (integrable_gaussianPDFReal _ _).integrableOn
          measurableSet_Ioc hB

lemma Phi_lipschitz {a b : ℝ} (hab : a ≤ b) : Phi b - Phi a ≤ b - a := by
  simpa using Phi_sub_le_of_bound hab fun x _ => pdf_le_one x

lemma pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

/-- Uniform local increase of the normal distribution function. -/
lemma Phi_increase (z : ℝ) : ∃ p > 0, p ≤ 1 ∧ ∀ d, 0 ≤ d →
    Phi z + p * min d 1 ≤ Phi (z + d) := by
  let p := gaussianPDFReal 0 1 (|z| + 1)
  refine ⟨p, gaussianPDFReal_pos _ _ _ one_ne_zero, pdf_le_one _, fun d hd => ?_⟩
  have hm : z ≤ z + min d 1 := by linarith [le_min hd zero_le_one]
  have h := Phi_sub_ge_of_bound (B := p) hm fun x hx => by
    simp only [p, pdf_eq]
    gcongr ?_ * Real.exp ?_
    have h1 : |x| ≤ |z| + 1 := by
      rw [abs_le]
      have := min_le_right d 1
      constructor
      · linarith [hx.1, neg_abs_le z]
      · linarith [hx.2, le_abs_self z]
    have h2 : x ^ 2 ≤ (|z| + 1) ^ 2 := by
      rw [← sq_abs x]; gcongr
    linarith
  have h2 : Phi (z + min d 1) ≤ Phi (z + d) := Phi_mono (by linarith [min_le_left d 1])
  have h3 : z + min d 1 - z = min d 1 := by ring
  rw [h3] at h
  linarith

lemma mul_pdf_le_one {u : ℝ} (hu : 0 ≤ u) : u * gaussianPDFReal 0 1 u ≤ 1 := by
  rw [pdf_eq]
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_d2]
  have h2 : u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
    have h3 : u ≤ Real.exp (u ^ 2 / 2) := by
      have := Real.add_one_le_exp (u ^ 2 / 2)
      nlinarith [sq_nonneg (u - 1)]
    have h4 : Real.exp (-u ^ 2 / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h3
  calc _ = (√(2 * Real.pi))⁻¹ * (u * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

lemma pdf_anti {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) :
    gaussianPDFReal 0 1 w ≤ gaussianPDFReal 0 1 u := by
  rw [pdf_eq, pdf_eq]
  gcongr ?_ * Real.exp ?_
  nlinarith

lemma pdf_neg (u : ℝ) : gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := by
  rw [pdf_eq, pdf_eq]; congr 3; ring

/-- Changing the scale from `p` to `q` moves the normal distribution function by at most
the relative change of scale. -/
lemma Phi_scale {p q y : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    |Phi (y * q) - Phi (y * p)| ≤ (q - p) / p := by
  rcases le_total 0 y with hy | hy
  · have hle : y * p ≤ y * q := mul_le_mul_of_nonneg_left hpq hy
    rw [abs_of_nonneg (sub_nonneg.2 (Phi_mono hle))]
    have h0 : 0 ≤ y * p := mul_nonneg hy hp.le
    have h := Phi_sub_le_of_bound (B := gaussianPDFReal 0 1 (y * p)) hle
      fun x hx => pdf_anti h0 hx.1.le
    refine h.trans ?_
    have h1 := mul_pdf_le_one h0
    have : gaussianPDFReal 0 1 (y * p) * (y * q - y * p) =
        (y * p * gaussianPDFReal 0 1 (y * p)) * ((q - p) / p) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (div_nonneg (by linarith) hp.le) h1
  · have hle : y * q ≤ y * p := mul_le_mul_of_nonpos_left hpq hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Phi_mono hle))]
    have h0 : 0 ≤ -(y * p) := by nlinarith
    have h := Phi_sub_le_of_bound (B := gaussianPDFReal 0 1 (-(y * p))) hle
      fun x hx => by
        rw [← pdf_neg x]
        exact pdf_anti h0 (by linarith [hx.2])
    refine h.trans ?_
    have h1 := mul_pdf_le_one h0
    have : gaussianPDFReal 0 1 (-(y * p)) * (y * p - y * q) =
        (-(y * p) * gaussianPDFReal 0 1 (-(y * p))) * ((q - p) / p) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_left (div_nonneg (by linarith) hp.le) h1

/-- Variance form of `Phi_scale`. -/
lemma Phi_variance {s t y w : ℝ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t) (hs2 : w ≤ s ^ 2)
    (ht2 : w ≤ t ^ 2) : |Phi (y / s) - Phi (y / t)| ≤ |s ^ 2 - t ^ 2| / w := by
  wlog hst : s ≤ t generalizing s t with H
  · rw [abs_sub_comm, abs_sub_comm (s ^ 2)]
    exact H ht hs ht2 hs2 (le_of_not_ge hst)
  have h := Phi_scale (y := y) (inv_pos.2 ht) (inv_anti₀ hs hst)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine h.trans ?_
  have e1 : (s⁻¹ - t⁻¹) / t⁻¹ = (t - s) * s / s ^ 2 := by field_simp
  rw [e1, abs_sub_comm, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ t ^ 2 - s ^ 2)]
  apply div_le_div₀ (by nlinarith) (by nlinarith) hw hs2

lemma continuous_Phi : Continuous Phi := by
  have : LipschitzWith 1 Phi := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Phi_mono h)), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 h)]
      exact Phi_lipschitz h
    · rw [abs_of_nonneg (sub_nonneg.2 (Phi_mono h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact Phi_lipschitz h
  exact this.continuous

lemma Phi_strictMono : StrictMono Phi := fun a b hab => by
  obtain ⟨p, hp, -, h⟩ := Phi_increase a
  have h1 := h (b - a) (by linarith)
  have h2 : 0 < p * min (b - a) 1 := mul_pos hp (lt_min (by linarith) one_pos)
  rw [add_sub_cancel] at h1
  linarith

lemma exists_Phi_eq {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : ∃ z, Phi z = e := by
  have hb : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
  have ht : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
  obtain ⟨a, ha⟩ := (hb.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hbb⟩ := (ht.eventually (lt_mem_nhds h1)).exists
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge continuous_Phi ⟨a, ha.le⟩ ⟨b, hbb.le⟩
  exact ⟨z, hz⟩

/-- The standard normal quantile. -/
noncomputable def quantile (e : ℝ) : ℝ := sInf {s | e ≤ Phi s}

lemma quantile_unique {e z : ℝ} (hz : Phi z = e) : quantile e = z := by
  have : {s | e ≤ Phi s} = Ici z := by
    ext s; rw [mem_setOf_eq, ← hz, Phi_strictMono.le_iff_le, mem_Ici]
  rw [quantile, this, csInf_Ici]

lemma Phi_quantile {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : Phi (quantile e) = e := by
  obtain ⟨z, hz⟩ := exists_Phi_eq h0 h1
  rw [quantile_unique hz, hz]

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h1 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]; simp
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h2 : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    conv_lhs => rw [← h1]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, measureReal_def]
    congr 2
    ext y; simp
  rw [Phi_eq, Phi_eq, h2]
  have h3 : (Ici x) = (Iio x)ᶜ := by simp
  rw [h3, probReal_compl_eq_one_sub measurableSet_Iio]
  congr 1
  rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
