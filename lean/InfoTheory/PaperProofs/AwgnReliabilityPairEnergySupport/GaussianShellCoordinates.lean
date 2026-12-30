import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Alignment and the axial–transverse halfspace condition for a Gaussian
cone shell. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- An orthogonal reflection sends a specified unit direction to the last
coordinate axis and preserves the standard Gaussian law. -/
theorem gaussian_standard_axis_alignment {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hv : ‖v‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      T v = EuclideanSpace.single (Fin.last n) (1 : ℝ) ∧
      MeasurePreserving T (stdGaussian _) (stdGaussian _) := by
  let w := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  let T := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hw : ‖w‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one (Fin.last n)
  exact ⟨T, Submodule.reflection_sub (hv.trans hw.symm),
    ⟨T.continuous.measurable, stdGaussian_map T⟩⟩

/-- The standard Gaussian density on Euclidean space depends only on the radius. -/
theorem gaussian_standard_euclidean_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun z => ENNReal.ofReal
        ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-‖z‖ ^ 2 / 2))) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let f (z : Fin n → ℝ) := ENNReal.ofReal (∏ i, InfoTheory.gaussianPdf1D 1 (z i))
  have hf : Measurable f := by unfold f InfoTheory.gaussianPdf1D; fun_prop
  rw [← map_pi_eq_stdGaussian]
  change (InfoTheory.awgnNoise n 1).map e = _
  rw [InfoTheory.Bridge.awgnNoise_eq_withDensity_gaussianPdf1D (by norm_num : (0 : ℝ) < 1)]
  change (volume.withDensity f).map e = _
  rw [InfoTheory.Bridge.map_withDensity_of_measurePreserving e (PiLp.volume_preserving_toLp _) hf]
  congr 1
  funext z
  apply congrArg ENNReal.ofReal
  change (∏ i : Fin n, InfoTheory.gaussianPdf1D 1 (z i)) = _
  have hSum : (∑ i : Fin n, -(z i) ^ 2 / 2) = -‖z‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div]
    rw [Finset.sum_neg_distrib]
  simp only [InfoTheory.gaussianPdf1D, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hSum]

/-- Polar integration for a standard Gaussian, with the spherical measure
and the radial density kept as separate factors. -/
theorem gaussian_standard_polar_lintegral {n : ℕ} (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      ∫⁻ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal
          ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2)) *
            g (r.val • w.val) ∂(Measure.volumeIoiPow (n - 1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e := homeomorphUnitSphereProd E
  let D (r : ℝ) := ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r ^ 2) / 2))
  let f (p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)) := D p.2.val * g (p.2.val • p.1.val)
  have hD : Measurable D := by unfold D; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hp : MeasurePreserving e ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    simpa [E, e] using (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [gaussian_standard_euclidean_density]
  have hDensity : Measurable (fun z : E => D ‖z‖) := hD.comp continuous_norm.measurable
  change (∫⁻ z : E, g z ∂(volume : Measure E).withDensity (fun z : E => D ‖z‖)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensity hg]
  change ∫⁻ z : E, D ‖z‖ * g z = _
  calc
    _ = ∫⁻ z : ({0}ᶜ : Set E), D ‖z.val‖ * g z.val ∂((volume : Measure E).comap Subtype.val) := by
      rw [lintegral_subtype_comap (μ := (volume : Measure E))
          (measurableSet_singleton (0 : E)).compl (fun z : E => D ‖z‖ * g z),
        restrict_compl_singleton (μ := (volume : Measure E)) 0]
    _ = ∫⁻ p, f p ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
      rw [← hp.lintegral_comp hf]
      apply lintegral_congr
      intro z
      have hReconstruct : (e z).2.val • (e z).1.val = z.val := by
        dsimp [e]
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
      change D ‖z.val‖ * g z.val = D (e z).2.val * g ((e z).2.val • (e z).1.val)
      rw [hReconstruct]
      simp only [e, homeomorphUnitSphereProd_apply_snd_coe]
    _ = _ := lintegral_prod f hf.aemeasurable

/-- The Gaussian law is the image of a spherical measure and a separate
radial density under multiplication of direction by radius. -/
theorem gaussian_standard_polar_product {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere
    let ρ := (Measure.volumeIoiPow (n - 1)).withDensity (fun r : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2)))
    (σ.prod ρ).map (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      p.2.val • p.1.val) = stdGaussian E := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  let ρ := Measure.volumeIoiPow (n - 1)
  let D (r : Ioi (0 : ℝ)) := ENNReal.ofReal
    ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2))
  let k (p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)) : E := p.2.val • p.1.val
  have hD : Measurable D := by unfold D; fun_prop
  have hk : Measurable k := by unfold k; fun_prop
  change (σ.prod (ρ.withDensity D)).map k = stdGaussian E
  ext A hA
  let g := A.indicator (1 : E → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hA
  rw [Measure.map_apply hk hA, ← lintegral_indicator_one (hA.preimage hk),
    ← lintegral_indicator_one hA, gaussian_standard_polar_lintegral hn g hg]
  change (∫⁻ p, g (k p) ∂(σ.prod (ρ.withDensity D))) =
    ∫⁻ w, ∫⁻ r, D r * g (k (w, r)) ∂ρ ∂σ
  rw [lintegral_prod (fun p => g (k p)) (hg.comp hk).aemeasurable]
  refine lintegral_congr fun w => ?_
  exact lintegral_withDensity_eq_lintegral_mul ρ hD (hg.comp (hk.comp (measurable_const.prodMk measurable_id)))

/-- With the shell indexed by one minus the pairwise cosine, its competing
halfspace is a cap in the transverse direction. -/
theorem gaussian_shell_cap_condition {x ρ y dot : ℝ}
    (hx : 0 < x) (hx₂ : x < 2) (hρ : 0 < ρ) :
    y ≤ (1 - x) * y + ρ * Real.sqrt (x * (2 - x)) * dot ↔
      x * y / (ρ * Real.sqrt (x * (2 - x))) ≤ dot := by
  have hRoot : 0 < Real.sqrt (x * (2 - x)) :=
    Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr hx₂))
  rw [div_le_iff₀ (mul_pos hρ hRoot)]
  constructor <;> intro h <;> linarith only [h]

/-- The two-cap probability bound, including the boundary where the lens
is supported on a singleton. The input is the classical spherical marginal
and non-atomicity of uniform spherical measure. -/
theorem gaussian_shell_lens_probability_le {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hCap : ∀ e : Fin n → ℝ, OnUnitSphere e → ∀ s : ℝ, 0 < s → s < 1 →
      μ.real {w | s ≤ innerProd w e} = sphereCapBeta n s)
    (hAtom : ∀ e : Fin n → ℝ, OnUnitSphere e → μ {e} = 0)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {ψ t : ℝ} (hψ : 0 < ψ) (hψπ : ψ ≤ Real.pi) (hip : innerProd u v ≤ Real.cos ψ)
    (ht : 0 < t) (hle : t ≤ Real.cos (ψ / 2)) :
    μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
      Real.cos (ψ / 2) / t *
        (1 - t ^ 2 / Real.cos (ψ / 2) ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  let c := Real.cos (ψ / 2)
  have hc : 0 < c := ht.trans_le hle
  obtain ⟨e, he, hSub⟩ := lemma1_two_cap_lens_subset hu hv hψ hψπ hip ht hle
  rcases hle.eq_or_lt with heq | hlt
  · have hNull : μ {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤ μ {e} := by
      apply measure_mono_ae
      filter_upwards [hUnit] with w hw h
      have hOne : 1 ≤ innerProd w e := by
        simpa only [heq, div_self (show Real.cos (ψ / 2) ≠ 0 from hc.ne')] using hSub w hw h.1 h.2
      exact Set.mem_singleton_iff.mpr (onUnitSphere_eq_of_innerProd_ge_one hw he hOne)
    have hZero := le_antisymm (hNull.trans (hAtom e he).le) zero_le
    rw [Measure.real, hZero, ENNReal.toReal_zero, heq, div_self (pow_ne_zero _ hc.ne'), sub_self]
    exact mul_nonneg (div_nonneg hc.le hc.le) (Real.rpow_nonneg le_rfl _)
  · have hT₀ : 0 < t / c := div_pos ht hc
    have hT₁ : t / c < 1 := (div_lt_one hc).mpr hlt
    have hMeasure : μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
        μ.real {w | t / c ≤ innerProd w e} := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [hUnit] with w hw h
      exact hSub w hw h.1 h.2
    have hBound := hMeasure.trans ((hCap e he _ hT₀ hT₁).le.trans
      (lemma1_spherical_cap hn hT₀ hT₁).2)
    rw [div_pow, one_div_div] at hBound
    exact hBound

/-- The normalized component of a vector orthogonal to the cone axis. -/
def gaussianShellTransverse {n : ℕ} (v x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => (x k - innerProd v x * v k) / Real.sqrt (1 - innerProd v x ^ 2)

/-- Inner products of the normalized transverse directions in terms of
the original vectors and their axial coordinates. -/
theorem gaussianShellTransverse_innerProd {n : ℕ} {v x y : Fin n → ℝ}
    (hv : OnUnitSphere v) :
    innerProd (gaussianShellTransverse v x) (gaussianShellTransverse v y) =
      (innerProd x y - innerProd v x * innerProd v y) /
        (Real.sqrt (1 - innerProd v x ^ 2) * Real.sqrt (1 - innerProd v y ^ 2)) := by
  let a := innerProd v x
  let b := innerProd v y
  unfold gaussianShellTransverse innerProd
  change (∑ i, ((x i - a * v i) / Real.sqrt (1 - a ^ 2)) *
    ((y i - b * v i) / Real.sqrt (1 - b ^ 2))) = _
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  congr 1
  have hTerm (i : Fin n) : (x i - a * v i) * (y i - b * v i) =
      x i * y i - b * (x i * v i) - a * (v i * y i) + (a * b) * v i ^ 2 := by ring
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change innerProd x y - b * innerProd x v - a * innerProd v y + (a * b) * sqNorm v =
    innerProd x y - a * b
  rw [innerProd_comm x v, show sqNorm v = 1 from hv]
  change innerProd x y - b * a - a * b + (a * b) * 1 = innerProd x y - a * b
  ring

theorem gaussianShellTransverse_unit {n : ℕ} {v x : Fin n → ℝ}
    (hv : OnUnitSphere v) (hx : OnUnitSphere x) (h : (innerProd v x) ^ 2 < 1) :
    OnUnitSphere (gaussianShellTransverse v x) := by
  have hPos : 0 < 1 - innerProd v x ^ 2 := sub_pos.mpr h
  change sqNorm (gaussianShellTransverse v x) = 1
  rw [← innerProd_self, gaussianShellTransverse_innerProd hv,
    innerProd_self, show sqNorm x = 1 from hx, ← pow_two, ← pow_two,
    Real.sq_sqrt hPos.le, div_self hPos.ne']

/-- Competitors in the same grid interval in one minus the axial cosine
differ by less than its mesh size. -/
theorem shell_floor_band {n x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (h : ⌊n * x⌋₊ = ⌊n * y⌋₊) : y - x < 1 / n := by
  have hLower := Nat.floor_le (mul_nonneg hn.le hx)
  have hUpper := Nat.lt_floor_add_one (n * y)
  rw [← h] at hUpper
  rw [lt_div_iff₀ hn]
  linarith only [hLower, hUpper]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
