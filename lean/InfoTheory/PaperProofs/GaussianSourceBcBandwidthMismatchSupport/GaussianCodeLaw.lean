import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity
import InfoTheory.Bridge.GaussianConverse

/-! A nondegenerate Gaussian channel cannot reproduce the source exactly. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Under the Gaussian source and noise laws, any decoder has positive finite-block
distortion on a nonempty source block. The conditional channel output is absolutely
continuous in the output coordinate, so the exact-reconstruction event has measure zero. -/
theorem JsccCode.distortion_pos {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (hk : 0 < k) (j : Fin K) (hN : 0 < N j) :
    0 < code.distortion j := by
  have hS := code.S_law
  have hZ := code.Z_law j
  let i : Fin k := ⟨0, hk⟩
  let SX : code.Ω → (Fin k → ℝ) × (Fin n → ℝ) := fun ω => (code.S ω, code.X ω)
  let μ := Measure.map SX code.prob
  have hSX : Measurable SX := code.S_meas.prodMk code.X_meas
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hSX.aemeasurable).mpr inferInstance
  have hcoord : μ.map (fun p => p.1 i) = gaussianReal 0 1 := by
    dsimp only [μ]
    rw [Measure.map_map (by fun_prop) hSX]
    change Measure.map ((fun s : Fin k → ℝ => s i) ∘ code.S) code.prob = _
    rw [← Measure.map_map (measurable_pi_apply i) code.S_meas, hS]
    simpa [awgnNoise] using (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i).map_eq
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let E : Set (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    {p | p.1.1 i = code.g j (p.1.2 + p.2) i}
  let G : Set (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    {p | p.1.1 i = code.g j p.2 i}
  have hE : MeasurableSet E := by
    exact measurableSet_eq_fun (by fun_prop)
      ((measurable_pi_apply i).comp ((code.g_meas j).comp (by fun_prop)))
  have hG : MeasurableSet G := by
    exact measurableSet_eq_fun (by fun_prop)
      ((measurable_pi_apply i).comp ((code.g_meas j).comp measurable_snd))
  have hGzero : μ.prod volume G = 0 := by
    rw [Measure.prod_apply_symm hG]
    have hslice (y : Fin n → ℝ) :
        (fun p : (Fin k → ℝ) × (Fin n → ℝ) => (p, y)) ⁻¹' G =
          (fun p : (Fin k → ℝ) × (Fin n → ℝ) => p.1 i) ⁻¹' {code.g j y i} := by
      ext p
      rfl
    simp_rw [hslice, ← Measure.map_apply (by fun_prop : Measurable
      (fun p : (Fin k → ℝ) × (Fin n → ℝ) => p.1 i)) (measurableSet_singleton _),
      hcoord, measure_singleton, lintegral_zero]
  have hRef : μ.prod volume E = 0 := by
    rw [← hGzero, Measure.prod_apply hE, Measure.prod_apply hG]
    apply lintegral_congr
    intro p
    have hslice : MeasurableSet (Prod.mk p ⁻¹' G) := hG.preimage (by fun_prop)
    exact (measurePreserving_add_left (volume : Measure (Fin n → ℝ)) p.2).measure_preimage
      hslice.nullMeasurableSet
  have hNoise : awgnNoise n (N j) ≪ (volume : Measure (Fin n → ℝ)) := by
    rw [InfoTheory.Bridge.awgnNoise_eq_withDensity n hN]
    exact withDensity_absolutelyContinuous _ _
  have hActual : μ.prod (awgnNoise n (N j)) E = 0 :=
    (Measure.AbsolutelyContinuous.rfl.prod hNoise) hRef
  let R : code.Ω → ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) :=
    fun ω => (SX ω, code.Z j ω)
  have hR : Measurable R := hSX.prodMk (code.Z_meas j)
  have hIndep : IndepFun SX (code.Z j) code.prob :=
    code.indep_Z j
  have hJoint : Measure.map R code.prob = μ.prod (awgnNoise n (N j)) := by
    rw [← hZ]
    exact hIndep.map_prod_eq_prod_map_map hSX.aemeasurable (code.Z_meas j).aemeasurable
  have hNever : ∀ᵐ ω ∂code.prob, R ω ∉ E := by
    rw [ae_iff]
    simpa only [not_not, Set.preimage] using
      (show code.prob (R ⁻¹' E) = 0 by rw [← Measure.map_apply hR hE, hJoint, hActual])
  apply lt_of_le_of_ne (code.distortion_nonneg j)
  intro hzero
  have hNum : (∫ ω, vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)) ∂code.prob) = 0 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact (div_eq_zero_iff.mp hzero.symm).resolve_right hk0
  have hMse := (integral_eq_zero_iff_of_nonneg (fun _ => vecNormSq_nonneg _) (code.dist_sq_int j)).mp hNum
  have hRecover : ∀ᵐ ω ∂code.prob, R ω ∈ E := by
    filter_upwards [hMse] with ω hω
    have hi : ((code.S ω - code.g j (code.X ω + code.Z j ω)) i) ^ 2 ≤
        vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)) :=
      Finset.single_le_sum (fun q _ => sq_nonneg _) (Finset.mem_univ i)
    change vecNormSq _ = 0 at hω
    rw [hω] at hi
    change code.S ω i = code.g j (code.X ω + code.Z j ω) i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  obtain ⟨ω, hw, hw'⟩ := (hNever.and hRecover).exists
  exact hw hw'

/-- Orthogonal coordinates for the two independent noises in the auxiliary channel.
The first coordinate is the normalized observation noise and the second is the
normalized residual. The joint law remains a product of standard Gaussian blocks. -/
theorem gaussian_observation_noise_split {n : ℕ} (a : ℝ) :
    let scale := Real.sqrt (1 + a ^ 2)
    let ν := awgnNoise n 1
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (fun i => (p.1 i + a * p.2 i) / scale,
         fun i => (p.2 i - a * p.1 i) / scale))
      (ν.prod ν) (ν.prod ν) := by
  let scale := Real.sqrt (1 + a ^ 2)
  have hpos : 0 < scale := Real.sqrt_pos.2 (by positivity)
  have hsq : scale ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hunit : (1 / scale) ^ 2 + (a / scale) ^ 2 = 1 := by
    field_simp [hpos.ne']
    linarith
  have hrot := Bridge.measurePreserving_rot2D_awgnNoise (n := n)
    (1 / scale) (a / scale) hunit (N := 1) (by norm_num)
  convert hrot using 1
  funext p
  apply Prod.ext <;> funext i <;> simp only [Bridge.rot2DBlock] <;> ring

/-- In the normalized auxiliary channel, remove the Gaussian observation noise
by isolating the orthogonal residual. This is the algebraic decomposition used
to derive the noise-floor coefficient in the conditional covariance. -/
theorem gaussian_auxiliary_residual_identity {s c x u w : ℝ}
    (hs : 0 ≤ s) (hc : c ≤ 1) :
    let v := Real.sqrt (1 - c)
    let a := Real.sqrt s * v
    let g := x + v * u
    let z := Real.sqrt s * g + w
    g = (x + Real.sqrt s * (1 - c) * z) / (1 + s * (1 - c)) +
      v * ((u - a * w) / (1 + a ^ 2)) := by
  intro v a g z
  have hv : v ^ 2 = 1 - c := Real.sq_sqrt (sub_nonneg.mpr hc)
  have hsqrt := Real.sq_sqrt hs
  have ha : a ^ 2 = s * (1 - c) := by
    dsimp only [a]
    rw [mul_pow, hsqrt, hv]
  have hd : 0 < 1 + s * (1 - c) := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hc)]
  rw [ha]
  field_simp [hd.ne']
  dsimp only [g, z, a]
  linear_combination
    -(1 - c) * (x + v * u) * hsqrt + Real.sqrt s * w * hv

/-- Independent Gaussian source and receiver noises admit a silent code at every
nonnegative power. This exhibits an instance of the exact block laws. -/
theorem exists_silent_gaussian_code {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ} (hP : 0 ≤ P) :
    ∃ code : JsccCode K P N k n,
      Measure.map code.S code.prob = awgnNoise k 1 ∧
      ∀ j, Measure.map (code.Z j) code.prob = awgnNoise n (N j) := by
  let Ω := (Fin k → ℝ) × (Fin K → Fin n → ℝ)
  let source := awgnNoise k 1
  let noises := Measure.pi (fun j => awgnNoise n (N j))
  let prob : Measure Ω := source.prod noises
  have hSource : MeasurePreserving (Prod.fst : Ω → Fin k → ℝ) prob source := measurePreserving_fst
  have hNoises : MeasurePreserving (Prod.snd : Ω → Fin K → Fin n → ℝ) prob noises :=
    measurePreserving_snd
  have hMoment : Integrable (fun ω : Ω => vecNormSq ω.1) prob := by
    unfold vecNormSq
    exact integrable_finset_sum' (f := fun (i : Fin k) (ω : Ω) => (ω.1 i) ^ 2) Finset.univ (fun i _ =>
      hSource.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise 1 i))
  let code : JsccCode K P N k n :=
    { Ω := Ω
      prob := prob
      S := Prod.fst
      X := fun _ => 0
      Z := fun j ω => ω.2 j
      g := fun _ _ => 0
      S_meas := measurable_fst
      X_meas := measurable_const
      Z_meas := fun j => (measurable_pi_apply j).comp measurable_snd
      g_meas := fun _ => measurable_const
      S_law := hSource.map_eq
      Z_law := fun j => ((measurePreserving_eval (fun j => awgnNoise n (N j)) j).comp hNoises).map_eq
      S_sq_int := hMoment
      X_sq_int := by simpa only [vecNormSq_zero] using (integrable_const (0 : ℝ))
      power_le := by simpa only [vecNormSq_zero, integral_zero, zero_div] using hP
      dist_sq_int := fun _ => by simpa only [sub_zero] using hMoment
      indep_Z := fun j => indepFun_prod (X := fun s : Fin k → ℝ => (s, (0 : Fin n → ℝ)))
        (Y := fun z : Fin K → Fin n → ℝ => z j)
        (measurable_id.prodMk measurable_const) (measurable_pi_apply j) }
  exact ⟨code, code.S_law, code.Z_law⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
