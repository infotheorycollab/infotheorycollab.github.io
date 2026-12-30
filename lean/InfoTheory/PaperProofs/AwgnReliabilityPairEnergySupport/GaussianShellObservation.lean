import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellPolarProbability
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellRadial
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianVoronoi

/-! Aligned axial observations, spherical directions, and closed ML comparisons. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace

open InfoTheory InfoTheory.Known.GaussianChannel

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- Split a standard Gaussian vector into an axial Gaussian with mean
`a` and an independent, centered transverse Gaussian. -/
theorem gaussian_shifted_axial_product (n : ℕ) (a : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map (fun z =>
      (z (Fin.last n) + a, (WithLp.toLp 2 (fun j : Fin n => z j.castSucc) :
        EuclideanSpace ℝ (Fin n)))) =
    (gaussianReal a 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let e := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let e' := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let u : ℝ → ℝ := fun z => z + a
  have hu : Measurable u := by unfold u; fun_prop
  let μ := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
  let ν := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hσ : μ.map σ = (gaussianReal 0 1).prod ν :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1)
      (Fin.last n)).map_eq
  have hMap : (gaussianReal 0 1).map u = gaussianReal a 1 := by
    simpa only [u, zero_add] using (gaussianReal_map_add_const (μ := 0) (v := 1) a)
  rw [← map_pi_eq_stdGaussian]
  change (μ.map e).map (fun z =>
    (z (Fin.last n) + a, (WithLp.toLp 2 (fun j : Fin n => z j.castSucc) :
      EuclideanSpace ℝ (Fin n)))) = _
  have hFun : (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      (z (Fin.last n) + a, (WithLp.toLp 2 (fun j : Fin n => z j.castSucc) :
        EuclideanSpace ℝ (Fin n)))) = Prod.map u e' ∘ σ ∘ e.symm := by
    funext z
    apply Prod.ext
    · rfl
    · change WithLp.toLp 2 (fun j : Fin n => z j.castSucc) =
        WithLp.toLp 2 (fun j : Fin n => z ((Fin.last n).succAbove j))
      simp only [Fin.succAbove_last]
  have hProdMeas : Measurable (Prod.map u e') := hu.prodMap e'.measurable
  rw [hFun, ← Measure.map_map hProdMeas (σ.measurable.comp e.symm.measurable),
    ← Measure.map_map σ.measurable e.symm.measurable, e.map_symm_map, hσ,
    ← Measure.map_prod_map _ _ hu e'.measurable, hMap]
  exact congrArg (fun m => (gaussianReal a 1).prod m)
    (map_pi_eq_stdGaussian (ι := Fin n))

/-- Writing a direction as a coordinate array preserves its unit norm. -/
theorem gaussian_shell_direction_support (n : ℕ)
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ∀ᵐ w ∂σ.map (fun u => u.val.ofLp), OnUnitSphere w := by
  let q := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hMeas : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      u.val.ofLp) := q.measurable.comp measurable_subtype_coe
  have hPred : MeasurableSet {w : Fin n → ℝ | OnUnitSphere w} := by
    change MeasurableSet ((fun w : Fin n → ℝ => sqNorm w) ⁻¹' ({1} : Set ℝ))
    exact (measurableSet_singleton 1).preimage (by unfold sqNorm; fun_prop)
  rw [ae_map_iff hMeas.aemeasurable hPred]
  apply Filter.Eventually.of_forall
  intro u
  change (∑ i, (u.val i) ^ 2) = 1
  rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp u.prop, one_pow]

/-- The axial coordinate and transverse radius can be grouped together,
with an independent direction as the last factor. -/
theorem gaussian_shell_axial_radial_direction_product {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere
    let ρ := gaussianPolarRadiusMeasure n
    let σ₁ := (σ univ)⁻¹ • σ
    let ρ₁ := (ρ univ)⁻¹ • ρ
    IsProbabilityMeasure σ₁ ∧ IsProbabilityMeasure ρ₁ ∧
      (((gaussianReal a 1).prod ρ₁).prod σ₁).map
        (fun p : (ℝ × Ioi (0 : ℝ)) × Metric.sphere (0 : E) 1 =>
          (p.1.1, p.1.2.val • p.2.val)) =
          (gaussianReal a 1).prod (stdGaussian E) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let I := Ioi (0 : ℝ)
  let σ := (volume : Measure E).toSphere
  let ρ := gaussianPolarRadiusMeasure n
  let σ₁ := (σ univ)⁻¹ • σ
  let ρ₁ := (ρ univ)⁻¹ • ρ
  let μ := gaussianReal a 1
  let k (p : S × I) : E := p.2.val • p.1.val
  have h0 := gaussian_standard_polar_probability_product hn
  change IsProbabilityMeasure σ₁ ∧ IsProbabilityMeasure ρ₁ ∧
    (σ₁.prod ρ₁).map k = stdGaussian E at h0
  obtain ⟨hσ, hρ, hMap⟩ := h0
  letI : IsProbabilityMeasure σ₁ := hσ
  letI : IsProbabilityMeasure ρ₁ := hρ
  have hk : Measurable k := by unfold k; fun_prop
  let swap : ℝ × I × S → ℝ × S × I := Prod.map id Prod.swap
  have hSwapM : Measurable swap := measurable_id.prodMap measurable_swap
  have hSwap : (μ.prod (ρ₁.prod σ₁)).map swap = μ.prod (σ₁.prod ρ₁) := by
    rw [show swap = Prod.map id Prod.swap from rfl, ← Measure.map_prod_map _ _ measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  let assoc : (ℝ × I) × S ≃ᵐ ℝ × I × S := MeasurableEquiv.prodAssoc
  have hAssoc : ((μ.prod ρ₁).prod σ₁).map assoc = μ.prod (ρ₁.prod σ₁) :=
    (measurePreserving_prodAssoc μ ρ₁ σ₁).map_eq
  refine ⟨hσ, hρ, ?_⟩
  change (((μ.prod ρ₁).prod σ₁).map (Prod.map id k ∘ swap ∘ assoc)) = _
  rw [← Measure.map_map (measurable_id.prodMap hk) (hSwapM.comp assoc.measurable),
    ← Measure.map_map hSwapM assoc.measurable, hAssoc, hSwap,
    ← Measure.map_prod_map _ _ measurable_id hk, Measure.map_id, hMap]


/-- The reconstructed direction–radius law gives the same observation
as the original Gaussian after alignment and axial translation. -/
theorem gaussian_shell_observation_product {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere
    let ρ := gaussianPolarRadiusMeasure n
    let σ₁ := (σ univ)⁻¹ • σ
    let ρ₁ := (ρ univ)⁻¹ • ρ
    IsProbabilityMeasure σ₁ ∧ IsProbabilityMeasure ρ₁ ∧
      (((gaussianReal a 1).prod ρ₁).prod σ₁).map
        (fun p : (ℝ × Ioi (0 : ℝ)) × Metric.sphere (0 : E) 1 =>
          (p.1.1, p.1.2.val • p.2.val)) =
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map (fun z =>
        (z (Fin.last n) + a, (WithLp.toLp 2 (fun j : Fin n => z j.castSucc) :
          EuclideanSpace ℝ (Fin n)))) := by
  rw [gaussian_shifted_axial_product n a]
  exact gaussian_shell_axial_radial_direction_product hn a

/-- In rotated coordinates the transverse part of each competitor can be
normalized independently of the axial coordinate. -/
theorem gaussian_shell_aligned_cap {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : OnUnitSphere v)
    {y ρ : ℝ} (hρ : 0 < ρ) (ω : Fin n → ℝ) :
    let x := 1 - v (Fin.last n)
    let s := Real.sqrt (x * (2 - x))
    let u : Fin n → ℝ := fun j => v j.castSucc / s
    0 < x → x < 2 →
      OnUnitSphere u ∧
      (y ≤ innerProd (Fin.snoc (fun j => ρ * ω j) y) v ↔
        x * y / (ρ * s) ≤ innerProd ω u) := by
  intro x s u hx hx₂
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr hx₂))
  have hs₂ : s ^ 2 = x * (2 - x) :=
    Real.sq_sqrt (mul_nonneg hx.le (sub_nonneg.mpr hx₂.le))
  have hvNorm : sqNorm v = 1 := hv
  have hAxial : v (Fin.last n) = 1 - x := by unfold x; ring
  have hSplit : sqNorm (fun j : Fin n => v j.castSucc) +
      v (Fin.last n) ^ 2 = 1 := by
    unfold sqNorm at hvNorm ⊢
    rw [Fin.sum_univ_castSucc] at hvNorm
    exact hvNorm
  have hTrans : sqNorm (fun j : Fin n => v j.castSucc) = x * (2 - x) := by
    rw [hAxial] at hSplit
    linarith only [hSplit, show (1 - x) ^ 2 + x * (2 - x) = 1 by ring]
  constructor
  · change sqNorm u = 1
    unfold u sqNorm
    simp_rw [div_pow, ← Finset.sum_div]
    change sqNorm (fun j : Fin n => v j.castSucc) / s ^ 2 = 1
    rw [hs₂, hTrans, div_self (mul_pos hx (sub_pos.mpr hx₂)).ne']
  · have hInner : innerProd (Fin.snoc (fun j => ρ * ω j) y) v =
        (1 - x) * y + ρ * s * innerProd ω u := by
      unfold innerProd
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, hAxial]
      simp only [Fin.snoc_castSucc]
      rw [Finset.mul_sum]
      have hTerm (j : Fin n) :
          ρ * ω j * v j.castSucc = ρ * s * (ω j * u j) := by
        unfold u
        field_simp [hs.ne'] <;> ring
      simp_rw [hTerm]
      ring
    rw [hInner]
    exact gaussian_shell_cap_condition hx hx₂ hρ

/-- The inner product of two normalized transverse vectors is obtained by
subtracting the axial product and dividing by their transverse norms. -/
theorem gaussian_aligned_transverse_innerProd {n : ℕ}
    (v w : Fin (n + 1) → ℝ) (sv sw : ℝ) :
    innerProd (fun j : Fin n => v j.castSucc / sv) (fun j => w j.castSucc / sw) =
      (innerProd v w - v (Fin.last n) * w (Fin.last n)) / (sv * sw) := by
  unfold innerProd
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  rw [Fin.sum_univ_castSucc, add_sub_cancel_right]

/-- Restrict the potentially winning competitors to a chosen shell.
Any equality in a closed comparison has Gaussian probability zero. -/
theorem awgn_closed_shell_union_le_error {n M : ℕ} (C : AwgnCode n M) (i : Fin M)
    {J : Set (Fin M)} (hJ : i ∉ J)
    (hDistinct : ∀ j, i ≠ j → 0 < sqDist (C.encoder i) (C.encoder j))
    (hMax : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z) :
    (awgnRefLaw n 1).real {z | ∃ j ∈ J,
        sqDist (C.encoder i) (C.encoder j) / 2 ≤
          innerProd (C.encoder j - C.encoder i) z} ≤ (awgnErrorProb C 1 i).toReal := by
  rw [awgn_error_eq_voronoi_compl C i hDistinct hMax]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  let x := C.encoder
  let μ := awgnRefLaw n 1
  have hNoTie : ∀ᵐ z ∂μ, ∀ j, j ∈ J →
      innerProd (x j - x i) z ≠ sqDist (x i) (x j) / 2 := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ J
    · have hij : i ≠ j := fun h => hJ (h.symm ▸ hj)
      have hSq : sqNorm (x j - x i) = sqDist (x i) (x j) := by
        unfold sqNorm sqDist
        exact Finset.sum_congr rfl (fun k _ => by simp only [Pi.sub_apply]; ring)
      have hNorm : 0 < sqNorm (x j - x i) := hSq.symm ▸ hDistinct j hij
      have hNull : μ {z | innerProd (x j - x i) z = sqDist (x i) (x j) / 2} = 0 :=
        awgnRefLaw_innerProd_level_null (x j - x i) hNorm (sqDist (x i) (x j) / 2)
      have hAE : ∀ᵐ z ∂μ, innerProd (x j - x i) z ≠ sqDist (x i) (x j) / 2 := by
        rw [ae_iff]
        simpa only [not_not] using hNull
      exact hAE.mono (fun z hz _ => hz)
    · exact Filter.Eventually.of_forall (fun _ hz => (hj hz).elim)
  apply measure_mono_ae
  filter_upwards [hNoTie] with z hz hEvent
  obtain ⟨j, hj, hLower⟩ := hEvent
  intro hCell
  have hij : i ≠ j := fun h => hJ (h.symm ▸ hj)
  exact hz j hj (le_antisymm (hCell j hij) hLower)


/-- Rotation after conversion to Euclidean coordinates preserves the
standard reference noise law. -/
theorem gaussian_rotated_reference_law {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℝ => T (WithLp.toLp 2 z))
      (awgnRefLaw n 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hMeas : Measurable T := T.continuous.measurable
  refine ⟨hMeas.comp e.measurable, ?_⟩
  change (awgnRefLaw n 1).map (T ∘ e) = _
  rw [← Measure.map_map hMeas e.measurable]
  have hMap : (awgnRefLaw n 1).map e = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    change (awgnRefLaw n 1).map (WithLp.toLp 2) = _
    simpa only [awgnRefLaw, Real.toNNReal_one] using (map_pi_eq_stdGaussian (ι := Fin n))
  rw [hMap, stdGaussian_map T]

/-- The coordinate-array inner product agrees with the Euclidean inner
product used to rotate the Gaussian observation. -/
theorem awgn_innerProd_toLp {n : ℕ} (x y : Fin n → ℝ) :
    innerProd x y = ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 y⟫ := by
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold innerProd dotProduct
  simp only [Pi.star_apply, star_trivial, mul_comm]

/-- A pairwise decision comparison for equal-energy codewords is a
comparison of output inner products, in any rotated coordinates. -/
theorem gaussian_equal_energy_rotated_comparison {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {x y z : Fin n → ℝ} (hEnergy : sqNorm x = sqNorm y) :
    sqDist x y / 2 ≤ innerProd (y - x) z ↔
      ⟪T (WithLp.toLp 2 (x + z)), T (WithLp.toLp 2 x)⟫ ≤
        ⟪T (WithLp.toLp 2 (x + z)), T (WithLp.toLp 2 y)⟫ := by
  rw [T.inner_map_map, T.inner_map_map, ← awgn_innerProd_toLp, ← awgn_innerProd_toLp]
  have hDiff : innerProd (y - x) z = innerProd y z - innerProd x z := by
    unfold innerProd
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hShift (v : Fin n → ℝ) : innerProd (x + z) v = innerProd x v + innerProd v z := by
    rw [innerProd_comm v z]
    unfold innerProd
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hDiff, hShift x, hShift y, sqDist_eq_expand, innerProd_self, hEnergy]
  constructor <;> intro h <;> linarith only [h]


/-- An energy-constrained transmitted point can be rotated onto the last
axis with its original radius, preserving the independent Gaussian noise. -/
theorem gaussian_shell_align_transmitted {n : ℕ} {E : ℝ} (hE : 0 < E)
    (x : Fin (n + 1) → ℝ) (hx : sqNorm x = E) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      T (WithLp.toLp 2 x) = EuclideanSpace.single (Fin.last n) (Real.sqrt E) ∧
      MeasurePreserving (fun z : Fin (n + 1) → ℝ => T (WithLp.toLp 2 z))
        (awgnRefLaw (n + 1) 1) (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let X : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 x
  let a := Real.sqrt E
  let v := a⁻¹ • X
  have ha : 0 < a := Real.sqrt_pos.mpr hE
  have hNormSq : ‖X‖ ^ 2 = E := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hx
  have hNorm : ‖X‖ = a := by
    unfold a
    rw [← hNormSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hv : ‖v‖ = 1 := by
    rw [show v = a⁻¹ • X from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      hNorm, inv_mul_cancel₀ ha.ne']
  obtain ⟨T, hT, _⟩ := gaussian_standard_axis_alignment v hv
  refine ⟨T, ?_, gaussian_rotated_reference_law T⟩
  have hScale : a • v = X := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  change T X = EuclideanSpace.single (Fin.last n) a
  rw [← hScale, T.map_smul, hT]
  ext j
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
