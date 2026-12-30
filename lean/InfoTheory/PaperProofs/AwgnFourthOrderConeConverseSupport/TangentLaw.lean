import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentGeometry
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RotationUniqueness
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The normalized tangent step preserves the uniform spherical law. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

abbrev OrthogonalMap (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)

/-- Express a Euclidean orthogonal map in the manuscript's coordinate representation. -/
def rotateCoords {n : ℕ} (R : OrthogonalMap n) (x : Fin n → ℝ) : Fin n → ℝ :=
  ofLp (R (toLp 2 x))

@[fun_prop] lemma measurable_rotateCoords {n : ℕ} (R : OrthogonalMap n) :
    Measurable (rotateCoords R) :=
  (measurable_ofLp 2 _).comp (R.continuous.measurable.comp (measurable_toLp 2 _))

lemma toLp_innerProd {n : ℕ} (x y : Fin n → ℝ) :
    ⟪(toLp 2 x : EuclideanSpace ℝ (Fin n)), toLp 2 y⟫ = innerProd x y := by
  simp [PiLp.inner_apply, innerProd, mul_comm]

lemma rotateCoords_innerProd {n : ℕ} (R : OrthogonalMap n) (x y : Fin n → ℝ) :
    innerProd (rotateCoords R x) (rotateCoords R y) = innerProd x y := by
  rw [← toLp_innerProd, ← toLp_innerProd]
  exact R.inner_map_map _ _

lemma rotateCoords_sqNorm {n : ℕ} (R : OrthogonalMap n) (x : Fin n → ℝ) :
    sqNorm (rotateCoords R x) = sqNorm x := by
  simpa only [sqNorm, innerProd, pow_two] using rotateCoords_innerProd R x x

lemma rotateCoords_add_smul {n : ℕ} (R : OrthogonalMap n) (u g : Fin n → ℝ) (k : ℝ) :
    rotateCoords R (u + k • g) = rotateCoords R u + k • rotateCoords R g := by
  simp only [rotateCoords, toLp_add, toLp_smul, map_add, map_smul, ofLp_add, ofLp_smul]

lemma rotateCoords_projPerp {n : ℕ} (R : OrthogonalMap n) (u g : Fin n → ℝ) :
    rotateCoords R (projPerp u g) = projPerp (rotateCoords R u) (rotateCoords R g) := by
  have hproj (x y : Fin n → ℝ) : projPerp x y = y + (-innerProd y x) • x := by
    ext i
    simp only [projPerp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
  rw [hproj, hproj (rotateCoords R u), rotateCoords_add_smul, rotateCoords_innerProd]

lemma rotateCoords_normalize {n : ℕ} (R : OrthogonalMap n) (x : Fin n → ℝ) :
    rotateCoords R (normalizeVec x) = normalizeVec (rotateCoords R x) := by
  have hnorm (y : Fin n → ℝ) : normalizeVec y = (Real.sqrt (sqNorm y))⁻¹ • y := by
    ext i
    simp [normalizeVec, div_eq_inv_mul]
  rw [hnorm, hnorm (rotateCoords R x), rotateCoords_sqNorm]
  simpa [rotateCoords] using rotateCoords_add_smul R 0 x ((Real.sqrt (sqNorm x))⁻¹)

lemma rotateCoords_tangentStep {n : ℕ} (R : OrthogonalMap n) (k : ℝ) (u g : Fin n → ℝ) :
    rotateCoords R (tangentStep k u g) = tangentStep k (rotateCoords R u) (rotateCoords R g) := by
  change rotateCoords R (normalizeVec (u + k • projPerp u g)) =
    normalizeVec (rotateCoords R u + k • projPerp (rotateCoords R u) (rotateCoords R g))
  rw [rotateCoords_normalize, rotateCoords_add_smul, rotateCoords_projPerp]

lemma stdGaussN_map_rotateCoords {n : ℕ} (R : OrthogonalMap n) :
    (stdGaussN n).map (rotateCoords R) = stdGaussN n := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  apply e.map_measurableEquiv_injective
  have hmap : (stdGaussN n).map e = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    map_pi_eq_stdGaussian
  rw [Measure.map_map e.measurable (measurable_rotateCoords R)]
  change (stdGaussN n).map (R ∘ e) = _
  rw [← Measure.map_map R.continuous.measurable e.measurable, hmap, stdGaussian_map]

lemma measurable_normalizeVec (n : ℕ) : Measurable (normalizeVec (n := n)) := by
  unfold normalizeVec sqNorm
  fun_prop

lemma unifSphere_map_rotateCoords {n : ℕ} (R : OrthogonalMap n) :
    (unifSphere n).map (rotateCoords R) = unifSphere n := by
  unfold unifSphere
  rw [Measure.map_map (measurable_rotateCoords R) (measurable_normalizeVec n)]
  have hcomm : rotateCoords R ∘ normalizeVec = normalizeVec ∘ rotateCoords R :=
    funext (rotateCoords_normalize R)
  rw [hcomm, ← Measure.map_map (measurable_normalizeVec n) (measurable_rotateCoords R),
    stdGaussN_map_rotateCoords]

private lemma sphere_unit_iff_norm {n : ℕ} (x : Fin n → ℝ) :
    OnUnitSphere x ↔ ‖(toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hsq : ‖(toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = sqNorm x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  unfold OnUnitSphere
  rw [← hsq]
  constructor <;> intro h
  · nlinarith [norm_nonneg (toLp 2 x : EuclideanSpace ℝ (Fin n))]
  · rw [h, one_pow]

/-- Starting from an independent uniform direction and standard Gaussian vector, the
normalized tangent perturbation has the same law as the original direction. -/
theorem tangentStep_map_eq_unifSphere (sph : SphericalDisintegrationInput) {n : ℕ}
    (hn : 1 ≤ n) (k : ℝ) :
    ((unifSphere n).prod (stdGaussN n)).map (fun z => tangentStep k z.1 z.2) = unifSphere n := by
  let ν := unifSphere n
  let γ := stdGaussN n
  let μ := ν.prod γ
  let T : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ) := fun z => tangentStep k z.1 z.2
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  letI : IsProbabilityMeasure ν := sph.unifSphere_prob n hn
  letI : IsProbabilityMeasure γ := by dsimp [γ, stdGaussN]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : IsProbabilityMeasure (μ.map T) := inferInstance
  letI : IsProbabilityMeasure ((μ.map T).map e) := inferInstance
  letI : IsProbabilityMeasure (ν.map e) := inferInstance
  change μ.map T = ν
  apply e.map_measurableEquiv_injective
  apply orthogonal_invariant_sphere_unique
  · intro R
    have hprod : μ.map (Prod.map (rotateCoords R) (rotateCoords R)) = μ := by
      rw [← Measure.map_prod_map ν γ (measurable_rotateCoords R) (measurable_rotateCoords R)]
      simp [μ, ν, γ, unifSphere_map_rotateCoords, stdGaussN_map_rotateCoords]
    have hcomm : R ∘ (e ∘ T) = (e ∘ T) ∘ Prod.map (rotateCoords R) (rotateCoords R) := by
      funext z
      change toLp 2 (rotateCoords R (T z)) = toLp 2 (T (Prod.map (rotateCoords R) (rotateCoords R) z))
      exact congrArg (toLp 2) (rotateCoords_tangentStep R k z.1 z.2)
    rw [Measure.map_map e.measurable (measurable_tangentStep k),
      Measure.map_map R.continuous.measurable (e.measurable.comp (measurable_tangentStep k)),
      hcomm, ← Measure.map_map (e.measurable.comp (measurable_tangentStep k))
        ((measurable_rotateCoords R).prodMap (measurable_rotateCoords R)), hprod]
  · intro R
    rw [Measure.map_map R.continuous.measurable e.measurable]
    change ν.map (e ∘ rotateCoords R) = _
    rw [← Measure.map_map e.measurable (measurable_rotateCoords R)]
    exact congrArg (fun P : Measure (Fin n → ℝ) => P.map e) (unifSphere_map_rotateCoords R)
  · have hnmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [Measure.map_map e.measurable (measurable_tangentStep k),
      ae_map_iff (e.measurable.comp (measurable_tangentStep k)).aemeasurable hnmeas]
    have hum : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) | OnUnitSphere z.1} :=
      (isClosed_eq (by unfold sqNorm; fun_prop) continuous_const).measurableSet
    have hu : ∀ᵐ z ∂μ, OnUnitSphere z.1 := by
      rw [Measure.ae_prod_iff_ae_ae hum]
      exact (sph.unifSphere_ae_unit n hn).mono fun _ hx => Filter.Eventually.of_forall fun _ => hx
    exact hu.mono fun z hz => (sphere_unit_iff_norm (T z)).mp (tangentStep_unit hz k z.2)
  · have hnmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [ae_map_iff e.measurable.aemeasurable hnmeas]
    exact (sph.unifSphere_ae_unit n hn).mono fun x hx => (sphere_unit_iff_norm x).mp hx

run_cmd do
  let result := ``tangentStep_map_eq_unifSphere
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
