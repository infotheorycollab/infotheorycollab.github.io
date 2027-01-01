import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianMatrix
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianConcentration

open MeasureTheory ProbabilityTheory Matrix Set InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private theorem raw_complex_gaussian_cartesian : stdGaussian ℂ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f := @MeasurableEquiv.finTwoArrow ℝ _
  let g : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hμ : μ.map g = stdGaussian (EuclideanSpace ℝ (Fin 2)) := map_pi_eq_stdGaussian
  have hF : μ.map f = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  have hg : Measurable g := by unfold g; fun_prop
  have heq : (⇑e) ∘ g = Complex.measurableEquivRealProd.symm ∘ f := by
    funext x
    change Complex.orthonormalBasisOneI.repr.symm (g x) = ⟨x 0,x 1⟩
    simp only [Complex.orthonormalBasisOneI_repr_symm_apply]
    apply Complex.ext <;> simp [g]
  calc
    stdGaussian ℂ = (stdGaussian (EuclideanSpace ℝ (Fin 2))).map e := (stdGaussian_map e).symm
    _ = μ.map ((⇑e) ∘ g) := by rw [← hμ, Measure.map_map e.continuous.measurable hg]
    _ = _ := by rw [heq, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable f.measurable, hF]

private theorem multiply_real_standard_to_half {t : ℝ} (ht : t^2 = 2⁻¹) :
    (gaussianReal 0 1).map (fun r => t*r) = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  simpa using ht

/-- The real Hilbert-space Gaussian used to generate the design has the
circular Gaussian entry law after the printed amplitude normalization. -/
theorem stdGaussian_complex_scaled {ε : ℝ} (hε : ε^2 = 1) :
    (stdGaussian ℂ).map (fun z => ((Real.sqrt 2)⁻¹*z.re : ℝ) +
      (ε * (Real.sqrt 2)⁻¹*z.im : ℝ) * Complex.I) = stdComplexGaussian := by
  let c := (Real.sqrt 2)⁻¹
  let e := Complex.measurableEquivRealProd.symm
  let D : ℝ × ℝ → ℝ × ℝ := Prod.map (fun r => c*r) (fun r => (ε*c)*r)
  have hD : Measurable D := by unfold D; fun_prop
  have hF : Measurable (fun z : ℂ => ((c*z.re : ℝ) : ℂ) +
      ((ε*c*z.im : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hc : c^2 = 2⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hEc : (ε*c)^2 = 2⁻¹ := by rw [mul_pow, hε, one_mul, hc]
  have hComp : (fun z : ℂ => ((c*z.re : ℝ) : ℂ) +
      ((ε*c*z.im : ℝ) : ℂ) * Complex.I) ∘ e = e ∘ D := by
    funext p
    change ((c*p.1 : ℝ) : ℂ) + ((ε*c*p.2 : ℝ) : ℂ)*Complex.I = ⟨c*p.1,ε*c*p.2⟩
    apply Complex.ext <;> simp
  change (stdGaussian ℂ).map (fun z : ℂ => ((c*z.re : ℝ) : ℂ) + _ * Complex.I) = _
  rw [raw_complex_gaussian_cartesian, Measure.map_map hF e.measurable, hComp,
    ← Measure.map_map e.measurable hD]
  have hMap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map D =
      (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    unfold D
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      multiply_real_standard_to_half hc, multiply_real_standard_to_half hEc]
  rw [hMap]
  rfl

/-- The printed circular Gaussian signal, in its coordinate representation. -/
theorem complex_gaussian_signal_matrix_coordinates (d : ℕ) :
    (stdGaussian (EuclideanSpace ℂ (Fin d))).map
      (fun x i => (Real.sqrt 2 : ℂ)⁻¹ * x i) = stdComplexGaussianVec d := by
  let c := (Real.sqrt 2 : ℂ)⁻¹
  let g (z : ℂ) := c*z
  have hg : Measurable g := by unfold g; fun_prop
  have hScalar : (stdGaussian ℂ).map g = stdComplexGaussian := by
    have h := stdGaussian_complex_scaled (ε := 1) (by norm_num)
    convert h using 2
    funext z
    apply Complex.ext <;> simp [g,c, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv]
  have h := stdGaussian_piLp (fun _ : Fin d => ℂ)
  change (stdGaussian (EuclideanSpace ℂ (Fin d))).map (fun x i => g (x i)) = _
  have hG : Measurable (fun x : EuclideanSpace ℂ (Fin d) => fun i => g (x i)) := by
    unfold g
    fun_prop
  rw [← h, Measure.map_map hG (by fun_prop)]
  change (Measure.pi fun _ : Fin d => stdGaussian ℂ).map (fun z i => g (z i)) = _
  rw [Measure.pi_map_pi fun _ => hg.aemeasurable]
  unfold stdComplexGaussianVec
  simp_rw [hScalar]

/-- Matrix of `complexSensingMap`, with raw Gaussian rows rescaled and
conjugated to express its Hermitian inner products as matrix products. -/
noncomputable def complexSensingMatrix {m d : ℕ} (a : Fin m → EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin m) (Fin d) ℂ :=
  fun i j => (Real.sqrt 2 : ℂ)⁻¹ * conj (a i j)

theorem complex_sensing_matrix_mulVec_eq_inner {m d : ℕ}
    (a : Fin m → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℂ (Fin d)) :
    WithLp.toLp 2 (complexSensingMatrix a *ᵥ x.ofLp) = complexSensingMap a x := by
  ext1 i
  change ∑ j, ((Real.sqrt 2 : ℂ)⁻¹ * conj (a i j)) * x j =
    (Real.sqrt 2 : ℂ)⁻¹ * ⟪a i,x⟫_ℂ
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change ((Real.sqrt 2 : ℂ)⁻¹ * conj (a i j)) * x j =
      (Real.sqrt 2 : ℂ)⁻¹ * (x j * conj (a i j))
    ring

/-- Under the original independent raw Gaussian row law, the sensing matrix
is exactly the independent scalar circular Gaussian ensemble. -/
theorem complex_gaussian_sensing_matrix_law (m d : ℕ) :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℂ (Fin d)))).map
      (@complexSensingMatrix m d) = stdComplexGaussianMat m d := by
  let c := (Real.sqrt 2 : ℂ)⁻¹
  let g (z : ℂ) := c*conj z
  have hg : Measurable g := by unfold g; fun_prop
  have hScalar : (stdGaussian ℂ).map g = stdComplexGaussian := by
    have h := stdGaussian_complex_scaled (ε := -1) (by norm_num)
    convert h using 2
    funext z
    apply Complex.ext <;> simp [g,c, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv]
  have h := stdGaussian_piLp (fun _ : Fin d => ℂ)
  let unpack (z : EuclideanSpace ℂ (Fin d)) : Fin d → ℂ := fun j => g (z j)
  have hu : Measurable unpack := by
    unfold unpack g
    fun_prop
  have hRow : (stdGaussian (EuclideanSpace ℂ (Fin d))).map unpack = stdComplexGaussianVec d := by
    rw [← h, Measure.map_map hu (by fun_prop)]
    change (Measure.pi fun _ : Fin d => stdGaussian ℂ).map (fun z i => g (z i)) = _
    rw [Measure.pi_map_pi fun _ => hg.aemeasurable]
    unfold stdComplexGaussianVec
    simp_rw [hScalar]
  exact (measurePreserving_pi (fun _ => stdGaussian _) (fun _ => stdComplexGaussianVec d)
    (fun _ => ⟨hu,hRow⟩)).map_eq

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
