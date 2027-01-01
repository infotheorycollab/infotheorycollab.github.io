import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SphereNet
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Euclidean coordinates on a real Hilbert product preserve Gaussian independence. -/
theorem stdGaussian_piLp {ι : Type*} [Fintype ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] :
    (Measure.pi fun i => stdGaussian (E i)).map (WithLp.toLp 2) = stdGaussian (PiLp 2 E) := by
  apply Measure.ext_of_charFun
  funext t
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum]
  have h : ((‖t‖ : ℝ) : ℂ) ^ 2 = ∑ i, ((‖t i‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast PiLp.norm_sq_eq_of_L2 E t
  simp [h, Finset.sum_div, Finset.sum_neg_distrib, neg_div]

/-- The real Hilbert product on complex coordinate vectors is the real part of the complex one. -/
theorem complex_euclidean_real_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, RCLike.inner_apply]

/-- A unit complex coordinate is the orthogonal image of an isotropic Gaussian,
    with the two real coordinates still having unit variance. -/
theorem stdGaussian_map_complex_inner_unit {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℂ ι)).map (fun x => ⟪v, x⟫_ℂ) = stdGaussian ℂ := by
  let f : ℂ →ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    { toLinearMap := ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v).restrictScalars ℝ
      norm_map' := fun t => by simp [norm_smul, hv] }
  have hf : f.toContinuousLinearMap.adjoint = (innerSL ℂ v).restrictScalars ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro t
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, t • v⟫_ℝ = ⟪⟪v, x⟫_ℂ, t⟫_ℝ
    rw [complex_euclidean_real_inner, inner_smul_right, Complex.inner, inner_conj_symm]
  have H := stdGaussian_map_adjoint_isometry f
  rw [hf] at H
  exact H

/-- A standard circular complex design represented using independent isotropic real
    Gaussians for the raw rows, each divided by `√2`. -/
noncomputable def complexSensingMap {m d : ℕ} (a : Fin m → EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => innerSL ℂ (a i)))

/-- Lemma 2(b) for a square complex Gaussian design. The normalization in
    `complexSensingMap` gives variance `1/2` in each real coordinate. -/
theorem complex_gaussian_opNorm_tail {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin d))))
      {a | 6 * Real.sqrt d < ‖complexSensingMap a‖} ≤
        ENNReal.ofReal (Real.exp (-(6 / 5) * (2 * d : ℕ))) := by
  let E := EuclideanSpace ℂ (Fin d)
  let μ := Measure.pi (fun _ : Fin d => stdGaussian E)
  have h_dim : Module.finrank ℝ E = 2 * d := by
    rw [finrank_real_of_complex]
    simp [E]
  let A (a : Fin d → E) := (complexSensingMap a).restrictScalars ℝ
  have h := opNorm_tail_of_chiSq_directions μ A (d := d) (β := 2) h_dim (fun v hv => by
    let f := fun a : Fin d → E => WithLp.toLp 2 (fun i => ⟪v, a i⟫_ℂ)
    have hf : Measurable f := by fun_prop
    have hR : μ.map f = stdGaussian E := by
      have H : μ.map (fun a : Fin d → E => fun i => ⟪v, a i⟫_ℂ) =
          Measure.pi (fun _ : Fin d => stdGaussian ℂ) := by
        rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : E => ⟪v, x⟫_ℂ)).aemeasurable)]
        have hrow : (stdGaussian E).map (fun x : E => ⟪v, x⟫_ℂ) = stdGaussian ℂ :=
          stdGaussian_map_complex_inner_unit (ι := Fin d) hv
        exact congrArg Measure.pi (funext fun _ : Fin d => hrow)
      change μ.map (WithLp.toLp 2 ∘ fun a => fun i => ⟪v, a i⟫_ℂ) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), H]
      exact stdGaussian_piLp _
    have henergy : μ.map (fun a => ‖f a‖ ^ 2) = gammaMeasure (((2 * d : ℕ) : ℝ) / 2) (1 / 2) := by
      change μ.map ((fun z : E => ‖z‖ ^ 2) ∘ f) = _
      rw [← Measure.map_map (by fun_prop) hf, hR, ← h_dim]
      exact stdGaussian_map_norm_sq (E := E) (by rw [h_dim]; omega)
    have hnorm (a : Fin d → E) : 2 * ‖A a v‖ ^ 2 = ‖f a‖ ^ 2 := by
      let u : E := WithLp.toLp 2 (fun i => ⟪a i, v⟫_ℂ)
      change 2 * ‖((Real.sqrt 2 : ℂ)⁻¹) • u‖ ^ 2 = ‖f a‖ ^ 2
      have hnorm' : ‖u‖ ^ 2 = ‖f a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        change ‖⟪a i, v⟫_ℂ‖ ^ 2 = ‖⟪v, a i⟫_ℂ‖ ^ 2
        rw [← inner_conj_symm (a i) v, RCLike.norm_conj]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, hnorm', inv_pow, Real.sq_sqrt (by norm_num)]
      ring
    have ht := chiSq_upper_tail_le (n := 2 * d) (by omega) (t := 8) (by norm_num)
    rw [← henergy, Measure.map_apply (hf.norm.pow_const 2) measurableSet_Ici] at ht
    simpa [Set.preimage, Set.mem_Ici, hnorm, show (1 + 8 : ℝ) = 9 by norm_num] using ht)
  simpa [A, ContinuousLinearMap.norm_restrictScalars] using h

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
