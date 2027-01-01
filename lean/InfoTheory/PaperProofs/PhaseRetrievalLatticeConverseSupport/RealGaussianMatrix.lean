import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SphereNet

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A unit real inner-product coordinate of an isotropic Gaussian is standard normal. -/
theorem stdGaussian_map_real_inner_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) :
    (stdGaussian E).map (fun x => ⟪v, x⟫) = gaussianReal 0 1 := by
  let f : ℝ →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
      norm_map' := fun t => by simp [norm_smul, hv] }
  have hf : f.toContinuousLinearMap.adjoint = innerSL ℝ v := by
    apply ContinuousLinearMap.ext
    intro x
    have h := f.toContinuousLinearMap.adjoint_inner_left (1 : ℝ) x
    simpa [f, Real.inner_apply, real_inner_comm x v] using h
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_stdGaussian, charFun_gaussianReal]
    simp only [Real.norm_eq_abs, NNReal.coe_one, Complex.ofReal_zero, zero_mul, zero_sub, one_mul]
    have hs : ((|t| : ℝ) : ℂ)^2 = (t : ℂ)^2 := by exact_mod_cast sq_abs t
    rw [hs]
    congr 1
    norm_num
    ring
  have H := stdGaussian_map_adjoint_isometry f
  rw [hf, hstd] at H
  exact H

/-- The linear map with columns obtained by testing all the given real sensing rows. -/
noncomputable def realSensingMap {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (a i))

/-- The real Gaussian design in Lemma 2(b) has the claimed operator-norm tail. -/
theorem real_gaussian_opNorm_tail {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d))))
      {a | 6 * Real.sqrt d < ‖realSensingMap a‖} ≤
        ENNReal.ofReal (Real.exp (-(6 / 5) * d)) := by
  let μ := Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d)))
  have h_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 1 * d := by simp
  change μ {a | 6 * Real.sqrt d < ‖realSensingMap a‖} ≤ _
  simpa using opNorm_tail_of_chiSq_directions μ (fun a => realSensingMap a) h_dim
    (fun v hv => by
      let f := fun a : Fin d → EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (fun i => ⟪a i, v⟫)
      have hf : Measurable f := by fun_prop
      have hfmap : μ.map f = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        have hpi : μ.map (fun a : Fin d → EuclideanSpace ℝ (Fin d) => fun i => ⟪a i, v⟫) =
            Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
          have hrow : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => ⟪x, v⟫) = gaussianReal 0 1 := by
            have hc : (fun x => ⟪x, v⟫) = (fun x => ⟪v, x⟫) := funext fun x => real_inner_comm v x
            rw [hc, stdGaussian_map_real_inner_unit hv]
          rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x => ⟪x, v⟫)).aemeasurable)]
          simp only [hrow]
        change μ.map (WithLp.toLp 2 ∘ (fun a => fun i => ⟪a i, v⟫)) = _
        rw [← Measure.map_map (by fun_prop) (by fun_prop), hpi, map_pi_eq_stdGaussian]
      have henergy : μ.map (fun a => ‖f a‖ ^ 2) = gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
        change μ.map ((fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) ∘ f) = _
        rw [← Measure.map_map (f := f) (g := fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2)
          (by fun_prop) hf, hfmap]
        simpa using stdGaussian_map_norm_sq (E := EuclideanSpace ℝ (Fin d)) (by simpa using hd)
      have htail := chiSq_upper_tail_le hd (t := 8) (by norm_num)
      rw [← henergy, Measure.map_apply (hf.norm.pow_const 2) measurableSet_Ici] at htail
      simpa [f, realSensingMap, Set.preimage, Set.mem_Ici, show (1 + 8 : ℝ) = 9 by norm_num] using htail)

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
