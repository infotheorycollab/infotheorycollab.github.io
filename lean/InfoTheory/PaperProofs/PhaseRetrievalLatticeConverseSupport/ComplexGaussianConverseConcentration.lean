import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianSensingCoordinates
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianQR
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexTypicality
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianLogDeterminant

open MeasureTheory ProbabilityTheory Matrix Set InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The complex Gaussian determinant lower tail in the exact iid matrix model. -/
theorem complex_gaussian_cartesian_det_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    stdComplexGaussianMat d d {A | A.det = 0 ∨ 2 * Real.log ‖A.det‖ <
      (d : ℝ) * Real.log d - d - η*d} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η * d / 2))) := by
  let E := EuclideanSpace ℂ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let ν : Measure (Fin d → E) := Measure.pi fun _ => stdGaussian E
  let f := @complexSensingMatrix d d
  let t := Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)
  have hf : Continuous f := by unfold f complexSensingMatrix; fun_prop
  have hdet (a : Fin d → E) : ‖(f a).det‖ =
      ‖b.toBasis.det (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • a j)‖ := by
    have ht : (f a)ᴴ = b.toBasis.toMatrix (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • a j) := by
      ext i j
      change conj ((Real.sqrt 2 : ℂ)⁻¹ * conj (a j i)) = (Real.sqrt 2 : ℂ)⁻¹ * a j i
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
    rw [Module.Basis.det_apply, ← ht, Matrix.det_conjTranspose]
    exact (Complex.norm_conj _).symm
  have hfact : 0 < (d.factorial : ℝ) := by positivity
  have ht : 0 < t := mul_pos (Real.sqrt_pos.2 hfact) (Real.exp_pos _)
  have htlog : 2 * Real.log t = Real.log (d.factorial : ℝ) - η * d := by
    change 2 * Real.log (Real.sqrt (d.factorial : ℝ) * Real.exp (-(η * d) / 2)) = _
    rw [Real.log_mul (Real.sqrt_pos.2 hfact).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hfact.le, Real.log_exp]
    ring
  have hst : (d : ℝ) * Real.log d - d ≤ Real.log (d.factorial : ℝ) := by
    have hs := Stirling.le_log_factorial_stirling (show d ≠ 0 by omega)
    have hd' : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  let S : Set (Matrix (Fin d) (Fin d) ℂ) := {A | A.det = 0 ∨ 2 * Real.log ‖A.det‖ <
    (d : ℝ) * Real.log d - d - η*d}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (continuous_id.matrix_det.measurable) measurable_const).union
      (measurableSet_lt (measurable_const.mul (Real.measurable_log.comp continuous_id.matrix_det.measurable.norm))
        measurable_const)
  have hsub : f ⁻¹' S ⊆ {a : Fin d → E |
      ‖b.toBasis.det (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • a j)‖ < t} := by
    intro a ha
    change ‖b.toBasis.det (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • a j)‖ < t
    rw [← hdet]
    by_cases hA : (f a).det = 0
    · simpa [hA] using ht
    · have ha' : 2 * Real.log ‖(f a).det‖ < (d : ℝ) * Real.log d - d - η*d :=
        ha.resolve_left hA
      apply (Real.log_lt_log_iff (norm_pos_iff.mpr hA) ht).1
      linarith
  change stdComplexGaussianMat d d S ≤ _
  have hMap : stdComplexGaussianMat d d S = ν (f ⁻¹' S) :=
    (congrArg (fun μ : Measure (Matrix (Fin d) (Fin d) ℂ) => μ S)
      (complex_gaussian_sensing_matrix_law d d).symm).trans (Measure.map_apply hf.measurable hS)
  rw [hMap]
  exact (measure_mono hsub).trans (complex_gaussian_det_tails hd b hη).2

/-- The complex sensing operator bound in the exact iid matrix model. -/
theorem complex_gaussian_cartesian_operator_tail {d : ℕ} (hd : 1 ≤ d) :
    stdComplexGaussianMat d d {A | 6*Real.sqrt d < ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤
      ENNReal.ofReal (Real.exp (-(6/5) * (2*d : ℕ))) := by
  let f := @complexSensingMatrix d d
  let S : Set (Matrix (Fin d) (Fin d) ℂ) :=
    {A | 6*Real.sqrt d < ‖A.toEuclideanLin.toContinuousLinearMap‖}
  have hf : Continuous f := by unfold f complexSensingMatrix; fun_prop
  have hLin : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => A.toEuclideanLin.toContinuousLinearMap) := by
    let E := EuclideanSpace ℂ (Fin d)
    let e : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] (E →L[ℂ] E) :=
      Matrix.toEuclideanLin.trans (LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] E) ≃ₗ[ℂ] (E →L[ℂ] E))
    exact e.toLinearMap.continuous_of_finiteDimensional
  have hS : MeasurableSet S := measurableSet_lt measurable_const hLin.norm.measurable
  have hEq (a : Fin d → EuclideanSpace ℂ (Fin d)) : (f a).toEuclideanLin.toContinuousLinearMap =
      complexSensingMap a := by
    ext1 x
    exact complex_sensing_matrix_mulVec_eq_inner a x
  change stdComplexGaussianMat d d S ≤ _
  have hMap : stdComplexGaussianMat d d S =
      (Measure.pi fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin d))) (f ⁻¹' S) :=
    (congrArg (fun μ : Measure (Matrix (Fin d) (Fin d) ℂ) => μ S)
      (complex_gaussian_sensing_matrix_law d d).symm).trans (Measure.map_apply hf.measurable hS)
  rw [hMap]
  change (Measure.pi fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin d)))
    {a | 6*Real.sqrt d < ‖(f a).toEuclideanLin.toContinuousLinearMap‖} ≤ _
  simp_rw [hEq]
  exact complex_gaussian_opNorm_tail hd

/-- The centered sensing energy conditional on a nonzero deterministic
complex signal, in the real chi-square convention of the paper. -/
theorem complex_fixed_signal_sensing_energy_law {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℂ (Fin d)) (hx : x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin d)
    (Measure.pi (fun _ : Fin d => stdGaussian E)).map
      (fun a => 2 * ‖complexSensingMap a x‖^2 / ‖x‖^2) =
      gammaMeasure (((2*d : ℕ) : ℝ)/2) (1/2) := by
  intro E
  let ν : Measure (Fin d → E) := Measure.pi fun _ => stdGaussian E
  let v : E := (‖x‖ : ℂ)⁻¹ • x
  have hpos := norm_pos_iff.mpr hx
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  let F (a : Fin d → E) : E := WithLp.toLp 2 fun i => ⟪v,a i⟫_ℂ
  have hF : Measurable F := by unfold F; fun_prop
  have hRows : ν.map (fun a : Fin d → E => fun i => ⟪v,a i⟫_ℂ) =
      Measure.pi (fun _ : Fin d => stdGaussian ℂ) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : E => ⟪v,x⟫_ℂ)).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin d => stdGaussian_map_complex_inner_unit hv)
  have hLaw : ν.map F = stdGaussian E := by
    change ν.map (WithLp.toLp 2 ∘ fun a : Fin d → E => fun i => ⟪v,a i⟫_ℂ) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hRows]
    exact stdGaussian_piLp _
  have hdim : Module.finrank ℝ E = 2*d := by
    rw [finrank_real_of_complex]
    simp [E]
  have hNorm (a : Fin d → E) : 2*‖complexSensingMap a v‖^2 = ‖F a‖^2 := by
    let z : E := WithLp.toLp 2 fun i => ⟪a i,v⟫_ℂ
    change 2*‖((Real.sqrt 2 : ℂ)⁻¹) • z‖^2 = ‖F a‖^2
    have hEq : ‖z‖^2 = ‖F a‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by
        change ‖⟪a i,v⟫_ℂ‖^2 = ‖⟪v,a i⟫_ℂ‖^2
        rw [← inner_conj_symm (a i) v, RCLike.norm_conj]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, hEq, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hRaw (a : Fin d → E) : 2*‖complexSensingMap a x‖^2/‖x‖^2 = ‖F a‖^2 := by
    rw [← hNorm]
    change _ = 2*‖complexSensingMap a ((‖x‖ : ℂ)⁻¹ • x)‖^2
    rw [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg hpos.le, mul_pow, inv_pow]
    ring
  change ν.map (fun a => 2*‖complexSensingMap a x‖^2/‖x‖^2) = _
  simp_rw [hRaw]
  change ν.map ((fun z : E => ‖z‖^2) ∘ F) = _
  rw [← Measure.map_map (by fun_prop) hF, hLaw, ← hdim]
  exact stdGaussian_map_norm_sq (E := E) (by omega)

private theorem normSq_euclidean_complex_coordinates {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖^2 = complexEnergy x.ofLp := EuclideanSpace.norm_sq_eq _

/-- The Cartesian signal norm tail used for the complex decoding geometry. -/
theorem complex_gaussian_cartesian_signal_tail {d : ℕ} (hd : 1 ≤ d) :
    stdComplexGaussianVec d {x | 4 * (d : ℝ) < complexEnergy x} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (1 - Real.log 2))) := by
  let E := EuclideanSpace ℂ (Fin d)
  let f (x : E) := fun j => (Real.sqrt 2 : ℂ)⁻¹ * x j
  let S := {x : Fin d → ℂ | 4 * (d : ℝ) < complexEnergy x}
  have hf : Measurable f := by unfold f E; fun_prop
  have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
  have hS : MeasurableSet S := measurableSet_lt measurable_const hE
  have hsub : f ⁻¹' S ⊆ {w : E | ¬((d : ℝ)/2 ≤ ‖(Real.sqrt 2 : ℂ)⁻¹ • w‖^2 ∧
      ‖(Real.sqrt 2 : ℂ)⁻¹ • w‖^2 ≤ 2*d)} := by
    rintro x hx ⟨_,h⟩
    change 4 * (d : ℝ) < complexEnergy (f x) at hx
    rw [normSq_euclidean_complex_coordinates] at h
    change complexEnergy (f x) ≤ _ at h
    linarith
  change stdComplexGaussianVec d S ≤ _
  rw [← complex_gaussian_signal_matrix_coordinates d, Measure.map_apply hf hS]
  exact (measure_mono hsub).trans (complex_gaussian_signal_typical_tail hd)

set_option maxHeartbeats 600000 in
/-- Actual complex Gaussian sensing energy concentrates around the signal
energy at the likelihood-comparison scale, in iid matrix coordinates. -/
theorem complex_gaussian_cartesian_square_energy_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη : 0 < η) (hη₂ : η ≤ 2) :
    ((stdComplexGaussianMat d d).prod (stdComplexGaussianVec d))
      {p | η*(d : ℝ) < |complexEnergy (p.1 *ᵥ p.2)/(d : ℝ) - complexEnergy p.2|} ≤
      (ENNReal.ofReal (Real.exp (-(d : ℝ) / 8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (1 - Real.log 2)))) +
          ENNReal.ofReal (2*Real.exp (-(((2*d : ℕ) : ℝ)*(η/2)^2/8))) := by
  let E := EuclideanSpace ℂ (Fin d)
  let μ := stdGaussian E
  let ν : Measure (Fin d → E) := Measure.pi fun _ => stdGaussian E
  let u (x : E) := (Real.sqrt 2 : ℂ)⁻¹ • x
  let Z (p : E × (Fin d → E)) := ‖complexSensingMap p.2 (u p.1)‖^2/(d : ℝ) - ‖u p.1‖^2
  let S := {p : E × (Fin d → E) | η*(d : ℝ) < |Z p|}
  let B := {x : E | 2 * (d : ℝ) < ‖u x‖^2}
  let T := {p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) |
    η*(d : ℝ) < |complexEnergy (p.1 *ᵥ p.2)/(d : ℝ) - complexEnergy p.2|}
  let fA := @complexSensingMatrix d d
  let fx (x : E) := (u x).ofLp
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : Measurable fA := by unfold fA complexSensingMatrix; fun_prop
  have hx : Measurable fx := by unfold fx u E; fun_prop
  have hMPA : MeasurePreserving fA ν (stdComplexGaussianMat d d) :=
    ⟨hA, complex_gaussian_sensing_matrix_law d d⟩
  have hMPx : MeasurePreserving fx μ (stdComplexGaussianVec d) :=
    ⟨hx, complex_gaussian_signal_matrix_coordinates d⟩
  have hMP : MeasurePreserving (fun p : E × (Fin d → E) => (fA p.2, fx p.1))
      (μ.prod ν) ((stdComplexGaussianMat d d).prod (stdComplexGaussianVec d)) :=
    (hMPA.prod hMPx).comp (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  have hT : MeasurableSet T := by
    have hMul : Measurable (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) => p.1 *ᵥ p.2) := by
      change Measurable (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) =>
        fun j => ∑ i, p.1 j i * p.2 i)
      fun_prop
    have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((hE.comp hMul).div_const _).sub (hE.comp measurable_snd)))
  have hEq : S = (fun p : E × (Fin d → E) => (fA p.2, fx p.1)) ⁻¹' T := by
    ext p
    have hEnergy (z : Fin d → ℂ) : complexEnergy z = ‖(WithLp.toLp 2 z : E)‖^2 :=
      (normSq_euclidean_complex_coordinates (WithLp.toLp 2 z)).symm
    have hAq : complexEnergy (fA p.2 *ᵥ fx p.1) = ‖complexSensingMap p.2 (u p.1)‖^2 := by
      rw [hEnergy, complex_sensing_matrix_mulVec_eq_inner]
    have hxq : complexEnergy (fx p.1) = ‖u p.1‖^2 := (normSq_euclidean_complex_coordinates _).symm
    change η*(d : ℝ) < |Z p| ↔ η*(d : ℝ) < |complexEnergy (fA p.2 *ᵥ fx p.1)/(d : ℝ) -
      complexEnergy (fx p.1)|
    rw [hAq,hxq]
  have hS : MeasurableSet S := hEq ▸ hT.preimage hMP.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by unfold u; fun_prop)
  have hμ : μ B ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 8)) +
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (1 - Real.log 2))) := by
    refine (measure_mono (show B ⊆ {w : E | ¬((d : ℝ)/2 ≤ ‖u w‖^2 ∧ ‖u w‖^2 ≤ 2*d)} from ?_)).trans
      (complex_gaussian_signal_typical_tail hd)
    rintro w hw ⟨_,hle⟩
    exact (not_lt_of_ge hle) hw
  have hSec (x : E) (hx : x ∉ B) : ν (Prod.mk x ⁻¹' S) ≤
      ENNReal.ofReal (2*Real.exp (-(((2*d : ℕ) : ℝ)*(η/2)^2/8))) := by
    by_cases h0 : u x = 0
    · have hZero : Prod.mk x ⁻¹' S = ∅ := by
        ext a
        simp [S,Z,h0, not_lt_of_ge (mul_nonneg hη.le hdR.le)]
      simp [hZero]
    let F (a : Fin d → E) := 2*‖complexSensingMap a (u x)‖^2/‖u x‖^2
    let W := {z : ℝ | (η/2)*((2*d : ℕ) : ℝ) < |z - ((2*d : ℕ) : ℝ)|}
    have hF : Measurable F := by
      have hEval : Measurable (fun A : Matrix (Fin d) (Fin d) ℂ => A *ᵥ fx x) := by
        change Measurable (fun A : Matrix (Fin d) (Fin d) ℂ => fun j => ∑ i, A j i * fx x i)
        fun_prop
      have hLp : Measurable (WithLp.toLp 2 : (Fin d → ℂ) → E) := by fun_prop
      have H : Measurable (fun a => (WithLp.toLp 2 (fA a *ᵥ fx x) : E)) := hLp.comp (hEval.comp hA)
      have HH : Measurable (fun a : Fin d → E => 2 *
          ‖(WithLp.toLp 2 (fA a *ᵥ fx x) : E)‖^2 / ‖u x‖^2) :=
        ((H.norm.pow_const 2).const_mul 2).div_const (‖u x‖^2)
      simpa only [F, fA, fx, complex_sensing_matrix_mulVec_eq_inner] using HH
    have hW : MeasurableSet W := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub_const _))
    have hsub : Prod.mk x ⁻¹' S ⊆ F ⁻¹' W := by
      intro a ha
      change η*(d : ℝ) < |‖complexSensingMap a (u x)‖^2/(d : ℝ) - ‖u x‖^2| at ha
      have hn : 0 < ‖u x‖ := norm_pos_iff.mpr h0
      have he : ‖complexSensingMap a (u x)‖^2/(d : ℝ) - ‖u x‖^2 =
          (‖u x‖^2/(2*(d : ℝ))) * (F a - 2*(d : ℝ)) := by
        unfold F
        field_simp
      rw [he, abs_mul, abs_of_nonneg (by positivity)] at ha
      have hfactor : ‖u x‖^2/(2*(d : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (le_of_not_gt hx)
      change (η/2)*((2*d : ℕ) : ℝ) < |F a - ((2*d : ℕ) : ℝ)|
      push_cast
      linarith only [ha, mul_le_mul_of_nonneg_right hfactor (abs_nonneg (F a - 2*(d : ℝ)))]
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hF hW, complex_fixed_signal_sensing_energy_law hd (u x) h0]
    exact chiSq_two_sided_tail_le (n := 2*d) (by omega) (by linarith) (by linarith)
  change ((stdComplexGaussianMat d d).prod (stdComplexGaussianVec d)) T ≤ _
  rw [← hMP.measure_preimage hT.nullMeasurableSet, ← hEq]
  exact (product_event_le_bad_add_conditional μ ν hS hB hSec).trans (add_le_add_left hμ _)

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
