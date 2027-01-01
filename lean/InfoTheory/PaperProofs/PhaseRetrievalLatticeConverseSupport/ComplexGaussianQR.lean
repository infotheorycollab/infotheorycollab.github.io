import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianMatrix
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DeterminantTails
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaScaling
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianQR

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Module Set
open scoped ENNReal InnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The complex projection is the same real operator after restricting scalars. -/
theorem complex_projection_eq_real {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) (x : EuclideanSpace ℂ ι) :
    (V.restrictScalars ℝ).starProjection x = V.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (V.orthogonalProjectionOnto x).property
  · intro w hw
    rw [complex_euclidean_real_inner, V.starProjection_inner_eq_zero x w (show w ∈ V from hw)]
    rfl

/-- Circular standard complex Gaussian energy in a fixed complex subspace has
    unit-rate Gamma law with shape equal to the complex dimension. -/
theorem complex_gaussian_projection_energy_law {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) (hV : 1 ≤ Module.finrank ℂ V) :
    (stdGaussian (EuclideanSpace ℂ ι)).map (fun x => ‖V.orthogonalProjectionOnto x‖ ^ 2 / 2) =
      gammaMeasure (Module.finrank ℂ V : ℝ) 1 := by
  let V₀ := V.restrictScalars ℝ
  have hdim : Module.finrank ℝ V₀ = 2 * Module.finrank ℂ V := by
    change Module.finrank ℝ V = 2 * Module.finrank ℂ V
    exact finrank_real_of_complex V
  have hR : 1 ≤ Module.finrank ℝ V₀ := by omega
  have hp : (fun x : EuclideanSpace ℂ ι => ‖V.orthogonalProjectionOnto x‖ ^ 2 / 2) =
      (fun y : ℝ => (1 / 2) * y) ∘ fun x => ‖V₀.orthogonalProjectionOnto x‖ ^ 2 := by
    funext x
    change ‖V.starProjection x‖ ^ 2 / 2 = (1 / 2) * ‖V₀.starProjection x‖ ^ 2
    rw [complex_projection_eq_real]
    ring
  rw [hp, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_projection_energy V₀ hR, hdim,
    gammaMeasure_map_pos_mul (by positivity) (by norm_num) (by norm_num)]
  push_cast
  congr 1 <;> ring

private theorem complex_qr_last_residual_law {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : n < Module.finrank ℂ (EuclideanSpace ℂ ι)) (f : Fin n → EuclideanSpace ℂ ι)
    (hf : LinearIndependent ℂ f) :
    (stdGaussian (EuclideanSpace ℂ ι)).map
      (fun x => (1 / 2) * ‖gramSchmidt ℂ (Fin.snoc f x) (Fin.last n)‖ ^ 2) =
      gammaMeasure ((Module.finrank ℂ (EuclideanSpace ℂ ι) - n : ℕ) : ℝ) 1 := by
  let V := span ℂ (range f)
  have hs (x : EuclideanSpace ℂ ι) : Fin.snoc f x '' Iio (Fin.last n) = range f := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      let j : Fin n := ⟨i, hi⟩
      have he : j.castSucc = i := Fin.ext rfl
      exact ⟨j, by rw [← he, Fin.snoc_castSucc]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by simp, by simp⟩
  have hV : finrank ℂ V = n := by
    change Set.finrank ℂ (range f) = n
    simpa using (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  have hC : finrank ℂ Vᗮ = finrank ℂ (EuclideanSpace ℂ ι) - n := by
    have H := V.finrank_add_finrank_orthogonal
    omega
  have hre (x : EuclideanSpace ℂ ι) :
      (1 / 2) * ‖gramSchmidt ℂ (Fin.snoc f x) (Fin.last n)‖ ^ 2 =
      ‖Vᗮ.orthogonalProjectionOnto x‖ ^ 2 / 2 := by
    rw [gramSchmidt_eq_starProjection_orthogonal, hs, Fin.snoc_last]
    change (1 / 2) * ‖Vᗮ.starProjection x‖ ^ 2 = ‖Vᗮ.starProjection x‖ ^ 2 / 2
    ring
  simp_rw [hre]
  rw [complex_gaussian_projection_energy_law Vᗮ (by omega), hC]

private theorem complex_unitRate_gamma_nonPos_zero {a : ℝ} : gammaMeasure a 1 (Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm, lintegral_gammaPDF_of_nonpos le_rfl]

/-- Squared complex QR residuals have independent unit-rate Gamma laws. The source
    is the real isotropic standard Gaussian and the energy is normalized by two. -/
theorem complex_qr_residuals_product_law {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : n ≤ finrank ℂ (EuclideanSpace ℂ ι)) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ ι))).map
      (fun f j => (1 / 2) * ‖gramSchmidt ℂ f j‖ ^ 2) =
      Measure.pi (fun j : Fin n => gammaMeasure ((finrank ℂ (EuclideanSpace ℂ ι) - j.val : ℕ) : ℝ) 1) := by
  let law (j : ℕ) := gammaMeasure ((finrank ℂ (EuclideanSpace ℂ ι) - j : ℕ) : ℝ) 1
  have hprob (j : ℕ) (hj : j < finrank ℂ (EuclideanSpace ℂ ι)) : IsProbabilityMeasure (law j) := by
    apply isProbabilityMeasure_gammaMeasure _ one_pos
    exact_mod_cast Nat.sub_pos_of_lt hj
  exact qr_scaled_residuals_product_law (stdGaussian (EuclideanSpace ℂ ι)) (1 / 2) law
    hprob (fun _ _ => complex_unitRate_gamma_nonPos_zero) complex_qr_last_residual_law hn

private noncomputable def normalizedComplexDet {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) (f : Fin d → EuclideanSpace ℂ ι) :=
  ‖b.toBasis.det (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • f j)‖

private theorem normalizedComplexDet_sq {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) (f : Fin d → EuclideanSpace ℂ ι) :
    normalizedComplexDet b f ^ 2 = ∏ j : Fin d, (1 / 2) * ‖gramSchmidt ℂ f j‖ ^ 2 := by
  have hscale : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [normalizedComplexDet, AlternatingMap.map_smul_univ, norm_smul, norm_prod, mul_pow,
    ← Finset.prod_pow, norm_det_eq_prod_gramSchmidt, ← Finset.prod_pow, Finset.prod_mul_distrib]
  simp only [hscale]

/-- The squared modulus of a circular Gaussian determinant has Bartlett's Gamma product law. -/
theorem complex_gaussian_det_sq_law {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) :
    (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ ι))).map
      (fun f => normalizedComplexDet b f ^ 2) =
      (Measure.pi (fun j : Fin d => gammaMeasure ((j.val + 1 : ℕ) : ℝ) 1)).map
        (fun w => ∏ j : Fin d, w j) := by
  classical
  let E := EuclideanSpace ℂ ι
  let μ : Measure (Fin d → E) := Measure.pi (fun _ => stdGaussian E)
  let reg (j : Fin d) := gammaMeasure ((j.val + 1 : ℕ) : ℝ) 1
  let rev := (Fin.revPerm : Equiv.Perm (Fin d))
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) rev
  let g (w : Fin d → ℝ) := ∏ j, w j
  let G (f : Fin d → E) (j : Fin d) := (1 / 2) * ‖gramSchmidt ℂ f j‖ ^ 2
  have hdim : finrank ℂ E = d := by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hG : Measurable G := Measurable.of_eval (fun j =>
    measurable_const.mul ((measurable_gramSchmidt_fin j).norm.pow_const 2))
  have hg : Measurable g := by fun_prop
  have hdet : (fun f : Fin d → E => normalizedComplexDet b f ^ 2) = g ∘ G :=
    funext (normalizedComplexDet_sq b)
  haveI (j : Fin d) : IsProbabilityMeasure (reg j) := isProbabilityMeasure_gammaMeasure
    (by change 0 < ((j.val + 1 : ℕ) : ℝ); positivity) one_pos
  have hLaw := complex_qr_residuals_product_law (ι := ι) (le_of_eq hdim.symm)
  rw [hdim] at hLaw
  have hreg (j : Fin d) : reg (rev j) = gammaMeasure ((d - j.val : ℕ) : ℝ) 1 := by
    have H : (rev j).val + 1 = d - j.val := by dsimp [rev, Fin.revPerm, Fin.rev]; omega
    dsimp only [reg]
    rw [H]
  have hgr : g ∘ reindex = g := by
    funext w
    have H := Equiv.prod_comp rev (fun j => reindex w j)
    simpa only [g, Function.comp_def, reindex, MeasurableEquiv.piCongrLeft_apply_apply] using H.symm
  have hLaw' : μ.map G = Measure.pi (fun j => reg (rev j)) := by
    simpa only [hreg] using hLaw
  have hreindex : (Measure.pi (fun j => reg (rev j))).map reindex = Measure.pi reg :=
    Measure.pi_map_piCongrLeft rev reg
  change μ.map (fun f => normalizedComplexDet b f ^ 2) = (Measure.pi reg).map g
  calc
    _ = (μ.map G).map g := by rw [hdet, Measure.map_map hg hG]
    _ = _ := by rw [hLaw', ← hreindex, Measure.map_map hg reindex.measurable, hgr]

/-- The inverse-moment and lower-tail inequalities for circular complex Gaussian determinants. -/
theorem complex_gaussian_det_tails {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι))
    {η : ℝ} (hη : 0 < η) :
    let μ := Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ ι))
    (∫⁻ f, ENNReal.ofReal ((normalizedComplexDet b f)⁻¹) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (3 / 2 : ℝ)) ∧
    μ {f | normalizedComplexDet b f < Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η * d / 2))) := by
  intro μ
  let E := EuclideanSpace ℂ ι
  let g (f : Fin d → E) := normalizedComplexDet b f ^ 2
  let p (w : Fin d → ℝ) := ∏ j, w j
  let law (j : Fin d) := gammaMeasure ((j.val + 1 : ℕ) : ℝ) 1
  let ν := Measure.pi law
  haveI (j : Fin d) : IsProbabilityMeasure (law j) := isProbabilityMeasure_gammaMeasure
    (by change 0 < ((j.val + 1 : ℕ) : ℝ); positivity) one_pos
  have hμ : μ.map g = ν.map p := complex_gaussian_det_sq_law b
  have hp : Measurable p := by fun_prop
  have hg : Measurable g := by
    simp only [g, normalizedComplexDet_sq]
    exact Finset.measurable_prod _ fun j _ =>
      measurable_const.mul ((measurable_gramSchmidt_fin j).norm.pow_const 2)
  have h := complex_det_product_tail hd hη
  have hpos : ∀ᵐ w ∂ν, ∀ j, 0 < w j := by
    rw [ae_all_iff]
    intro j
    have hmap := (measurePreserving_eval law j).map_eq
    have H : ∀ᵐ x ∂(ν.map (Function.eval j)), 0 < x := by
      rw [hmap, ae_iff]
      simp only [not_lt]
      change gammaMeasure ((j.val + 1 : ℕ) : ℝ) 1 (Iic 0) = 0
      exact complex_unitRate_gamma_nonPos_zero
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  constructor
  · let k (y : ℝ) := ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)))
    have hk : Measurable k := by unfold k; fun_prop
    have heq (f : Fin d → E) : (normalizedComplexDet b f)⁻¹ = (g f) ^ (-(1 / 2 : ℝ)) := by
      have H : 0 ≤ normalizedComplexDet b f := norm_nonneg _
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul H]
      norm_num [Real.rpow_neg H]
    simp_rw [heq]
    change ∫⁻ f, k (g f) ∂μ ≤ _
    rw [← lintegral_map hk hg, hμ, lintegral_map hk hp]
    exact h.1
  · let u : ℝ := Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)
    have hu : 0 ≤ u := by positivity
    have hsq : u ^ 2 = (Nat.factorial d : ℝ) * Real.exp (-(η * d)) := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (by positivity), pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    have hsplit : {f | normalizedComplexDet b f < u} = g ⁻¹' Iio (u ^ 2) := by
      ext f
      change normalizedComplexDet b f < u ↔ normalizedComplexDet b f ^ 2 < u ^ 2
      exact (sq_lt_sq₀ (show 0 ≤ normalizedComplexDet b f from norm_nonneg _) hu).symm
    change μ {f | normalizedComplexDet b f < u} ≤ _
    rw [hsplit, ← Measure.map_apply hg measurableSet_Iio, hμ, Measure.map_apply hp measurableSet_Iio, hsq]
    have hSet : p ⁻¹' Iio ((Nat.factorial d : ℝ) * Real.exp (-(η * d))) =ᵐ[ν]
        {w | (∀ j, 0 < w j) ∧ ∏ j, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} := by
      filter_upwards [hpos] with w hw
      simp [hw, p]
    rw [measure_congr hSet]
    exact h.2

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
