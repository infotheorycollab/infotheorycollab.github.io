import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ExactOrbitAndGaussianBarriers
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ProductTypicality

/-!
# Gaussian reference transfer by i.i.d. typicality

Use Theorem 1 just in dimension one. Tensor powers concentrate both inner
products and log likelihood ratios. This permits using a fixed positive
probability of success after transport, with no multiplicative loss in rate.
-/
namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InformationTheory Real Set
open scoped ENNReal InnerProductSpace Topology ProbabilityTheory NNReal
noncomputable section

private def scalar := (gaussianReal 0 1).map (EuclideanSpace.single (0 : Fin 1))

private theorem single_meas : Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → Euc 1) := by
  have he : (EuclideanSpace.single (0 : Fin 1) : ℝ → Euc 1) =
      fun x : ℝ => x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; simp [PiLp.single_apply,PiLp.smul_apply]
  rw [he]; fun_prop

private instance : IsProbabilityMeasure scalar :=
  ⟨by unfold scalar; rw [Measure.map_apply single_meas MeasurableSet.univ]; exact measure_univ⟩

private theorem scalar_pair {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hT1 : Theorem1CitedInputs) :
    ∃ Q : Measure (Euc 1 × Euc 1), IsCoupling scalar scalar Q ∧
      (∫ z, ⟪z.1,z.2⟫_ℝ ∂Q) = r ∧ klDiv Q (scalar.prod scalar) ≤ ENNReal.ofReal (gaussianRate r) := by
  have hm : (∫ x, x ∂scalar) = 0 := by
    rw [scalar,integral_map single_meas.aemeasurable (by fun_prop : Continuous (fun x : Euc 1 => x)).aestronglyMeasurable]
    have he : (EuclideanSpace.single (0 : Fin 1) : ℝ → Euc 1) =
        fun x : ℝ => x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; simp [PiLp.single_apply,PiLp.smul_apply]
    rw [he,integral_smul_const,integral_id_gaussianReal,zero_smul]
  have hs : (∫ x, ‖x‖ ^ 2 ∂scalar) = (1 : ℝ) := by
    rw [scalar,integral_map single_meas.aemeasurable (by fun_prop : Continuous (fun x : Euc 1 => ‖x‖ ^ 2)).aestronglyMeasurable]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [integral_id_gaussianReal,EuclideanSpace.single,PiLp.norm_single] using hv
  have hi : Integrable (fun x => ‖x‖ ^ 2) scalar :=
    Integrable.of_integral_ne_zero (by rw [hs]; norm_num)
  obtain ⟨Q,hQ,_,he,hk⟩ := theorem_1_single_summand_coupling_from_l2 (d := 1)
    (by decide) scalar hi hm (v := 1) zero_lt_one hr hr1 (by simpa using hs)
    (hT1.1 _ _ (by decide) hr hr1) (hT1.2 _ scalar hi _ _)
  exact ⟨Q,hQ,by simpa using he,by simpa using hk⟩

variable {n : ℕ}
private def pack (z : Fin n → Euc 1) : Euc n :=
  WithLp.toLp 2 (fun i => z i 0 / √(n : ℝ))

private theorem pack_meas : Measurable (pack (n := n)) := by unfold pack; fun_prop

private theorem pack_law (n : ℕ) : (repeats scalar n).map pack = stdGaussianEuc n := by
  let f := fun x : Euc 1 => x 0 / √(n : ℝ)
  have hm : Measurable f := by unfold f; fun_prop
  have he : scalar.map f = gaussianReal 0 ((1 / (n : ℝ)).toNNReal) := by
    rw [scalar,Measure.map_map hm single_meas]
    have hcomp : f ∘ EuclideanSpace.single (0 : Fin 1) = fun x : ℝ => x / √(n : ℝ) := by
      ext x
      simp [f]
    rw [hcomp,gaussianReal_map_div_const,zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt]
  have e := Measure.pi_map_pi (μ := fun _ : Fin n => scalar) (f := fun _ => f)
    (fun _ => hm.aemeasurable)
  simp_rw [he] at e
  unfold stdGaussianEuc repeats
  rw [← e,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private def packPair (z : Fin n → Euc 1 × Euc 1) : Euc n × Euc n :=
  (pack (fun i => (z i).1),pack (fun i => (z i).2))

private theorem pair_meas : Measurable (packPair (n := n)) := by
  unfold packPair pack; fun_prop

private theorem pack_inner (z : Fin n → Euc 1 × Euc 1) :
    ⟪(packPair z).1,(packPair z).2⟫_ℝ = (∑ i, ⟪(z i).1,(z i).2⟫_ℝ) / n := by
  simp only [packPair,pack,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    star_trivial,Fin.sum_univ_one,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem pack_coupling (Q : Measure (Euc 1 × Euc 1)) (hQ : IsCoupling scalar scalar Q) :
    IsCoupling (stdGaussianEuc n) (stdGaussianEuc n) ((repeats Q n).map packPair) := by
  have := hQ.1
  refine ⟨⟨by rw [Measure.map_apply pair_meas MeasurableSet.univ]; exact measure_univ⟩,?_,?_⟩
  · have h := Measure.pi_map_pi (μ := fun _ : Fin n => Q) (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable)
    simp_rw [hQ.2.1] at h
    rw [Measure.map_map measurable_fst pair_meas,← pack_law]
    unfold repeats
    rw [← h,Measure.map_map pack_meas (by fun_prop)]
    rfl
  · have h := Measure.pi_map_pi (μ := fun _ : Fin n => Q) (f := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)
    simp_rw [hQ.2.2] at h
    rw [Measure.map_map measurable_snd pair_meas,← pack_law]
    unfold repeats
    rw [← h,Measure.map_map pack_meas (by fun_prop)]
    rfl

private theorem pack_indep (n : ℕ) :
    (repeats (scalar.prod scalar) n).map packPair = (stdGaussianEuc n).prod (stdGaussianEuc n) := by
  rw [← pack_law,Measure.map_prod_map _ _ pack_meas pack_meas]
  unfold repeats
  rw [← pi_prod_map_eq,Measure.map_map (pack_meas.prodMap pack_meas) (by fun_prop)]
  rfl

/-- For a correlation r, testing the coupled law against the product law at
any exponent strictly above I(r) has a uniformly small additive error. -/
theorem gaussian_pair_transfer {r ε b : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (he : 0 < ε) (hb : gaussianRate r < b) (hT1 : Theorem1CitedInputs) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : Measure (Euc n × Euc n),
      IsCoupling (stdGaussianEuc n) (stdGaussianEuc n) Q ∧
      Q.real {z | ε ≤ |⟪z.1,z.2⟫_ℝ - r|} < 1 / 8 ∧
      ∀ g : Euc n × Euc n → ℝ≥0∞, Measurable g → (∀ z, g z ≤ 1) →
        (∫⁻ z, g z ∂Q) ≤ ENNReal.ofReal (exp (n*b)) *
          (∫⁻ z, g z ∂((stdGaussianEuc n).prod (stdGaussianEuc n))) + ENNReal.ofReal (1/8) := by
  obtain ⟨Q,hQ,hm,hk⟩ := scalar_pair hr hr1 hT1
  have := hQ.1
  let f := fun z : Euc 1 × Euc 1 => ⟪z.1,z.2⟫_ℝ
  have hi : Integrable f Q := Integrable.of_integral_ne_zero (hm.trans_ne hr.ne')
  have hfin := ne_of_lt (hk.trans_lt ENNReal.ofReal_lt_top)
  have hk' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_lt
    (show (ENNReal.ofReal (gaussianRate r)).toReal < b by
      have hgr : 0 ≤ gaussianRate r :=
        mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos (by nlinarith) (by nlinarith))
      rwa [ENNReal.toReal_ofReal hgr])
  filter_upwards [iid_average_tail Q (by unfold f; fun_prop) hi he (by norm_num : (0 : ℝ) < 1/8),
    iid_change_of_measure Q _ (by norm_num : (0 : ℝ) < 1/8) hfin hk'] with n ht hc
  refine ⟨_,pack_coupling Q hQ,?_,?_⟩
  · have ha : MeasurableSet {z : Euc n × Euc n | ε ≤ |⟪z.1,z.2⟫_ℝ - r|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [measureReal_def,Measure.map_apply pair_meas ha]
    simp only [Set.preimage_ofPred_eq,pack_inner,← hm]
    exact ht
  · intro g hg hg1
    rw [lintegral_map hg pair_meas,← pack_indep,lintegral_map hg pair_meas]
    exact hc (g ∘ packPair) (hg.comp pair_meas) (fun z => hg1 _)

end
open Lean in
run_cmd do
  for name in #[``gaussian_pair_transfer] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
