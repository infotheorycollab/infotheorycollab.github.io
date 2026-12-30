import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentRepresentation
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianCharacteristic
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianRigidity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential Weak Ent
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} [IsProbabilityMeasure Q]

theorem std_moments :
    Moments (stdGaussian E) (ContinuousLinearMap.id ℝ E) := by
  have hm : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  refine moments_of_inner hm _ fun v w => ?_
  have he := covarianceBilin_apply hm v w
  rw [covarianceBilin_stdGaussian] at he
  simp only [ContinuousLinearMap.id_apply, id_eq, integral_id_stdGaussian, sub_zero] at he
  exact he.symm

theorem round_scale_std {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    Q = (stdGaussian E).map (roundOp (√m)⁻¹) := by
  apply Measure.ext_of_charFun
  funext w
  rw [round_charFun hm h]
  change _ = charFun ((stdGaussian E).map ((√m)⁻¹ • ·)) w
  rw [charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg m)), Complex.ofReal_mul, mul_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hm.le, Complex.ofReal_inv]
  congr 1
  have hn : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  field_simp
  <;> ring

theorem round_exact_moments {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    (∫ x, x ∂Q) = 0 ∧ Moments Q (roundOp m⁻¹) := by
  let T := roundOp (E := E) ((√m)⁻¹)
  have he : Q = (stdGaussian E).map T := round_scale_std hm h
  rw [he]
  constructor
  · have h₁ := integral_map (μ := stdGaussian E) T.continuous.measurable.aemeasurable
      (aestronglyMeasurable_id (μ := (stdGaussian E).map T))
    simp only [id] at h₁
    rw [h₁, T.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  have hc := mapped_covariance (stdGaussian E) std_moments T
  have ht : T.adjoint = T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (by
      intro x y
      change ⟪(√m)⁻¹ • x,y⟫ = ⟪x,(√m)⁻¹ • y⟫
      rw [real_inner_smul_left, real_inner_smul_right])
  have hu : pushedCov T (ContinuousLinearMap.id ℝ E) = roundOp m⁻¹ := by
    rw [pushedCov, ht]
    ext x
    change (√m)⁻¹ • (√m)⁻¹ • x = m⁻¹ • x
    rw [smul_smul, ← mul_inv, ← sq, Real.sq_sqrt hm.le]
  exact hu ▸ hc

theorem round_fisher_exact {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    Moments (Q.map (roundOp m)) (roundOp m) ∧
      fisherMatrix Q ((roundOp m : E →L[ℝ] E).toLinearMap) := by
  have hcov := (round_exact_moments hm h).2
  have ha : (roundOp m : E →L[ℝ] E).adjoint = roundOp m := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (by
      intro x y
      change ⟪m • x,y⟫ = ⟪x,m • y⟫
      rw [real_inner_smul_left, real_inner_smul_right])
  have hp : pushedCov (roundOp m) (roundOp m⁻¹) = (roundOp m : E →L[ℝ] E) := by
    rw [pushedCov, ha]
    ext x
    change m • m⁻¹ • m • x = m • x
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hJ := hp ▸ mapped_covariance Q hcov (roundOp m)
  exact ⟨hJ,roundOp m,round_score hm h,hJ⟩

theorem round_exact_power {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    finiteLaw Q ∧ power Q = m⁻¹ := by
  have hv := (round_exact_moments hm h).2.total
  have htrace : (∫ x, ‖x‖^2 ∂Q) = (finrank ℝ E : ℝ) / m := by
    rw [hv]
    change LinearMap.trace ℝ E (m⁻¹ • (1 : E →ₗ[ℝ] E)) = _
    rw [map_smul, LinearMap.trace_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
  obtain ⟨ha,hb,hc⟩ := h.reference
  have hz : llr Q volume =ᵐ[Q] fun x => -gaussV (roundOp m) c x := by
    filter_upwards [ha.ae_le (neg_llr hb),ha.ae_le hc] with x hx hy
    exact hx.symm.trans (congrArg Neg.neg hy)
  have hsecond := (round_energy hm h).1
  have hq : finiteLaw Q := by
    refine ⟨⟨ha,?_⟩,hsecond⟩
    refine ((integrable_const (-c)).sub (hsecond.const_mul (1/2*m))).congr ?_
    filter_upwards [hz] with x hx
    rw [hx,gaussV,round_form,real_inner_self_eq_norm_sq]
    change -c - (1/2*m)*‖x‖^2 = _
    ring
  have hi : diffEntropy volume Q = (finrank ℝ E : ℝ)/2*(log (2*π/m)+1) := by
    rw [diffEntropy,integral_congr_ae hz,integral_neg,neg_neg]
    simp_rw [gaussV,round_form,real_inner_self_eq_norm_sq,← mul_assoc]
    rw [integral_add (integrable_const _) (hq.2.const_mul (1/2*m)),
      integral_const, integral_const_mul, htrace, round_normalizer hm h]
    simp
    rw [show π / (m/2) = 2*π/m by ring]
    field_simp
    <;> ring
  refine ⟨hq,?_⟩
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  unfold power
  rw [hi, show 2/(finrank ℝ E : ℝ)*((finrank ℝ E : ℝ)/2*(log (2*π/m)+1)) =
    log (2*π/m)+1 by field_simp, exp_add, exp_log (by positivity)]
  field_simp

open Lean in
run_cmd do
  for n in #[``std_moments, ``round_scale_std, ``round_exact_moments,
      ``round_fisher_exact, ``round_exact_power] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
