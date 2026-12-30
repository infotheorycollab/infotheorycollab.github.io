import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianSplitAlgebra
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundMoments
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundSmooth
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreMomentComparison
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.QuadraticGaussian
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianDeconvolution
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ReverseFinite
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential Weak Ent CR
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P G : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure G]

theorem half_gaussian_sum {c d : ℝ} (hp : Law (gaussV (roundOp 2) c) P)
    (hg : Law (gaussV (roundOp 1) d) G) :
    P ∗ P = G := by
  apply Measure.ext_of_charFun
  funext v
  rw [charFun_conv, round_charFun (by norm_num : 0 < (2:ℝ)) hp,
    round_charFun zero_lt_one hg, ← Complex.exp_add]
  congr 1
  norm_num <;> ring

theorem positive_add_two {J : E →ₗ[ℝ] E} (hJ : J.IsPositive) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap = J + 2 ∧ A.toLinearMap.IsPositive := by
  have htwo : (2 : E →ₗ[ℝ] E).IsPositive := by
    rw [← one_add_one_eq_two]
    exact LinearMap.isPositive_one.add LinearMap.isPositive_one
  obtain ⟨A,hA⟩ := equiv_of_strict_positive (J := J+2) fun v hv => by
    rw [LinearMap.add_apply, inner_add_right]
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · rw [real_inner_comm]
      exact hJ.2 v
    · rw [← one_add_one_eq_two, LinearMap.add_apply, inner_add_right]
      exact add_pos (real_inner_self_pos.mpr hv) (real_inner_self_pos.mpr hv)
  exact ⟨A,hA,hA.symm ▸ hJ.add htwo⟩

theorem round_equality_imp_gaussian (hc : courtade E) (hq : finiteLaw Q)
    {J : E →ₗ[ℝ] E} (hJ : fisherMatrix Q J)
    {d : ℝ} (hg : Law (gaussV (roundOp 1) d) G)
    (heq : power (Q ∗ G) = power Q * rootDet (J + 1)) :
    IsGaussian Q := by
  obtain ⟨P,c,hP,hp⟩ := round_exists E (show 0 < (2:ℝ) by norm_num)
  letI := hP
  obtain ⟨hfP,hpowP⟩ := round_exact_power (by norm_num : 0 < (2:ℝ)) hp
  obtain ⟨hbM,hbF⟩ := round_fisher_exact (by norm_num : 0 < (2:ℝ)) hp
  have hb := round_score (by norm_num : 0 < (2:ℝ)) hp
  have hmean : (∫ x, roundOp 2 x ∂P) = (0:E) := by
    rw [(roundOp 2 : E →L[ℝ] E).integral_comp_comm (first_moment hfP.2),
      (round_exact_moments (by norm_num : 0 < (2:ℝ)) hp).1, map_zero]
  have hJp := (hJ.positive hq).1
  obtain ⟨a,ha,hJa⟩ := hJ
  have hM : (roundOp 2 : E →L[ℝ] E).toLinearMap = 2 := by
    change (2:ℝ) • (1 : E →ₗ[ℝ] E) = 2
    rw [two_smul, one_add_one_eq_two]
  rw [hM] at hbF
  obtain ⟨V,hV,hVu⟩ := round_smooth Q (by norm_num : 0 < (2:ℝ)) hp
  have hscore := hV.score hVu
  obtain ⟨L,hLmom,hL⟩ := fisher_exists_of_score hscore
  have hQU := hq.conv hfP
  have hLp := (hL.positive hQU).1
  obtain ⟨T,hT,hTP⟩ := positive_add_two hJp
  obtain ⟨A,B,K,hA,hB,hAB,hK,hKB,hKP,hprod⟩ := half_variance_weights hJp hT
  obtain ⟨U,hU,hUP⟩ := positive_add_two hKP
  let F := A.toContinuousLinearMap
  let H := B.toContinuousLinearMap
  have hF : F.adjoint = F := hA.clm_adjoint_eq
  have hH : H.adjoint = H := hB.clm_adjoint_eq
  have hFH : F.adjoint + H.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [hF,hH]
    apply ContinuousLinearMap.coe_injective
    exact hAB
  have hOp : F.comp (J.toContinuousLinearMap.comp F.adjoint) +
      H.comp ((roundOp 2).comp H.adjoint) = K.toContinuousLinearMap := by
    rw [hF,hH]
    apply ContinuousLinearMap.coe_injective
    change A * (J*A) + B * ((roundOp 2 : E →L[ℝ] E).toLinearMap * B) = K
    rw [hM,hK,mul_assoc]
    congr 1
    calc
      B * (2 * B) = B * ((2:ℝ) • B) := by rw [two_mul,two_smul]
      _ = _ := by rw [mul_smul_comm]
  have hDiff (v : E) := score_moment_difference ha hb hscore F H hFH hJa hbM hLmom hmean v
  simp only [hOp] at hDiff
  have horder : (K-L).IsPositive := by
    refine ⟨hKP.isSymmetric.sub hLp.isSymmetric,fun v => ?_⟩
    change 0 ≤ ⟪(K-L) v,v⟫
    rw [real_inner_comm v ((K-L) v)]
    exact (integral_nonneg fun _ => sq_nonneg _).trans_eq (hDiff v).symm
  have h₁ := determinant_bound hc hq hfP (show fisherMatrix Q J from ⟨a,ha,hJa⟩) hbF
  have h₂ := determinant_bound hc hQU hfP hL hbF
  rw [hpowP,← hT,inv_eq_one_div] at h₁
  rw [hpowP,Measure.conv_assoc,half_gaussian_sum hp hg,inv_eq_one_div] at h₂
  have hproduct : T.toLinearMap * U.toLinearMap = (4:ℝ) • (J + 1) := by rw [hU,hprod]
  have hEq := half_variance_saturation hJp hLp hU hTP hUP horder hproduct (power_pos _) h₁ h₂ heq
  have hOpL : F.comp (J.toContinuousLinearMap.comp F.adjoint) +
      H.comp ((roundOp 2).comp H.adjoint) = L.toContinuousLinearMap := by simpa [hEq] using hOp
  have hAE := weighted_score_eq_of_moments ha hb hscore F H hFH hJa hbM hLmom hmean hOpL
  have hBK : H.comp (roundOp 2) = K.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    change B * (roundOp 2 : E →L[ℝ] E).toLinearMap = K
    rw [hM,hKB,mul_two,two_smul]
  obtain ⟨u,hu⟩ := affine_on_sum (b := fun x => F (a x)) hV.cont_grad (law_volume_ac hp)
    (H.comp (roundOp 2)) (hAE.mono fun z hz => hz.symm)
  rw [hBK] at hu
  have hsymm (x y : E) : form K.toContinuousLinearMap x y = form K.toContinuousLinearMap y x := by
    change ⟪K x,y⟫ = ⟪K y,x⟫
    exact (hKP.isSymmetric x y).trans (real_inner_comm _ _)
  have hquad := affine_potential hV hsymm hu
  obtain ⟨K',hK'⟩ := equiv_of_strict_positive (J := K) (by
    rw [← hEq]
    exact (hL.positive hQU).2)
  have hpK' : K'.toLinearMap.IsPositive := hK'.symm ▸ hKP
  have hv : Law (fun x => gaussV K'.toLinearMap.toContinuousLinearMap (V 0) x + ⟪u,x⟫) (Q ∗ P) := by
    rw [hK']
    exact hquad ▸ hV
  haveI : IsGaussian (Q ∗ P) := law_quadratic_gaussian hpK' u (V 0) hv
  haveI : IsGaussian P := by
    rw [round_scale_std (by norm_num : 0 < (2:ℝ)) hp]
    exact isGaussian_map_of_measurable (roundOp _).continuous.measurable
  exact gaussian_of_gaussian_sum (P := P)

open Lean in
run_cmd do
  for n in #[``half_gaussian_sum, ``positive_add_two, ``round_equality_imp_gaussian] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
