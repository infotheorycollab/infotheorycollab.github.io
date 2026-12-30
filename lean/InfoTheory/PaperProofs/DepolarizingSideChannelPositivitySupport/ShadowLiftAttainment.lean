import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftOnlyIf
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Data.EReal.Basic

/-! Attainment of the generic relaxed shadowing infimum in Lemma 3. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open Set

variable {B E A : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A]

private lemma opNormLe_iff_l2 {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) {u : ℝ} (hu : 0 ≤ u) : OpNormLe T u ↔ ‖T‖ ≤ u := by
  constructor
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hu fun x => ?_
    change ‖(EuclideanSpace.equiv I ℂ).symm (T.mulVec x)‖ ≤ u * ‖x‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h x
  · intro h x
    have hop := T.l2_opNorm_mulVec ((EuclideanSpace.equiv I ℂ).symm x)
    have hx := hop.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hx
    exact hx

private abbrev ShadowOperator (B E : Type*) := Matrix (B × E) (B × E) ℂ
private abbrev ObservableMap (B E : Type*) := Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ

private def shadowLiftPairs (V : Matrix (B × E) A ℂ) :
    AffineSubspace ℝ (ShadowOperator B E × ObservableMap B E) where
  carrier := {pair | IsHermitianPreserving pair.2 ∧ SatisfiesLiftConstraints V pair.1 pair.2}
  smul_vsub_vadd_mem' r P Q R hP hQ hR := by
    change IsHermitianPreserving P.2 ∧ SatisfiesLiftConstraints V P.1 P.2 at hP
    change IsHermitianPreserving Q.2 ∧ SatisfiesLiftConstraints V Q.1 Q.2 at hQ
    change IsHermitianPreserving R.2 ∧ SatisfiesLiftConstraints V R.1 R.2 at hR
    change IsHermitianPreserving (r • (P.2 - Q.2) + R.2) ∧
      SatisfiesLiftConstraints V (r • (P.1 - Q.1) + R.1) (r • (P.2 - Q.2) + R.2)
    refine ⟨?_, ?_, ?_⟩
    · intro Y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        star_trivial, hP.1 Y, hQ.1 Y, hR.1 Y]
    · intro Y
      have hkr (M N : Matrix E E ℂ) :
          (1 : Matrix B B ℂ) ⊗ₖ (M - N) = (1 : Matrix B B ℂ) ⊗ₖ M -
            (1 : Matrix B B ℂ) ⊗ₖ N := by
        ext ⟨i, j⟩ ⟨k, l⟩
        simp [Matrix.kroneckerMap_apply, mul_sub]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.kronecker_add, Matrix.kronecker_smul, hkr, Matrix.add_mul, Matrix.sub_mul,
        Matrix.smul_mul, hP.2.1 Y, hQ.2.1 Y, hR.2.1 Y]
    · intro Y
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
        Matrix.smul_mul, hP.2.2 Y, hQ.2.2 Y, hR.2.2 Y, sub_self, smul_zero, zero_add]

private noncomputable def shadowLiftOperators (V : Matrix (B × E) A ℂ) :
    AffineSubspace ℝ (ShadowOperator B E) :=
  (shadowLiftPairs V).map AffineMap.fst

private lemma mem_shadowLiftOperators (V : Matrix (B × E) A ℂ) (T : ShadowOperator B E) :
    T ∈ shadowLiftOperators V ↔
      ∃ J : ObservableMap B E, IsHermitianPreserving J ∧ SatisfiesLiftConstraints V T J := by
  change T ∈ (shadowLiftPairs V).map AffineMap.fst ↔ _
  rw [← AffineSubspace.mem_coe, AffineSubspace.coe_map]
  constructor
  · rintro ⟨⟨T', J⟩, hJ, hT⟩
    change T' = T at hT
    subst T'
    exact ⟨J, hJ⟩
  · rintro ⟨J, hJ⟩
    exact ⟨(T, J), hJ, rfl⟩

/-- The infimum of the operator norms of admissible lift pairs.
The empty feasible set has infimum plus infinity. -/
noncomputable def genericShadowLiftInf (V : Matrix (B × E) A ℂ) : EReal :=
  sInf ((fun T : ShadowOperator B E => ((‖T‖ : ℝ) : EReal)) '' (shadowLiftOperators V : Set _))

private lemma exists_minimal_shadowLift (V : Matrix (B × E) A ℂ)
    (h : (shadowLiftOperators V : Set (ShadowOperator B E)).Nonempty) :
    ∃ T ∈ shadowLiftOperators V, ∀ S ∈ shadowLiftOperators V, ‖T‖ ≤ ‖S‖ := by
  obtain ⟨T₀, hT₀⟩ := h
  let C := Metric.closedBall (0 : ShadowOperator B E) ‖T₀‖ ∩ (shadowLiftOperators V : Set _)
  let _ : FiniteDimensional ℝ (ShadowOperator B E) :=
    FiniteDimensional.trans ℝ ℂ (ShadowOperator B E)
  have hclosed : IsClosed (shadowLiftOperators V : Set (ShadowOperator B E)) :=
    (shadowLiftOperators V).isClosed_of_finiteDimensional
  have hcompact : IsCompact C := (isCompact_closedBall _ _).inter_right hclosed
  have hT₀C : T₀ ∈ C := ⟨by simp [Metric.mem_closedBall, dist_zero_right], hT₀⟩
  obtain ⟨T, hT, hmin⟩ := hcompact.exists_isMinOn ⟨T₀, hT₀C⟩ continuous_norm.continuousOn
  refine ⟨T, hT.2, fun S hS => ?_⟩
  by_cases hball : ‖S‖ ≤ ‖T₀‖
  · exact hmin ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hball, hS⟩
  · exact (hmin hT₀C).trans (le_of_not_ge hball)

/-- For a feasible lift the real infimum of attainable bounds agrees with the
extended-real infimum of the operator norms themselves. -/
theorem genericShadowLiftInf_eq_realInf (V : Matrix (B × E) A ℂ)
    (hFeasible : ∃ T : ShadowOperator B E, ∃ J : ObservableMap B E,
      IsHermitianPreserving J ∧ SatisfiesLiftConstraints V T J) :
    genericShadowLiftInf V =
      ((sInf {u : ℝ | 0 ≤ u ∧ ∃ T : ShadowOperator B E, ∃ J : ObservableMap B E,
        IsHermitianPreserving J ∧ SatisfiesLiftConstraints V T J ∧ OpNormLe T u} : ℝ) : EReal) := by
  obtain ⟨T₀, J₀, hJ₀, hL₀⟩ := hFeasible
  obtain ⟨T, hT, hmin⟩ :=
    exists_minimal_shadowLift V ⟨T₀, (mem_shadowLiftOperators V T₀).2 ⟨J₀, hJ₀, hL₀⟩⟩
  obtain ⟨J, hJ, hL⟩ := (mem_shadowLiftOperators V T).1 hT
  have hLeastNorm : IsLeast
      ((fun S : ShadowOperator B E => ((‖S‖ : ℝ) : EReal)) '' (shadowLiftOperators V : Set _))
      (‖T‖ : ℝ) := by
    refine ⟨⟨T, hT, rfl⟩, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmin S hS)
  have hLeastBound : IsLeast {u : ℝ | 0 ≤ u ∧ ∃ S : ShadowOperator B E, ∃ K : ObservableMap B E,
      IsHermitianPreserving K ∧ SatisfiesLiftConstraints V S K ∧ OpNormLe S u} ‖T‖ := by
    refine ⟨⟨norm_nonneg _, T, J, hJ, hL, (opNormLe_iff_l2 T (norm_nonneg _)).2 le_rfl⟩, ?_⟩
    rintro u ⟨hu, S, K, hK, hLK, hNorm⟩
    exact (hmin S ((mem_shadowLiftOperators V S).2 ⟨K, hK, hLK⟩)).trans
      ((opNormLe_iff_l2 S hu).1 hNorm)
  rw [genericShadowLiftInf, hLeastNorm.isGLB.sInf_eq, hLeastBound.csInf_eq]

/-- Complete shadowing holds exactly when the generic infimal lift norm is at most one.
The implication from the infimum uses attainment of the finite-dimensional minimum. -/
theorem lem_shadow_lift_inf_le_one_iff (V : Matrix (B × E) A ℂ) :
    genericShadowLiftInf V ≤ 1 ↔
      ∃ J : ObservableMap B E, IsHermitianPreserving J ∧ IsUnbiasedLift V J ∧
        RelaxedSecondMomentBound V J 1 := by
  constructor
  · intro hInf
    by_cases hNonempty : (shadowLiftOperators V : Set (ShadowOperator B E)).Nonempty
    · obtain ⟨T, hT, hmin⟩ := exists_minimal_shadowLift V hNonempty
      have hLeast : IsLeast
          ((fun S : ShadowOperator B E => ((‖S‖ : ℝ) : EReal)) '' (shadowLiftOperators V : Set _))
          (‖T‖ : ℝ) := by
        refine ⟨⟨T, hT, rfl⟩, ?_⟩
        rintro _ ⟨S, hS, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hmin S hS)
      rw [genericShadowLiftInf, hLeast.isGLB.sInf_eq] at hInf
      have hNorm : ‖T‖ ≤ 1 := EReal.coe_le_coe_iff.mp hInf
      obtain ⟨J, hJ, hL⟩ := (mem_shadowLiftOperators V T).1 hT
      exact ⟨J, hJ, (lem_shadow_lift_iff hJ).2
        ⟨T, (opNormLe_iff_l2 T zero_le_one).2 hNorm, hL⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hNonempty
      simp only [genericShadowLiftInf, hNonempty, Set.image_empty, sInf_empty] at hInf
      exact (not_le_of_gt (EReal.coe_lt_top (1 : ℝ)) hInf).elim
  · rintro ⟨J, hJ, hunbiased, hMoment⟩
    obtain ⟨T, hT, hL⟩ := (lem_shadow_lift_iff hJ).1 ⟨hunbiased, hMoment⟩
    have hMember : ((‖T‖ : ℝ) : EReal) ∈
        (fun S : ShadowOperator B E => ((‖S‖ : ℝ) : EReal)) '' (shadowLiftOperators V : Set _) :=
      ⟨T, (mem_shadowLiftOperators V T).2 ⟨J, hJ, hL⟩, rfl⟩
    exact (sInf_le hMember).trans (EReal.coe_le_coe_iff.mpr ((opNormLe_iff_l2 T zero_le_one).1 hT))

/-- Unbiasedness on the identity gives the lower bound one, even when the
feasible set is empty. -/
theorem lem_shadow_lift_one_le_inf [Nonempty A] (V : Matrix (B × E) A ℂ) (hV : Vᴴ * V = 1) :
    1 ≤ genericShadowLiftInf V := by
  apply le_sInf
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨J, _, hL⟩ := (mem_shadowLiftOperators V T).1 hT
  have h₁ : Vᴴ * T * V = 1 := by
    have h := hL.2 1
    rwa [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hV] at h
  exact EReal.coe_le_coe_iff.mpr
    (lem_shadow_lift_norm_ge_one hV h₁ (norm_nonneg _) ((opNormLe_iff_l2 T (norm_nonneg _)).2 le_rfl))

run_cmd do
  for result in #[``genericShadowLiftInf_eq_realInf, ``lem_shadow_lift_inf_le_one_iff,
      ``lem_shadow_lift_one_le_inf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
