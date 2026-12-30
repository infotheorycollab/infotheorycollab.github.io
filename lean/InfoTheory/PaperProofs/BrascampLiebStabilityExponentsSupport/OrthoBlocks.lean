import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Geometric
import Mathlib.Probability.ConditionalProbability

/-! # Laws with independent components on an orthogonal decomposition

`S : Fin n → Submodule ℝ V` is an orthogonal family that spans `V`. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An orthogonal decomposition of `V` into finitely many subspaces. -/
structure IsDecomp {n : ℕ} (S : Fin n → Submodule ℝ V) : Prop where
  ortho : ∀ i k, i ≠ k → S i ⟂ S k
  span : ⨆ i, S i = ⊤

section Alg
variable {n : ℕ} {S : Fin n → Submodule ℝ V}

theorem coisometry_proj (K : Submodule ℝ V) :
    K.orthogonalProjectionOnto ∘L (ContinuousLinearMap.adjoint K.orthogonalProjectionOnto) =
      ContinuousLinearMap.id ℝ K := by
  rw [Submodule.adjoint_orthogonalProjectionOnto]
  ext x; simp

theorem surjective_proj (K : Submodule ℝ V) : Function.Surjective K.orthogonalProjectionOnto :=
  fun y => ⟨y, by simp⟩

theorem starProj_of_mem {K : Submodule ℝ V} {x : V} (h : x ∈ K) : K.starProjection x = x :=
  K.starProjection_eq_self_iff.mpr h

theorem starProj_of_ortho {K L : Submodule ℝ V} (h : K ⟂ L) {x : V} (hx : x ∈ L) :
    K.starProjection x = 0 := by
  rw [← starProj_of_mem hx, ← ContinuousLinearMap.comp_apply,
    h.starProjection_comp_starProjection]
  rfl

theorem IsDecomp.sum_proj (h : IsDecomp S) (x : V) : ∑ i, (S i).starProjection x = x := by
  have hO : OrthogonalFamily ℝ (fun i => S i) fun i => (S i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun i k hik => h.ortho i k hik
  exact hO.sum_projection_of_mem_iSup x (by rw [h.span]; trivial)

theorem IsDecomp.norm_sq (h : IsDecomp S) (x : V) :
    ‖x‖ ^ 2 = ∑ i, ‖(S i).orthogonalProjectionOnto x‖ ^ 2 := by
  calc ‖x‖ ^ 2 = ⟪x, ∑ i, (S i).starProjection x⟫ := by
        rw [h.sum_proj, real_inner_self_eq_norm_sq]
    _ = _ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← starProj_of_mem ((S i).starProjection_apply_mem x),
          ← (S i).inner_starProjection_left_eq_right, real_inner_self_eq_norm_sq]
        rfl

end Alg

section Meas
variable [MeasurableSpace V] [BorelSpace V] {n : ℕ} {S : Fin n → Submodule ℝ V}

/-- The components as a measurable equivalence `V ≃ ∏ S_i`. -/
def compEquiv (h : IsDecomp S) : V ≃ᵐ ∀ i, S i where
  toFun x i := (S i).orthogonalProjectionOnto x
  invFun y := ∑ i, (y i : V)
  left_inv x := h.sum_proj x
  right_inv y := by
    funext i
    refine Subtype.ext ?_
    change (S i).starProjection (∑ k, (y k : V)) = y i
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact starProj_of_mem (y i).2
    · intro k _ hk
      exact starProj_of_ortho (h.ortho i k hk.symm) (y k).2
  measurable_toFun := by
    change Measurable fun (x : V) (i : Fin n) => (S i).orthogonalProjectionOnto x
    exact measurable_pi_iff.mpr fun i => (S i).orthogonalProjectionOnto.measurable
  measurable_invFun := by
    change Measurable fun y : (∀ i, S i) => ∑ i, (y i : V)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_subtype_coe.comp (measurable_pi_apply i)

/-- The law with independent components of prescribed laws. -/
def compProd (h : IsDecomp S) (ρ : ∀ i, Measure (S i)) : Measure V :=
  (Measure.pi ρ).map (compEquiv h).symm

/-- The product of the component marginals of a law. -/
def compMarg (h : IsDecomp S) (μ : Measure V) : Measure V :=
  compProd h fun i => μ.map (S i).orthogonalProjectionOnto

variable (h : IsDecomp S)

theorem compProd_prob (ρ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    IsProbabilityMeasure (compProd h ρ) := isProb_map _ (compEquiv h).symm.measurable

theorem map_compEquiv_compProd (ρ : ∀ i, Measure (S i)) :
    (compProd h ρ).map (compEquiv h) = Measure.pi ρ := by
  unfold compProd
  rw [Measure.map_map (compEquiv h).measurable (compEquiv h).symm.measurable]
  simp

theorem map_proj_compProd (ρ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (i : Fin n) : (compProd h ρ).map (S i).orthogonalProjectionOnto = ρ i := by
  have h1 : ((S i).orthogonalProjectionOnto : V → S i) = (fun y => y i) ∘ compEquiv h := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply i) (compEquiv h).measurable,
    map_compEquiv_compProd]
  exact (measurePreserving_eval ρ i).map_eq

theorem compMarg_compProd (ρ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    compMarg h (compProd h ρ) = compProd h ρ := by
  unfold compMarg
  simp_rw [map_proj_compProd h ρ]

/-- A law whose components are independent is the product of its component marginals. -/
theorem eq_compMarg_of_iIndep {μ : Measure V} [IsProbabilityMeasure μ]
    (hi : iIndepFun (fun i => ((S i).orthogonalProjectionOnto : V → S i)) μ) :
    μ = compMarg h μ := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map
    fun i => (S i).orthogonalProjectionOnto.measurable.aemeasurable).mp hi
  unfold compMarg compProd
  rw [← h1, Measure.map_map (compEquiv h).symm.measurable
    (measurable_pi_iff.mpr fun i => (S i).orthogonalProjectionOnto.measurable)]
  have : (compEquiv h).symm ∘ (fun x i => (S i).orthogonalProjectionOnto x) = id :=
    funext (compEquiv h).symm_apply_apply
  rw [this, Measure.map_id]

theorem iIndep_compProd (ρ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    iIndepFun (fun i => ((S i).orthogonalProjectionOnto : V → S i)) (compProd h ρ) := by
  have := compProd_prob h ρ
  rw [iIndepFun_iff_map_fun_eq_pi_map
    fun i => (S i).orthogonalProjectionOnto.measurable.aemeasurable]
  simp_rw [map_proj_compProd h ρ]
  exact map_compEquiv_compProd h ρ

theorem stdGaussian_eq_compProd :
    stdGaussian V = compProd h fun i => stdGaussian (S i) := by
  have hi : iIndepFun (fun i => ((S i).orthogonalProjectionOnto : V → S i)) (stdGaussian V) := by
    refine gaussian_iIndep _ fun i k hik x y => ?_
    rw [Submodule.adjoint_orthogonalProjectionOnto, Submodule.adjoint_orthogonalProjectionOnto]
    exact Submodule.isOrtho_iff_inner_eq.mp (h.ortho i k hik) _ x.2 _ y.2
  have h1 := eq_compMarg_of_iIndep h hi
  have h2 : (fun i => (stdGaussian V).map (S i).orthogonalProjectionOnto) =
      fun i => stdGaussian (S i) :=
    funext fun i => stdGaussian_map_coisometry _ (coisometry_proj (S i))
  rw [compMarg, h2] at h1
  exact h1

/-- Pythagorean identity for product references. -/
theorem klDiv_compProd' (μ : Measure V) [IsProbabilityMeasure μ] (ρ : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (ρ i)] :
    klDiv μ (compProd h ρ) = klDiv μ (compMarg h μ) +
      ∑ i, klDiv (μ.map (S i).orthogonalProjectionOnto) (ρ i) := by
  have hp (i : Fin n) := isProb_map μ (S i).orthogonalProjectionOnto.measurable
  have := isProb_map μ (compEquiv h).measurable
  have := compProd_prob h ρ
  have h1 := compProd_prob h fun i => μ.map (S i).orthogonalProjectionOnto
  have h2 : IsProbabilityMeasure (compMarg h μ) := h1
  have hm (i : Fin n) : (μ.map (compEquiv h)).map (fun y => y i) =
      μ.map (S i).orthogonalProjectionOnto := by
    rw [Measure.map_map (measurable_pi_apply i) (compEquiv h).measurable]; rfl
  rw [← klDiv_map_equiv μ (compProd h ρ) (compEquiv h), map_compEquiv_compProd,
    klDiv_pi_eq, ← klDiv_map_equiv μ (compMarg h μ) (compEquiv h)]
  unfold compMarg
  rw [map_compEquiv_compProd]
  simp_rw [hm]

theorem isAdm_proj {μ : Measure V} (hμ : IsAdm μ) (K : Submodule ℝ V) :
    IsAdm (μ.map K.orthogonalProjectionOnto) := hμ.map_surjective _ (surjective_proj K)

/-- A product of admissible component laws is admissible. -/
theorem isAdm_compProd {ρ : ∀ i, Measure (S i)} (hρ : ∀ i, IsAdm (ρ i)) :
    IsAdm (compProd h ρ) := by
  have hp (i : Fin n) := (hρ i).prob
  have := compProd_prob h ρ
  refine isAdm_of_kl ?_ ?_
  · simp_rw [h.norm_sq]
    refine integrable_finsetSum _ fun i _ => ?_
    have h1 := (hρ i).sq
    rw [← map_proj_compProd h ρ i, integrable_map_measure (by fun_prop)
      (S i).orthogonalProjectionOnto.measurable.aemeasurable] at h1
    exact h1
  · rw [stdGaussian_eq_compProd h, klDiv_compProd', compMarg_compProd, klDiv_self, zero_add]
    simp_rw [map_proj_compProd h ρ]
    exact ENNReal.sum_ne_top.mpr fun i _ => (hρ i).kl_ne_top

/-- Conditioning a product law on a product event conditions each component. -/
theorem cond_compProd (ρ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (T : ∀ i, Set (S i)) (hT : ∀ i, MeasurableSet (T i)) (h0 : ∀ i, ρ i (T i) ≠ 0) :
    (compProd h ρ)[|⋂ i, (S i).orthogonalProjectionOnto ⁻¹' (T i)] =
      compProd h fun i => (ρ i)[|T i] := by
  have hc (i : Fin n) : IsProbabilityMeasure ((ρ i)[|T i]) := cond_isProbabilityMeasure (h0 i)
  have hset : (⋂ i, (S i).orthogonalProjectionOnto ⁻¹' (T i)) =
      compEquiv h ⁻¹' (Set.univ.pi T) := by
    ext x
    rw [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    exact Iff.rfl
  have hTm : MeasurableSet (Set.univ.pi T) := MeasurableSet.univ_pi hT
  have hpi : (Measure.pi ρ)[|Set.univ.pi T] = Measure.pi fun i => (ρ i)[|T i] := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [cond_apply hTm, Measure.pi_pi, ← Set.pi_inter_distrib, Measure.pi_pi]
    simp_rw [cond_apply (hT _)]
    rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
    intro i _ k _ _
    exact Or.inr (measure_ne_top _ _)
  ext B hB
  have hm : MeasurableSet (compEquiv h ⁻¹' (Set.univ.pi T)) := (compEquiv h).measurable hTm
  rw [hset, cond_apply hm]
  unfold compProd
  rw [← hpi, Measure.map_apply (compEquiv h).symm.measurable hm,
    Measure.map_apply (compEquiv h).symm.measurable (hm.inter hB),
    Measure.map_apply (compEquiv h).symm.measurable hB, cond_apply hTm]
  have e1 : (compEquiv h).symm ⁻¹' (compEquiv h ⁻¹' (Set.univ.pi T)) = Set.univ.pi T := by
    ext y; simp
  rw [Set.preimage_inter, e1]

end Meas
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
