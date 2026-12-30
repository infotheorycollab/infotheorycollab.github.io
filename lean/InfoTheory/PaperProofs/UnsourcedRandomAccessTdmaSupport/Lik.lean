import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Model
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tilt

/-! Gaussian likelihoods, translations, isometries, and the maximum likelihood. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal
open DeletionSubstitutionLoss
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma lik_pos (a y : F) : 0 < lik a y := exp_pos _

lemma continuous_lik (a : F) : Continuous (lik a) := by unfold lik; fun_prop

lemma continuous_lik₂ : Continuous fun p : F × F => lik p.1 p.2 := by unfold lik; fun_prop

theorem integral_lik (a : F) : ∫ y, lik a y ∂stdGaussian F = 1 := Shift.likelihood_total a

theorem integrable_lik (a : F) : Integrable (lik a) (stdGaussian F) := Shift.likelihood_integrable a

lemma lik_zero (y : F) : lik (0 : F) y = 1 := by simp [lik]

lemma lik_add (a c y : F) : lik (a + c) y = lik a y * lik c (y - a) := by
  simp only [lik, ← exp_add, inner_add_left, norm_add_sq_real, inner_sub_right,
    real_inner_comm a c]
  congr 1; ring

/-- Expectation under translated noise. -/
theorem integral_shift (a : F) (g : F → ℝ) (hg : AEStronglyMeasurable g (Shift.shifted a)) :
    ∫ z, g (a + z) ∂stdGaussian F = ∫ y, lik a y * g y ∂stdGaussian F := by
  have h := Shift.shifted_integral a g
  rw [Shift.shifted_eq, integral_map (by fun_prop) (by rwa [← Shift.shifted_eq])] at h
  exact h

theorem integral_shift' (a : F) {g : F → ℝ} (hg : Measurable g) :
    ∫ z, g (a + z) ∂stdGaussian F = ∫ y, lik a y * g y ∂stdGaussian F :=
  integral_shift a g hg.aestronglyMeasurable

theorem integrable_shift (a : F) {g : F → ℝ} (hg : Measurable g) :
    Integrable (fun z => g (a + z)) (stdGaussian F) ↔
      Integrable (fun y => lik a y * g y) (stdGaussian F) := by
  have h1 : Integrable g (Shift.shifted a) ↔ Integrable (fun z => g (a + z)) (stdGaussian F) := by
    rw [Shift.shifted_eq, integrable_map_measure hg.aestronglyMeasurable (by fun_prop)]
    rfl
  rw [← h1, Shift.shifted, integrable_withDensity_iff_integrable_smul' (by
    unfold Shift.likelihood; fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Shift.lik_pos a y).le, smul_eq_mul]
  rfl

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- The coordinates of standard noise along an isometric copy of `F` are standard noise. -/
theorem map_adjoint (ι : F →ₗᵢ[ℝ] G) :
    (stdGaussian G).map (ContinuousLinearMap.adjoint ι.toContinuousLinearMap) = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  simp

variable {M : ℕ}

lemma le_maxLik (C : Fin M → F) (y : F) (m : Fin M) : lik (C m) y ≤ maxLik C y :=
  le_ciSup (f := fun m => lik (C m) y) (Set.finite_range _).bddAbove m

lemma exists_maxLik [NeZero M] (C : Fin M → F) (y : F) : ∃ m, lik (C m) y = maxLik C y :=
  exists_eq_ciSup_of_finite (f := fun m => lik (C m) y)

lemma maxLik_le [NeZero M] {C : Fin M → F} {y : F} {r : ℝ} (h : ∀ m, lik (C m) y ≤ r) :
    maxLik C y ≤ r := ciSup_le h

lemma maxLik_pos [NeZero M] (C : Fin M → F) (y : F) : 0 < maxLik C y :=
  (lik_pos _ _).trans_le (le_maxLik C y 0)

lemma maxLik_le_sum [NeZero M] (C : Fin M → F) (y : F) : maxLik C y ≤ ∑ m, lik (C m) y :=
  maxLik_le fun m => Finset.single_le_sum (f := fun m => lik (C m) y)
    (fun _ _ => (lik_pos _ _).le) (Finset.mem_univ m)

lemma continuous_maxLik_comp [NeZero M] {X : Type*} [TopologicalSpace X] {C : X → Fin M → F}
    {y : X → F} (hC : ∀ m, Continuous fun x => C x m) (hy : Continuous y) :
    Continuous fun x => maxLik (C x) (y x) := by
  have : (fun x => maxLik (C x) (y x)) = fun x =>
      Finset.univ.sup' Finset.univ_nonempty fun m => lik (C x m) (y x) := by
    funext p; rw [Finset.sup'_univ_eq_ciSup]; rfl
  rw [this]
  refine Continuous.finset_sup'_apply (f := fun m x => lik (C x m) (y x))
    Finset.univ_nonempty fun m _ => ?_
  have := hC m
  unfold lik; fun_prop

lemma continuous_maxLik [NeZero M] (C : Fin M → F) : Continuous (maxLik C) :=
  continuous_maxLik_comp (C := fun _ => C) (fun _ => continuous_const) continuous_id

lemma integrable_maxLik [NeZero M] (C : Fin M → F) : Integrable (maxLik C) (stdGaussian F) := by
  refine (integrable_finsetSum Finset.univ fun m _ => integrable_lik (C m)).mono'
    (continuous_maxLik C).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (maxLik_pos C y).le]
  exact maxLik_le_sum C y

lemma lik_isometry (ι : F →ₗᵢ[ℝ] G) (u : G) (hu : ∀ x, ⟪u, ι x⟫ = 0) (x : F) (y : G) :
    lik (u + ι x) y = lik u y * lik x (ContinuousLinearMap.adjoint ι.toContinuousLinearMap y) := by
  simp only [lik, ← exp_add, inner_add_left, norm_add_sq_real, hu, ι.norm_map,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
  congr 1; ring

lemma maxLik_isometry [NeZero M] (ι : F →ₗᵢ[ℝ] G) (u : G) (hu : ∀ x, ⟪u, ι x⟫ = 0)
    (C : Fin M → F) (y : G) :
    maxLik (fun m => u + ι (C m)) y =
      lik u y * maxLik C (ContinuousLinearMap.adjoint ι.toContinuousLinearMap y) := by
  unfold maxLik
  simp_rw [lik_isometry ι u hu]
  rw [Real.mul_iSup_of_nonneg (lik_pos _ _).le]

/-- The single-user success probability only depends on the constellation up to isometric
embeddings and a common offset orthogonal to it. -/
theorem Pc_isometry [NeZero M] (ι : F →ₗᵢ[ℝ] G) (u : G) (hu : ∀ x, ⟪u, ι x⟫ = 0) (C : Fin M → F) :
    Pc (fun m => u + ι (C m)) = Pc C := by
  unfold Pc
  congr 1
  simp_rw [maxLik_isometry ι u hu]
  have hm : Measurable fun y => maxLik C (ContinuousLinearMap.adjoint ι.toContinuousLinearMap y) :=
    ((continuous_maxLik C).comp (ContinuousLinearMap.continuous _)).measurable
  rw [← integral_shift' u hm]
  have h0 : ContinuousLinearMap.adjoint ι.toContinuousLinearMap u = 0 := by
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; simpa using hu x
  simp_rw [map_add, h0, zero_add]
  rw [← map_adjoint ι, integral_map (by fun_prop) (continuous_maxLik C).aestronglyMeasurable]
end

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
