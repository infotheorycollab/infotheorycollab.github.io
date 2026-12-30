import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Energy
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An orthogonal change of coordinates on each row, used for Proposition 1(a).
The row `(z_i/σ, (X_ij)_{j ∈ S})` is mapped to `(y_i/√K, h_i)` with independent standard
normal coordinates. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

/-- Standard normal coordinates over a finite index type. -/
abbrev stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Independent rows of independent standard normals, as a law over pairs of indices. -/
theorem curry_stdPi (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) (stdPi (ι × κ))
      (Measure.pi fun _ : ι => stdPi κ) := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (ι := ι) (κ := κ) (X := ℝ) (fun _ _ => gaussianReal 0 1)
  simpa only [Measure.infinitePi_eq_pi] using h

/-- Transposing a matrix of independent standard normals preserves its law. -/
theorem transpose_stdPi (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun (x : ι → κ → ℝ) j i => x i j) (Measure.pi fun _ : ι => stdPi κ)
      (Measure.pi fun _ : κ => stdPi ι) := by
  have h1 := (curry_stdPi ι κ).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : κ × ι => gaussianReal 0 1) (Equiv.prodComm ι κ)
  have h3 := curry_stdPi κ ι
  have h := h3.comp (h2.comp h1)
  have he : (MeasurableEquiv.curry κ ι ℝ) ∘
      ((MeasurableEquiv.piCongrLeft (fun _ : κ × ι => ℝ) (Equiv.prodComm ι κ)) ∘
        (MeasurableEquiv.curry ι κ ℝ).symm) = fun (x : ι → κ → ℝ) j i => x i j := by
    funext x j i
    rfl
  rw [he] at h
  exact h

/-! ### The row map -/

section Row
variable {J : Type*} [Fintype J]

/-- The reflection of a row: the first coordinate becomes `(σ w + Σ x_j)/q`. -/
def rowRotate (σ q : ℝ) (v : Option J → ℝ) : Option J → ℝ := fun o =>
  match o with
  | none => (σ * v none + ∑ j, v (some j)) / q
  | some j => v (some j) - (σ * v none + ∑ i, v (some i) + q * v none) / (q * (q + σ))

theorem rowRotate_sq {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hqq : q^2 = Fintype.card J + σ^2)
    (v : Option J → ℝ) : ∑ o, rowRotate σ q v o ^ 2 = ∑ o, v o ^ 2 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [rowRotate]
  set s := ∑ j, v (some j) with hs
  set w := v none
  set c := (σ * w + s + q * w) / (q * (q + σ)) with hc
  have h1 : ∑ j, (v (some j) - c)^2 = ∑ j, v (some j)^2 - 2*c*s + Fintype.card J * c^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hs, mul_sum]
    congr 2
    exact sum_congr rfl fun j _ => by ring
  have h2 : (Fintype.card J : ℝ) = (q-σ)*(q+σ) := by nlinarith
  have h3 : q + σ ≠ 0 := by positivity
  rw [h1, h2, hc]
  field_simp
  ring

/-- The rotation as a linear isometry of Euclidean space. -/
def rowIsometry {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hqq : q^2 = Fintype.card J + σ^2) :
    EuclideanSpace ℝ (Option J) →ₗᵢ[ℝ] EuclideanSpace ℝ (Option J) where
  toFun v := WithLp.toLp 2 (rowRotate σ q (WithLp.ofLp v))
  map_add' u v := by
    ext o
    cases o <;> simp [rowRotate, sum_add_distrib] <;> ring
  map_smul' c v := by
    ext o
    cases o <;> simp [rowRotate, ← mul_sum] <;> ring
  norm_map' v := by
    change ‖(WithLp.toLp 2 (rowRotate σ q (WithLp.ofLp v)) : EuclideanSpace ℝ (Option J))‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa using rowRotate_sq hσ hq hqq (WithLp.ofLp v)

theorem measurable_rowRotate (σ q : ℝ) : Measurable (rowRotate (J := J) σ q) := by
  refine measurable_pi_iff.mpr fun o => ?_
  cases o <;> simp only [rowRotate] <;> fun_prop

theorem rowRotate_preserving {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqq : q^2 = Fintype.card J + σ^2) :
    MeasurePreserving (rowRotate (J := J) σ q) (stdPi (Option J)) (stdPi (Option J)) := by
  refine ⟨measurable_rowRotate σ q, ?_⟩
  let e := (rowIsometry hσ hq hqq).toLinearIsometryEquiv rfl
  have h := stdGaussian_map e
  rw [← map_pi_eq_stdGaussian] at h
  have hm1 : Measurable (WithLp.toLp 2 : (Option J → ℝ) → EuclideanSpace ℝ (Option J)) := by fun_prop
  have hm2 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Option J) → (Option J → ℝ)) := by fun_prop
  have h2 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Option J) → (Option J → ℝ))) h
  rw [Measure.map_map e.continuous.measurable hm1, Measure.map_map hm2 (e.continuous.measurable.comp hm1),
    Measure.map_map hm2 hm1] at h2
  have e1 : (WithLp.ofLp ∘ ⇑e ∘ WithLp.toLp 2) = rowRotate (J := J) σ q := by funext v; rfl
  have e2 : (WithLp.ofLp ∘ WithLp.toLp 2 : (Option J → ℝ) → (Option J → ℝ)) = id := by funext v; rfl
  rw [e1, e2, Measure.map_id] at h2
  exact h2

end Row

/-! ### Splitting a matrix with `Option`-indexed columns -/

section Split
variable {n : ℕ} {J : Type*} [Fintype J]

/-- Join a matrix and one extra column. -/
def joinColumn (q : (Fin n → J → ℝ) × (Fin n → ℝ)) : Fin n → Option J → ℝ := fun i o =>
  match o with
  | none => q.2 i
  | some j => q.1 i j

theorem joinColumn_preserving : MeasurePreserving (joinColumn (n := n) (J := J))
    ((Measure.pi fun _ : Fin n => stdPi J).prod (gaussianRows n))
    (Measure.pi fun _ : Fin n => stdPi (Option J)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (J → ℝ) ℝ (Fin n)
    (fun _ => stdPi J) (fun _ => gaussianReal 0 1)).symm
  have hrow : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : Option J => ℝ)).symm
      ((stdPi J).prod (gaussianReal 0 1)) (stdPi (Option J)) :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ : Option J => gaussianReal 0 1)⟩
  have h2 := measurePreserving_pi (fun _ : Fin n => (stdPi J).prod (gaussianReal 0 1))
    (fun _ : Fin n => stdPi (Option J)) (fun _ => hrow)
  have h := h2.comp h1
  have he : (fun (a : Fin n → (J → ℝ) × ℝ) i => (MeasurableEquiv.piOptionEquivProd
      (fun _ : Option J => ℝ)).symm (a i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow (J → ℝ) ℝ (Fin n)).symm = joinColumn (n := n) (J := J) := by
    funext q i o
    cases o <;> rfl
  rw [he] at h
  exact h

/-- Split off the distinguished column. -/
def splitColumn (x : Fin n → Option J → ℝ) : (Fin n → J → ℝ) × (Fin n → ℝ) :=
  (fun i j => x i (some j), fun i => x i none)

theorem splitColumn_preserving : MeasurePreserving (splitColumn (n := n) (J := J))
    (Measure.pi fun _ : Fin n => stdPi (Option J))
    ((Measure.pi fun _ : Fin n => stdPi J).prod (gaussianRows n)) := by
  have hm : Measurable (splitColumn (n := n) (J := J)) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (measurable_pi_apply (some j)).comp (measurable_pi_apply i)
    · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply none).comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  rw [← (joinColumn_preserving (n := n) (J := J)).map_eq,
    Measure.map_map hm (joinColumn_preserving (n := n) (J := J)).measurable]
  have : splitColumn ∘ joinColumn = (id : (Fin n → J → ℝ) × (Fin n → ℝ) → _) := by funext q; rfl
  rw [this, Measure.map_id]

/-- Correlations of the independent columns `H` with the direction `u/‖u‖`. -/
def directionScores (u : Fin n → ℝ) (H : Fin n → J → ℝ) : J → ℝ := fun j =>
  ∑ i, H i j * (u i / √(rowEnergy u))

/-- For a fixed nonzero direction the correlations are independent standard normals. -/
theorem directionScores_map {u : Fin n → ℝ} (hu : rowEnergy u ≠ 0) :
    (Measure.pi fun _ : Fin n => stdPi J).map (directionScores u) = stdPi J := by
  have hE : 0 < rowEnergy u := lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) hu.symm
  have hunit : ∑ i, (u i / √(rowEnergy u))^2 = 1 := by
    simp only [div_pow, sq_sqrt hE.le]
    rw [← sum_div]
    exact div_self hu
  have h1 := transpose_stdPi (Fin n) J
  have h2 := Measure.pi_map_pi (μ := fun _ : J => stdPi (Fin n))
    (f := fun _ => fun r : Fin n → ℝ => ∑ i, r i * (u i / √(rowEnergy u)))
    (fun _ => (measurable_dot _).aemeasurable)
  simp_rw [map_dot_unit hunit] at h2
  have hm : Measurable (fun (x : J → Fin n → ℝ) j => ∑ i, x j i * (u i / √(rowEnergy u))) :=
    measurable_pi_iff.mpr fun j => (measurable_dot _).comp (measurable_pi_apply j)
  rw [← h1.map_eq, Measure.map_map hm h1.measurable] at h2
  exact h2

theorem rowEnergy_ne_zero_ae (hn : 0 < n) : ∀ᵐ u ∂(gaussianRows n), rowEnergy u ≠ 0 := by
  let i : Fin n := ⟨0, hn⟩
  have h : ∀ᵐ u ∂(gaussianRows n), u i ≠ 0 := by
    have he := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
    have h0 : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
      haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact Measure.ae_ne _ _
    exact he.quasiMeasurePreserving.ae h0
  filter_upwards [h] with u hu hE
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).mp hE i (mem_univ i)
  exact hu (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem measurable_directionScores : Measurable
    (Function.uncurry (directionScores (n := n) (J := J))) := by
  refine measurable_pi_iff.mpr fun j => ?_
  unfold Function.uncurry directionScores rowEnergy
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun a : (Fin n → ℝ) × (Fin n → J → ℝ) => a.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have h2 : Measurable (fun a : (Fin n → ℝ) × (Fin n → J → ℝ) => a.1 i / √(∑ i, a.1 i ^ 2)) := by
    fun_prop
  exact h1.mul h2

/-- The direction and the correlations are independent. -/
theorem direction_independent (hn : 0 < n) :
    MeasurePreserving (fun q : (Fin n → J → ℝ) × (Fin n → ℝ) => (q.2, directionScores q.2 q.1))
      ((Measure.pi fun _ : Fin n => stdPi J).prod (gaussianRows n))
      ((gaussianRows n).prod (stdPi J)) := by
  have h1 : MeasurePreserving Prod.swap ((Measure.pi fun _ : Fin n => stdPi J).prod (gaussianRows n))
      ((gaussianRows n).prod (Measure.pi fun _ : Fin n => stdPi J)) := Measure.measurePreserving_swap
  have h2 := (MeasurePreserving.id (gaussianRows n)).skew_product
    (g := fun u H => directionScores (J := J) u H) measurable_directionScores
    (μc := Measure.pi fun _ : Fin n => stdPi J) (μd := stdPi J)
    ((rowEnergy_ne_zero_ae hn).mono fun u hu => directionScores_map hu)
  exact h2.comp h1

end Split

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
