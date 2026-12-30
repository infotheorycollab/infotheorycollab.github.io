import InfoTheory.PaperProofs.SibsonLargeOrderSupport.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Face Partition, Orthogonal Decomposition, and Intrinsic-Volume Densities

This module formalizes Section II-B of the manuscript:
* The finite Borel partition `K.FaceIdx` / `K.face F` of `K` into its interior and relative
  interiors of all proper faces (for a polytope) or `{B_A^\circ, ∂B_A}` (for a ball `n ≥ 2`).
* Flat-face orthogonal decomposition `E_F = z₀ + T_F(U_F) + N_F(C_F)` via measure-preserving
  orthonormal coordinates `E k × E (n - k) ≃ E n`, proving independence of the normal cone
  on `F`, positivity of the face weight `w_F = ∫_{C_F} exp(-‖v‖^2/2) dv > 0`, and Fubini
  factorization on flat fibers.
* Spherical boundary quantities `sphereArea`, `sphereExtMass`, `w_{∂B_A}`, and `h(y)`.
* The unified local Gaussian volume `D_α(y) = (2π/α)^{k(y)/2} h(y)` and normalized kernel
  `u_α(y; μ) = f_α(y; μ) / (g(y)^α D_α(y))`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-! ### Measure-Preserving Split of `E k × E m ≃ E n` -/

/-- Measurable equivalence `(α ⊕ β → ℝ) ≃ᵐ (α → ℝ) × (β → ℝ)`. -/
def sumArrowMeasurableEquiv (α β : Type*) [Fintype α] [Fintype β] :
    (α ⊕ β → ℝ) ≃ᵐ (α → ℝ) × (β → ℝ) where
  toEquiv := Equiv.sumArrowEquivProdArrow α β ℝ
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a)
    · exact Measurable.of_eval fun b => measurable_pi_apply (Sum.inr b)
  measurable_invFun := by
    refine Measurable.of_eval fun x => ?_
    cases x with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd

lemma volume_preserving_sumArrowMeasurableEquiv (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (sumArrowMeasurableEquiv α β)
      (volume : Measure (α ⊕ β → ℝ))
      ((volume : Measure (α → ℝ)).prod (volume : Measure (β → ℝ))) := by
  refine ⟨(sumArrowMeasurableEquiv α β).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [MeasurableEquiv.map_apply]
  let p : α ⊕ β → Prop := fun x => x.isLeft
  let eL : α ≃ {x : α ⊕ β // p x} :=
    { toFun := fun a => ⟨Sum.inl a, rfl⟩
      invFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inl a, _ => a
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x with | inl a => rfl | inr b => simp [p] at hx }
  let eR : β ≃ {x : α ⊕ β // ¬ p x} :=
    { toFun := fun b => ⟨Sum.inr b, by simp [p]⟩
      invFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inr b, _ => b
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x with | inl a => simp [p] at hx | inr b => rfl }
  have hmpL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL) volume volume :=
    volume_measurePreserving_piCongrLeft _ eL
  have hmpR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR) volume volume :=
    volume_measurePreserving_piCongrLeft _ eR
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : α ⊕ β => ℝ) p
  let s' : Set ({x : α ⊕ β // p x} → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL) '' s
  let t' : Set ({x : α ⊕ β // ¬ p x} → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR) '' t
  have hs' : MeasurableSet s' :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).measurableEmbedding.measurableSet_image.mpr hs
  have ht' : MeasurableSet t' :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).measurableEmbedding.measurableSet_image.mpr ht
  have hpre : (sumArrowMeasurableEquiv α β) ⁻¹' (s ×ˢ t) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ⊕ β => ℝ) p) ⁻¹' (s' ×ˢ t') := by
    ext f
    simp only [mem_preimage, mem_prod, sumArrowMeasurableEquiv, MeasurableEquiv.coe_mk,
      MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_apply, s', t', mem_image]
    constructor
    · rintro ⟨hf1, hf2⟩
      refine ⟨⟨fun a => f (Sum.inl a), hf1, ?_⟩, ⟨fun b => f (Sum.inr b), hf2, ?_⟩⟩
      · ext ⟨x, hx⟩
        cases x with
        | inl a => rfl
        | inr b => simp [p] at hx
      · ext ⟨x, hx⟩
        cases x with
        | inl a => simp [p] at hx
        | inr b => rfl
    · rintro ⟨⟨g₁, hg₁, hge₁⟩, ⟨g₂, hg₂, hge₂⟩⟩
      constructor
      · convert hg₁ using 1
        ext a
        exact (congr_fun hge₁ ⟨Sum.inl a, rfl⟩).symm
      · convert hg₂ using 1
        ext b
        exact (congr_fun hge₂ ⟨Sum.inr b, by simp [p]⟩).symm
  rw [hpre, h1.measure_preimage (hs'.prod ht').nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  have hmL : volume s' = volume s := by
    have := hmpL.measure_preimage hs'.nullMeasurableSet
    rw [preimage_image_eq s (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).injective] at this
    exact this.symm
  have hmR : volume t' = volume t := by
    have := hmpR.measure_preimage ht'.nullMeasurableSet
    rw [preimage_image_eq t (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).injective] at this
    exact this.symm
  rw [hmL, hmR]

/-- Measure-preserving equivalence `E k × E m ≃ᵐ EuclideanSpace ℝ (Fin k ⊕ Fin m)`. -/
def prodEuclideanEquivSum (k m : ℕ) : E k × E m ≃ᵐ EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
  ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.prodCongr
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans <|
    (sumArrowMeasurableEquiv (Fin k) (Fin m)).symm.trans <|
      (MeasurableEquiv.toLp 2 (Fin k ⊕ Fin m → ℝ))

lemma measurePreserving_prodEuclideanEquivSum (k m : ℕ) :
    MeasurePreserving (prodEuclideanEquivSum k m)
      ((volume : Measure (E k)).prod (volume : Measure (E m)))
      (volume : Measure (EuclideanSpace ℝ (Fin k ⊕ Fin m))) := by
  unfold prodEuclideanEquivSum
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm)
      ((volume : Measure (E k)).prod (volume : Measure (E m)))
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin m → ℝ))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m))
  have h2 := (volume_preserving_sumArrowMeasurableEquiv (Fin k) (Fin m)).symm.comp h1
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k ⊕ Fin m)).symm.comp h2

/-- Orthogonal decomposition of `E n` along a subspace `T` and its orthogonal complement `Tᗮ`. -/
def orthoSplitEquiv {n : ℕ} (T : Submodule ℝ (E n)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ T) ⊕ Fin (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))))
      ≃ₗᵢ[ℝ] E n := by
  let bT := stdOrthonormalBasis ℝ T
  let bN := stdOrthonormalBasis ℝ (Tᗮ : Submodule ℝ (E n))
  let v : Fin (Module.finrank ℝ T) ⊕ Fin (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))) → E n :=
    Sum.elim (fun i => (bT i : E n)) (fun j => (bN j : E n))
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [v, Sum.elim_inl, Sum.inl.injEq]
        exact orthonormal_iff_ite.mp bT.orthonormal i j
      | inr j =>
        simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal (bT i).2 (bN j).2
    | inr i =>
      cases j with
      | inl j =>
        simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal (bT j).2 (bN i).2
      | inr j =>
        simp only [v, Sum.elim_inr, Sum.inr.injEq]
        exact orthonormal_iff_ite.mp bN.orthonormal i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ T) ⊕
      Fin (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n)))) = Module.finrank ℝ (E n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal T
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_cases h0 : Module.finrank ℝ (E n) = 0
    · haveI : Subsingleton (E n) := Module.finrank_zero_iff.mp h0
      exact Subsingleton.elim _ _
    · have : Nonempty (Fin (Module.finrank ℝ T) ⊕ Fin (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n)))) := by
        rw [← Fintype.card_pos_iff, hcard]
        exact Nat.pos_of_ne_zero h0
      exact horth.linearIndependent.span_eq_top_of_card_eq_finrank hcard
  exact (Module.Basis.toOrthonormalBasis (Module.Basis.mk horth.linearIndependent (top_le_iff.mpr hspan))
    (by simpa [Module.Basis.coe_mk] using horth)).repr.symm

/-- Tangent isometric embedding `E (dim T) →ₗᵢ[ℝ] E n` with range `T`. -/
def tangentMap {n : ℕ} (T : Submodule ℝ (E n)) : E (Module.finrank ℝ T) →ₗᵢ[ℝ] E n :=
  T.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ T).repr.symm.toLinearIsometry

/-- Normal isometric embedding `E (dim Tᗮ) →ₗᵢ[ℝ] E n` with range `Tᗮ`. -/
def normalMap {n : ℕ} (T : Submodule ℝ (E n)) :
    E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))) →ₗᵢ[ℝ] E n :=
  (Tᗮ : Submodule ℝ (E n)).subtypeₗᵢ.comp
    (stdOrthonormalBasis ℝ (Tᗮ : Submodule ℝ (E n))).repr.symm.toLinearIsometry

lemma tangentMap_mem {n : ℕ} (T : Submodule ℝ (E n)) (u : E (Module.finrank ℝ T)) :
    tangentMap T u ∈ T :=
  ((stdOrthonormalBasis ℝ T).repr.symm u).2

lemma normalMap_mem {n : ℕ} (T : Submodule ℝ (E n))
    (v : E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n)))) :
    normalMap T v ∈ Tᗮ :=
  ((stdOrthonormalBasis ℝ (Tᗮ : Submodule ℝ (E n))).repr.symm v).2

lemma orthoSplitEquiv_comp_prod {n : ℕ} (T : Submodule ℝ (E n))
    (p : E (Module.finrank ℝ T) × E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n)))) :
    orthoSplitEquiv T (prodEuclideanEquivSum _ _ p) = tangentMap T p.1 + normalMap T p.2 := by
  unfold orthoSplitEquiv tangentMap normalMap prodEuclideanEquivSum
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp,
    Submodule.coe_subtypeₗᵢ, Function.comp_apply, ← OrthonormalBasis.sum_repr_symm,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Module.Basis.coe_toOrthonormalBasis,
    Module.Basis.coe_mk, Submodule.coe_subtype]
  rw [Submodule.coe_sum, Submodule.coe_sum]
  rfl

lemma measurePreserving_orthoSplit {n : ℕ} (T : Submodule ℝ (E n)) (z₀ : E n) :
    MeasurePreserving
      (fun p : E (Module.finrank ℝ T) × E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))) =>
        z₀ + tangentMap T p.1 + normalMap T p.2)
      ((volume : Measure (E (Module.finrank ℝ T))).prod
        (volume : Measure (E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))))))
      (volume : Measure (E n)) := by
  have h1 : MeasurePreserving
      (fun p => orthoSplitEquiv T (prodEuclideanEquivSum _ _ p))
      ((volume : Measure (E (Module.finrank ℝ T))).prod
        (volume : Measure (E (Module.finrank ℝ (Tᗮ : Submodule ℝ (E n))))))
      (volume : Measure (E n)) :=
    (orthoSplitEquiv T).measurePreserving.comp (measurePreserving_prodEuclideanEquivSum _ _)
  have h2 := (measurePreserving_add_left (volume : Measure (E n)) z₀).comp h1
  convert h2 using 1
  ext p
  simp [orthoSplitEquiv_comp_prod, add_assoc]

/-! ### Polytope Face Partition -/

namespace PolytopeData

variable {n : ℕ} (P : PolytopeData n)

/-- The relatively open face corresponding to active constraint set `J ⊆ Fin P.m`. -/
def faceSet (J : Finset (Fin P.m)) : Set (E n) :=
  {x ∈ P.toSet | (∀ i ∈ J, inner ℝ (P.a i) x = P.b i) ∧ (∀ i ∉ J, inner ℝ (P.a i) x < P.b i)}

/-- The active constraint set of a point `x ∈ P.toSet`. -/
def activeSet (x : E n) : Finset (Fin P.m) :=
  Finset.univ.filter fun i => inner ℝ (P.a i) x = P.b i

lemma mem_faceSet_activeSet {x : E n} (hx : x ∈ P.toSet) :
    x ∈ P.faceSet (P.activeSet x) := by
  refine ⟨hx, ?_, ?_⟩
  · intro i hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  · intro i hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact lt_of_le_of_ne (hx i) hi

lemma faceSet_disjoint {J₁ J₂ : Finset (Fin P.m)} (hne : J₁ ≠ J₂) :
    Disjoint (P.faceSet J₁) (P.faceSet J₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  constructor
  · intro hi
    by_contra hni
    linarith [hx₁.2.1 i hi, hx₂.2.2 i hni]
  · intro hi
    by_contra hni
    linarith [hx₂.2.1 i hi, hx₁.2.2 i hni]

lemma faceSet_measurable (J : Finset (Fin P.m)) : MeasurableSet (P.faceSet J) := by
  have heq : P.faceSet J = P.toSet ∩
      (⋂ i ∈ (J : Set (Fin P.m)), {x : E n | inner ℝ (P.a i) x = P.b i}) ∩
      (⋂ i ∈ (J : Set (Fin P.m))ᶜ, {x : E n | inner ℝ (P.a i) x < P.b i}) := by
    ext x
    simp only [faceSet, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_coe, mem_compl_iff]
    tauto
  rw [heq]
  refine (P.isClosed.measurableSet.inter ?_).inter ?_
  · refine MeasurableSet.biInter (Finset.countable_toSet J) fun i _ => ?_
    exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  · refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
    exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

/-- Tangent subspace `T_J = {u : ∀ i ∈ J, ⟨a_i, u⟩ = 0}` of the face `J`. -/
def tangentSubspace (J : Finset (Fin P.m)) : Submodule ℝ (E n) :=
  (Submodule.span ℝ (P.a '' (J : Set (Fin P.m))))ᗮ

lemma mem_tangentSubspace_iff (J : Finset (Fin P.m)) (u : E n) :
    u ∈ P.tangentSubspace J ↔ ∀ i ∈ J, inner ℝ (P.a i) u = 0 := by
  rw [tangentSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h i hi
    exact h (P.a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h v hv
    refine Submodule.span_induction (fun w hw => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hv
    rcases hw with ⟨i, hi, rfl⟩
    exact h i hi

lemma sub_mem_tangentSubspace {J : Finset (Fin P.m)} {z₁ z₂ : E n}
    (hz₁ : z₁ ∈ P.faceSet J) (hz₂ : z₂ ∈ P.faceSet J) :
    z₁ - z₂ ∈ P.tangentSubspace J := by
  rw [mem_tangentSubspace_iff]
  intro i hi
  rw [inner_sub_right, hz₁.2.1 i hi, hz₂.2.1 i hi, sub_self]

/-- Every point `z ∈ faceSet J` has a neighborhood in `z + T_J` contained in `faceSet J`. -/
lemma exists_ball_tangent_subset {J : Finset (Fin P.m)} {z : E n} (hz : z ∈ P.faceSet J) :
    ∃ r > 0, ∀ u ∈ P.tangentSubspace J, ‖u‖ < r → z + u ∈ P.faceSet J := by
  have hopen : IsOpen {x : E n | ∀ i ∉ J, inner ℝ (P.a i) x < P.b i} := by
    have : {x : E n | ∀ i ∉ J, inner ℝ (P.a i) x < P.b i} =
        ⋂ i ∈ (Finset.univ \ J : Finset (Fin P.m)), {x : E n | inner ℝ (P.a i) x < P.b i} := by
      ext x; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hz_mem : z ∈ {x : E n | ∀ i ∉ J, inner ℝ (P.a i) x < P.b i} := hz.2.2
  rcases Metric.isOpen_iff.mp hopen z hz_mem with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun u hu hnorm => ?_⟩
  have hlt : ∀ i ∉ J, inner ℝ (P.a i) (z + u) < P.b i := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  have heq : ∀ i ∈ J, inner ℝ (P.a i) (z + u) = P.b i := by
    intro i hi
    rw [inner_add_right, hz.2.1 i hi, (P.mem_tangentSubspace_iff J u).mp hu i hi, add_zero]
  refine ⟨fun i => ?_, heq, hlt⟩
  by_cases hi : i ∈ J
  · exact (heq i hi).le
  · exact (hlt i hi).le

/-- Outward normal cone `N_K(z)` for `z ∈ faceSet J`, independent of `z`. -/
def normalCone (J : Finset (Fin P.m)) : Set (E n) :=
  {t : E n | t ∈ (P.tangentSubspace J)ᗮ ∧
    ∀ z ∈ P.faceSet J, ∀ x ∈ P.toSet, inner ℝ t (x - z) ≤ 0}

lemma mem_normalCone_iff {J : Finset (Fin P.m)} {z : E n} (hz : z ∈ P.faceSet J) (t : E n) :
    t ∈ P.normalCone J ↔ ∀ x ∈ P.toSet, inner ℝ t (x - z) ≤ 0 := by
  constructor
  · intro ht x hx; exact ht.2 z hz x hx
  · intro ht
    have ht_orth : t ∈ (P.tangentSubspace J)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases P.exists_ball_tangent_subset hz with ⟨r, hr, hsub⟩
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        set ε := r / (2 * ‖u‖)
        have hε : 0 < ε := by positivity
        have hεu : ε * ‖u‖ = r / 2 := by unfold ε; field_simp
        have h1 : ‖ε • u‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg hε.le, hεu]; linarith
        have h2 : ‖(-ε) • u‖ < r := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε, hεu]; linarith
        have hp := ht (z + ε • u) (hsub (ε • u) (Submodule.smul_mem _ _ hu) h1).1
        have hm := ht (z + (-ε) • u) (hsub ((-ε) • u) (Submodule.smul_mem _ _ hu) h2).1
        rw [add_sub_cancel_left, real_inner_smul_right] at hp hm
        have hle : inner ℝ t u ≤ 0 := nonpos_of_mul_nonpos_right hp hε
        have hge : 0 ≤ inner ℝ t u := by nlinarith
        rw [real_inner_comm]
        linarith
    refine ⟨ht_orth, fun z' hz' x hx => ?_⟩
    have hdiff : z - z' ∈ P.tangentSubspace J := P.sub_mem_tangentSubspace hz hz'
    have h0 : inner ℝ t (z - z') = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hdiff ht_orth
    have : inner ℝ t (x - z') = inner ℝ t (x - z) + inner ℝ t (z - z') := by
      rw [← inner_add_right]; congr 1; abel
    rw [this, h0, add_zero]
    exact ht x hx

/-- The normal cone `N_J` contains a nonempty open subset of `T_Jᗮ` (built from a basis of
`span {a_i : i ∈ J}`). -/
lemma exists_open_subset_normalCone (J : Finset (Fin P.m)) :
    ∃ U : Set (E (Module.finrank ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n)))),
      IsOpen U ∧ U.Nonempty ∧
      ∀ v ∈ U, normalMap (P.tangentSubspace J) v ∈ P.normalCone J := by
  let S : Set (E n) := P.a '' (J : Set (Fin P.m))
  have hspan_eq : Submodule.span ℝ S = (P.tangentSubspace J)ᗮ := by
    rw [tangentSubspace, Submodule.orthogonal_orthogonal]
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ S
  have hBfin : B.Finite := (Set.Finite.image P.a (Finset.finite_toSet J)).subset hBS
  let : Fintype B := hBfin.fintype
  have hB_mem : ∀ b : B, (b : E n) ∈ (P.tangentSubspace J)ᗮ := fun b => by
    rw [← hspan_eq]
    exact Submodule.subset_span (hBS b.2)
  let vB : B → ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n)) := fun b => ⟨b.1, hB_mem b⟩
  have hvB_li : LinearIndependent ℝ vB := by
    exact LinearIndependent.of_comp ((P.tangentSubspace J)ᗮ).subtype hBli
  have hvB_span : ⊤ ≤ Submodule.span ℝ (Set.range vB) := by
    intro w _
    have hw : (w : E n) ∈ Submodule.span ℝ B := by
      have : Submodule.span ℝ B = (P.tangentSubspace J)ᗮ := hBspan.trans hspan_eq
      rw [this]; exact w.2
    rw [Submodule.mem_span_range_iff_exists_fun]
    rw [Finsupp.mem_span_iff_linearCombination] at hw
    rcases hw with ⟨c, hc⟩
    refine ⟨fun b => c b, ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, vB] using hc
  let bas : Module.Basis B ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n)) :=
    Module.Basis.mk hvB_li hvB_span
  let f : E (Module.finrank ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n))) → (B → ℝ) :=
    fun v => bas.equivFun ((stdOrthonormalBasis ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n))).repr.symm v)
  have hf_cont : Continuous f := by
    refine (bas.equivFun.toLinearMap.continuous_of_finiteDimensional).comp ?_
    exact (stdOrthonormalBasis ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n))).repr.symm.continuous
  let U := {v | ∀ b : B, 0 < f v b}
  have hU_open : IsOpen U := by
    have : U = ⋂ b : B, {v | 0 < f v b} := by ext v; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun b =>
      isOpen_lt continuous_const ((continuous_apply b).comp hf_cont)
  have hU_ne : U.Nonempty := by
    let w : ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n)) := bas.equivFun.symm (fun _ => (1 : ℝ))
    refine ⟨(stdOrthonormalBasis ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n))).repr w, ?_⟩
    intro b
    simp [f, w]
  refine ⟨U, hU_open, hU_ne, fun v hv => ?_⟩
  refine ⟨normalMap_mem _ v, fun z hz x hx => ?_⟩
  let w : ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n)) :=
    (stdOrthonormalBasis ℝ ((P.tangentSubspace J)ᗮ : Submodule ℝ (E n))).repr.symm v
  have hw_eq : normalMap (P.tangentSubspace J) v = ∑ b : B, f v b • (b : E n) := by
    have h1 : w = ∑ b : B, bas.equivFun w b • bas b := (bas.sum_equivFun w).symm
    have h2 : (w : E n) = ∑ b : B, bas.equivFun w b • (bas b : E n) := by
      conv_lhs => rw [h1]
      rw [Submodule.coe_sum]
      rfl
    simpa [normalMap, w, f, bas, vB] using h2
  rw [hw_eq, sum_inner]
  refine Finset.sum_nonpos fun b _ => ?_
  rw [real_inner_smul_left]
  rcases hBS b.2 with ⟨i, hi, hbi⟩
  have hle : inner ℝ (b : E n) (x - z) ≤ 0 := by
    rw [← hbi, inner_sub_right, hz.2.1 i hi]
    linarith [hx i]
  exact mul_nonpos_of_nonneg_of_nonpos (hv b).le hle

end PolytopeData

/-! ### Unified Face Partition on `ValidSet n` -/

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-- Finite index set of the partition `F` of `K`. -/
def FaceIdx : Type :=
  match K with
  | .ball _ _ _ => Bool
  | .polytope P => {J : Finset (Fin P.m) // (P.faceSet J).Nonempty}

noncomputable instance instFintypeFaceIdx : Fintype K.FaceIdx := by
  cases K with
  | ball _ _ _ => unfold FaceIdx; infer_instance
  | polytope P =>
    unfold FaceIdx
    classical
    exact Subtype.fintype _

noncomputable instance instDecidableEqFaceIdx : DecidableEq K.FaceIdx := by
  cases K with
  | ball _ _ _ => unfold FaceIdx; infer_instance
  | polytope P => unfold FaceIdx; exact Classical.decEq _

/-- The subset `F ⊆ K` indexed by `F : K.FaceIdx`. -/
def face : K.FaceIdx → Set (E n) :=
  match K with
  | .ball A _ _ => fun b => match b with | true => Metric.sphere (0 : E n) A | false => Metric.ball (0 : E n) A
  | .polytope P => fun J => P.faceSet J.1

/-- Predicate indicating whether a face `F` is flat (every polytope face, or `B_A^\circ`). -/
def isFlat : K.FaceIdx → Prop :=
  match K with
  | .ball _ _ _ => fun b => b = false
  | .polytope _ => fun _ => True

lemma face_subset (F : K.FaceIdx) : K.face F ⊆ K.toSet := by
  cases K with
  | ball A _ _ =>
    cases F
    · exact Metric.ball_subset_closedBall
    · exact Metric.sphere_subset_closedBall
  | polytope P =>
    intro x hx; exact hx.1

lemma face_nonempty (F : K.FaceIdx) : (K.face F).Nonempty := by
  cases K with
  | ball A hA hn2 =>
    cases F
    · exact ⟨0, by simp [face, hA]⟩
    · refine ⟨A • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), ?_⟩
      simp [face, norm_smul, abs_of_pos hA]
  | polytope P => exact F.2

lemma face_measurable (F : K.FaceIdx) : MeasurableSet (K.face F) := by
  cases K with
  | ball A _ _ =>
    cases F
    · exact measurableSet_ball
    · exact Metric.isClosed_sphere.measurableSet
  | polytope P => exact P.faceSet_measurable F.1

lemma face_pairwiseDisjoint : Pairwise (Function.onFun Disjoint K.face) := by
  cases K with
  | ball A _ _ =>
    intro b₁ b₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [face, Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hx₁ hx₂
      linarith
    · simp only [face, Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hx₁ hx₂
      linarith
    · exact hne rfl
  | polytope P =>
    intro J₁ J₂ hne
    exact P.faceSet_disjoint (fun h => hne (Subtype.ext h))

lemma iUnion_face : ⋃ F : K.FaceIdx, K.face F = K.toSet := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨F, hF⟩; exact K.face_subset F hF
  · intro hx
    cases K with
    | ball A _ _ =>
      simp only [toSet, Metric.mem_closedBall, dist_zero_right] at hx
      by_cases hlt : ‖x‖ < A
      · exact ⟨false, by simpa [face] using hlt⟩
      · refine ⟨true, ?_⟩
        simp only [face, Metric.mem_sphere, dist_zero_right]
        linarith
    | polytope P =>
      have hmem := P.mem_faceSet_activeSet hx
      exact ⟨⟨P.activeSet x, ⟨x, hmem⟩⟩, hmem⟩

/-- The unique face containing `x ∈ K.toSet` (arbitrary if `x ∉ K.toSet`). -/
def faceOf (x : E n) : K.FaceIdx := by
  classical
  exact if hx : x ∈ K.toSet then
    (mem_iUnion.mp (by rw [K.iUnion_face]; exact hx)).choose
  else
    (mem_iUnion.mp (by rw [K.iUnion_face]; exact K.zero_mem)).choose

lemma mem_face_faceOf {x : E n} (hx : x ∈ K.toSet) : x ∈ K.face (K.faceOf x) := by
  classical
  unfold faceOf
  simp only [hx, ↓reduceDIte]
  exact (mem_iUnion.mp (by rw [K.iUnion_face]; exact hx)).choose_spec

lemma faceOf_eq_of_mem {F : K.FaceIdx} {x : E n} (hx : x ∈ K.face F) : K.faceOf x = F := by
  have hxK : x ∈ K.toSet := K.face_subset F hx
  have hmem := K.mem_face_faceOf hxK
  by_contra hne
  exact Set.disjoint_left.mp (K.face_pairwiseDisjoint hne) hmem hx

/-- Projection fiber `E_F = π⁻¹(F)`. -/
def fiber (F : K.FaceIdx) : Set (E n) := K.proj ⁻¹' K.face F

lemma fiber_measurable (F : K.FaceIdx) : MeasurableSet (K.fiber F) :=
  K.measurable_proj (K.face_measurable F)

lemma fiber_pairwiseDisjoint : Pairwise (Function.onFun Disjoint K.fiber) := by
  intro F₁ F₂ hne
  exact (K.face_pairwiseDisjoint hne).preimage K.proj

lemma iUnion_fiber : ⋃ F : K.FaceIdx, K.fiber F = Set.univ := by
  ext y
  simp only [mem_iUnion, fiber, mem_preimage, mem_univ, iff_true]
  exact ⟨K.faceOf (K.proj y), K.mem_face_faceOf (K.proj_mem y)⟩

lemma fiber_ball_interior {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    (ValidSet.ball A hA hn2).fiber false = Metric.ball (0 : E n) A := by
  ext y
  simp only [fiber, mem_preimage, face, Metric.mem_ball, dist_zero_right, proj_ball]
  split_ifs with hy
  · rfl
  · push Not at hy
    have hypos : 0 < ‖y‖ := lt_trans hA hy
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hA.le hypos.le),
        div_mul_cancel₀ _ hypos.ne']
    exact ⟨fun h => absurd h (lt_irrefl A), fun h => absurd h (not_lt.mpr hy.le)⟩

lemma fiber_ball_sphere {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    (ValidSet.ball A hA hn2).fiber true = {y : E n | A ≤ ‖y‖} := by
  ext y
  simp only [fiber, mem_preimage, face, Metric.mem_sphere,
    dist_zero_right, mem_ofPred_eq, proj_ball]
  split_ifs with hy
  · constructor
    · intro h; linarith
    · intro h; linarith
  · push Not at hy
    have hypos : 0 < ‖y‖ := lt_trans hA hy
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hA.le hypos.le),
        div_mul_cancel₀ _ hypos.ne']
    exact ⟨fun _ => hy.le, fun _ => rfl⟩

/-! ### Tangent Subspace, Dimension, and Face Weights -/

/-- Tangent subspace `T_F` of a face `F` (`⊤` for `B_A^\circ`, `P.tangentSubspace J` for a
polytope face, `⊤` unused for `∂B_A`). -/
def tangent : K.FaceIdx → Submodule ℝ (E n) :=
  match K with
  | .ball _ _ _ => fun _ => ⊤
  | .polytope P => fun J => P.tangentSubspace J.1

/-- Intrinsic dimension `k_F ∈ {0, ..., n}` of a face `F`. -/
def faceDim : K.FaceIdx → ℕ :=
  match K with
  | .ball _ _ _ => fun b => match b with | true => n - 1 | false => n
  | .polytope P => fun J => Module.finrank ℝ (P.tangentSubspace J.1)

lemma faceDim_eq_finrank_tangent {F : K.FaceIdx} (hF : K.isFlat F) :
    K.faceDim F = Module.finrank ℝ (K.tangent F) := by
  cases K with
  | ball A hA hn2 =>
    change F = false at hF
    subst hF
    show n = Module.finrank ℝ (⊤ : Submodule ℝ (E n))
    rw [finrank_top, finrank_euclideanSpace_fin]
  | polytope P => rfl

/-- Dimension `k(y) = k_F` for `y ∈ E_F`. -/
def dimAt (y : E n) : ℕ := K.faceDim (K.faceOf (K.proj y))

/-- Basepoint `z₀ ∈ F` for a face `F`. -/
def basePoint (F : K.FaceIdx) : E n := (K.face_nonempty F).choose

lemma basePoint_mem (F : K.FaceIdx) : K.basePoint F ∈ K.face F :=
  (K.face_nonempty F).choose_spec

/-- Tangential coordinate domain `U_F ⊆ E (dim T_F)` for a flat face `F`. -/
def flatDomain (F : K.FaceIdx) : Set (E (Module.finrank ℝ (K.tangent F))) :=
  {u | K.basePoint F + tangentMap (K.tangent F) u ∈ K.face F}

/-- Normal cone in coordinates `C_F ⊆ E (dim T_Fᗮ)` for a flat face `F`. -/
def flatNormalCoord (F : K.FaceIdx) :
    Set (E (Module.finrank ℝ ((K.tangent F)ᗮ : Submodule ℝ (E n)))) :=
  {v | ∀ x ∈ K.toSet, inner ℝ (normalMap (K.tangent F) v) (x - K.basePoint F) ≤ 0}

lemma flatDomain_isOpen {F : K.FaceIdx} (hF : K.isFlat F) : IsOpen (K.flatDomain F) := by
  cases K with
  | ball A hA hn2 =>
    change F = false at hF
    subst hF
    unfold flatDomain face
    exact Metric.isOpen_ball.preimage (continuous_const.add (tangentMap _).continuous)
  | polytope P =>
    rw [Metric.isOpen_iff]
    intro u hu
    rcases P.exists_ball_tangent_subset hu with ⟨r, hr, hsub⟩
    refine ⟨r, hr, fun u' hu' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu'
    have hadd : (ValidSet.polytope P).basePoint F + tangentMap ((ValidSet.polytope P).tangent F) u' =
        ((ValidSet.polytope P).basePoint F + tangentMap ((ValidSet.polytope P).tangent F) u) +
          tangentMap ((ValidSet.polytope P).tangent F) (u' - u) := by
      rw [map_sub]; abel
    show (ValidSet.polytope P).basePoint F + tangentMap ((ValidSet.polytope P).tangent F) u' ∈ P.faceSet F.1
    rw [hadd]
    refine hsub _ (tangentMap_mem _ _) ?_
    rw [LinearIsometry.norm_map]; exact hu'

lemma flatDomain_convex {F : K.FaceIdx} (hF : K.isFlat F) : Convex ℝ (K.flatDomain F) := by
  intro u₁ hu₁ u₂ hu₂ c d hc hd hcd
  have hcomb : K.basePoint F + tangentMap (K.tangent F) (c • u₁ + d • u₂) =
      c • (K.basePoint F + tangentMap (K.tangent F) u₁) +
      d • (K.basePoint F + tangentMap (K.tangent F) u₂) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have h1 : c • K.basePoint F + d • K.basePoint F = K.basePoint F := by
      rw [← add_smul, hcd, one_smul]
    calc K.basePoint F + (c • tangentMap (K.tangent F) u₁ + d • tangentMap (K.tangent F) u₂)
        = (c • K.basePoint F + d • K.basePoint F) +
            (c • tangentMap (K.tangent F) u₁ + d • tangentMap (K.tangent F) u₂) := by rw [h1]
      _ = (c • K.basePoint F + c • tangentMap (K.tangent F) u₁) +
            (d • K.basePoint F + d • tangentMap (K.tangent F) u₂) := by abel
  rw [flatDomain, mem_ofPred_eq, hcomb]
  cases K with
  | ball A hA hn2 =>
    change F = false at hF
    subst hF
    exact convex_ball (0 : E n) A (by simpa [flatDomain, face] using hu₁)
      (by simpa [flatDomain, face] using hu₂) hc hd hcd
  | polytope P =>
    refine ⟨P.convex hu₁.1 hu₂.1 hc hd hcd, ?_, ?_⟩
    · intro i hi
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hu₁.2.1 i hi, hu₂.2.1 i hi, ← add_mul, hcd, one_mul]
    · intro i hi
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 := hu₁.2.2 i hi
      have h2 := hu₂.2.2 i hi
      by_cases hc0 : c = 0
      · subst hc0; simp at hcd; subst hcd; simpa using h2
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        calc c * inner ℝ (P.a i) ((ValidSet.polytope P).basePoint F +
                tangentMap ((ValidSet.polytope P).tangent F) u₁) +
              d * inner ℝ (P.a i) ((ValidSet.polytope P).basePoint F +
                tangentMap ((ValidSet.polytope P).tangent F) u₂)
            < c * P.b i + d * P.b i := by nlinarith
          _ = P.b i := by rw [← add_mul, hcd, one_mul]

lemma flatDomain_nonempty (F : K.FaceIdx) : (K.flatDomain F).Nonempty :=
  ⟨0, by simp [flatDomain, K.basePoint_mem F]⟩

lemma flatNormalCoord_isClosed (F : K.FaceIdx) : IsClosed (K.flatNormalCoord F) := by
  have : K.flatNormalCoord F = ⋂ x ∈ K.toSet,
      {v | inner ℝ (normalMap (K.tangent F) v) (x - K.basePoint F) ≤ 0} := by
    ext v; simp [flatNormalCoord]
  rw [this]
  exact isClosed_biInter fun x _ =>
    isClosed_le ((normalMap (K.tangent F)).continuous.inner continuous_const) continuous_const

/-- Key geometric characterization of a flat fiber `E_F`:
`z₀ + T(u) + N(v) ∈ E_F ↔ u ∈ U_F ∧ v ∈ C_F`, and in that case `π(z₀ + T(u) + N(v)) = z₀ + T(u)`. -/
lemma mem_fiber_flat_iff {F : K.FaceIdx} (hF : K.isFlat F)
    (u : E (Module.finrank ℝ (K.tangent F)))
    (v : E (Module.finrank ℝ ((K.tangent F)ᗮ : Submodule ℝ (E n)))) :
    K.basePoint F + tangentMap (K.tangent F) u + normalMap (K.tangent F) v ∈ K.fiber F ↔
      u ∈ K.flatDomain F ∧ v ∈ K.flatNormalCoord F := by
  set y := K.basePoint F + tangentMap (K.tangent F) u + normalMap (K.tangent F) v
  set z := K.basePoint F + tangentMap (K.tangent F) u
  have hyz : y - z = normalMap (K.tangent F) v := by simp [y, z]
  constructor
  · intro hy
    have hpiF : K.proj y ∈ K.face F := hy
    have hdiffT : K.proj y - z ∈ K.tangent F := by
      have h1 : K.proj y - K.basePoint F ∈ K.tangent F := by
        cases K with
        | ball A hA hn2 =>
          change F = false at hF; subst hF; simp [tangent]
        | polytope P =>
          exact P.sub_mem_tangentSubspace hpiF ((ValidSet.polytope P).basePoint_mem F)
      have h2 : z - K.basePoint F ∈ K.tangent F := by
        simpa [z] using tangentMap_mem (K.tangent F) u
      have : K.proj y - z = (K.proj y - K.basePoint F) - (z - K.basePoint F) := by abel
      rw [this]
      exact Submodule.sub_mem _ h1 h2
    have hpi_orth : y - K.proj y ∈ (K.tangent F)ᗮ := by
      cases K with
      | ball A hA hn2 =>
        change F = false at hF; subst hF
        have hball : y ∈ Metric.ball (0 : E n) A := by
          rwa [fiber_ball_interior hA hn2] at hy
        have hproj : (ValidSet.ball A hA hn2).proj y = y :=
          (ValidSet.ball A hA hn2).proj_eq_self (Metric.ball_subset_closedBall hball)
        rw [hproj, sub_self]
        exact Submodule.zero_mem _
      | polytope P =>
        exact ((P.mem_normalCone_iff hpiF (y - (ValidSet.polytope P).proj y)).mpr
          (fun x hx => (ValidSet.polytope P).inner_sub_proj_le_zero y hx)).1
    have hdiffN : K.proj y - z ∈ (K.tangent F)ᗮ := by
      have : K.proj y - z = normalMap (K.tangent F) v - (y - K.proj y) := by
        rw [← hyz]; abel
      rw [this]
      exact Submodule.sub_mem _ (normalMap_mem _ v) hpi_orth
    have hzero : K.proj y - z = 0 := by
      have h0 : inner ℝ (K.proj y - z) (K.proj y - z) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hdiffT hdiffN
      rw [real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (K.proj y - z)])
    have hpiz : K.proj y = z := sub_eq_zero.mp hzero
    refine ⟨?_, ?_⟩
    · show z ∈ K.face F
      rw [← hpiz]; exact hpiF
    · intro x hx
      have h1 := K.inner_sub_proj_le_zero y hx
      rw [hpiz, hyz] at h1
      have h0 : inner ℝ (normalMap (K.tangent F) v) (z - K.basePoint F) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (by simpa [z] using tangentMap_mem (K.tangent F) u) (normalMap_mem _ v)
      have : inner ℝ (normalMap (K.tangent F) v) (x - K.basePoint F) =
          inner ℝ (normalMap (K.tangent F) v) (x - z) +
          inner ℝ (normalMap (K.tangent F) v) (z - K.basePoint F) := by
        rw [← inner_add_right]; congr 1; abel
      rw [this, h0, add_zero]
      exact h1
  · rintro ⟨hu, hv⟩
    have hzF : z ∈ K.face F := hu
    have hpiz : K.proj y = z := by
      rw [K.proj_eq_iff]
      refine ⟨K.face_subset F hzF, fun x hx => ?_⟩
      rw [hyz]
      have h0 : inner ℝ (normalMap (K.tangent F) v) (z - K.basePoint F) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (by simpa [z] using tangentMap_mem (K.tangent F) u) (normalMap_mem _ v)
      have : inner ℝ (normalMap (K.tangent F) v) (x - z) =
          inner ℝ (normalMap (K.tangent F) v) (x - K.basePoint F) -
          inner ℝ (normalMap (K.tangent F) v) (z - K.basePoint F) := by
        rw [← inner_sub_right]; congr 1; abel
      rw [this, h0, sub_zero]
      exact hv x hx
    rw [fiber, mem_preimage, hpiz]
    exact hzF

lemma proj_flat_coord {F : K.FaceIdx}
    {u : E (Module.finrank ℝ (K.tangent F))}
    {v : E (Module.finrank ℝ ((K.tangent F)ᗮ : Submodule ℝ (E n)))}
    (hu : u ∈ K.flatDomain F) (hv : v ∈ K.flatNormalCoord F) :
    K.proj (K.basePoint F + tangentMap (K.tangent F) u + normalMap (K.tangent F) v) =
      K.basePoint F + tangentMap (K.tangent F) u := by
  rw [K.proj_eq_iff]
  refine ⟨K.face_subset F hu, fun x hx => ?_⟩
  have hsub : K.basePoint F + tangentMap (K.tangent F) u + normalMap (K.tangent F) v -
      (K.basePoint F + tangentMap (K.tangent F) u) = normalMap (K.tangent F) v := by abel
  rw [hsub]
  have h0 : inner ℝ (normalMap (K.tangent F) v) (tangentMap (K.tangent F) u) = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (tangentMap_mem _ u) (normalMap_mem _ v)
  have : inner ℝ (normalMap (K.tangent F) v) (x - (K.basePoint F + tangentMap (K.tangent F) u)) =
      inner ℝ (normalMap (K.tangent F) v) (x - K.basePoint F) -
      inner ℝ (normalMap (K.tangent F) v) (tangentMap (K.tangent F) u) := by
    rw [← inner_sub_right]; congr 1; abel
  rw [this, h0, sub_zero]
  exact hv x hx

/-! ### Face Weights `w_F`, `h(y)`, `D_α(y)`, and `u_α(y; μ)` -/

/-- Surface area `ω = H^{n-1}(S^{n-1}) = (volume.toSphere).real univ` of the unit sphere. -/
def sphereArea (n : ℕ) : ℝ :=
  (volume : Measure (E n)).toSphere.real Set.univ

lemma sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  unfold sphereArea
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hvol : 0 < (volume : Measure (E n)).real (Metric.ball (0 : E n) 1) := by
    rw [Measure.real]
    have hlt : (volume : Measure (E n)) (Metric.ball (0 : E n) 1) < ⊤ :=
      measure_ball_lt_top
    have hpos : 0 < (volume : Measure (E n)) (Metric.ball (0 : E n) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [nsmul_eq_mul] using mul_pos hn' hvol

/-- Exterior Gaussian envelope mass `W = ∫_{|y| > A} exp(-(|y| - A)^2 / 2) dy`. -/
def sphereExtMass (n : ℕ) (A : ℝ) : ℝ :=
  ∫ y : E n in {y : E n | A < ‖y‖}, Real.exp (-(‖y‖ - A) ^ 2 / 2)

lemma sphereExtMass_pos {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A) :
    0 < sphereExtMass n A := by
  unfold sphereExtMass
  have hK := (ValidSet.ball A hA hn2).integrable_envG
  have hint : IntegrableOn (fun y : E n => Real.exp (-(‖y‖ - A) ^ 2 / 2)) {y : E n | A < ‖y‖} := by
    refine (hK.integrableOn (s := {y : E n | A < ‖y‖})).congr_fun (fun y hy => ?_)
      (isOpen_lt continuous_const continuous_norm).measurableSet
    simp only [mem_ofPred_eq] at hy
    have hproj := ValidSet.proj_ball hA hn2 y
    simp only [not_le.mpr hy, ↓reduceIte] at hproj
    have hypos : 0 < ‖y‖ := lt_trans hA hy
    have hdist : ‖y - (ValidSet.ball A hA hn2).proj y‖ = ‖y‖ - A := by
      rw [hproj]
      have : y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hy.le)]
      field_simp
    simp [ValidSet.envG, hdist]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun y : E n => Real.exp (-(‖y‖ - A) ^ 2 / 2)) = Set.univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, univ_inter]
  have hopen : IsOpen {y : E n | A < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hne : ({y : E n | A < ‖y‖} : Set (E n)).Nonempty := by
    refine ⟨(A + 1) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), ?_⟩
    simp [norm_smul, abs_of_pos (by linarith : 0 < A + 1)]
  exact hopen.measure_pos volume hne

/-- The constant face density weight `w_F > 0` for each face `F ∈ F`. -/
def faceWeight (F : K.FaceIdx) : ℝ :=
  match K, F with
  | .ball A _ _, true => sphereExtMass n A / (sphereArea n * A ^ (n - 1))
  | .ball _ _ _, false => 1
  | .polytope P, J =>
      ∫ v in (ValidSet.polytope P).flatNormalCoord J, Real.exp (-(‖v‖ ^ 2) / 2)

lemma faceWeight_pos (F : K.FaceIdx) : 0 < K.faceWeight F := by
  cases K with
  | ball A hA hn2 =>
    cases F
    · simp [faceWeight]
    · simp only [faceWeight]
      exact div_pos (sphereExtMass_pos hn2 hA)
        (mul_pos (sphereArea_pos (by omega)) (pow_pos hA _))
  | polytope P =>
    change 0 < ∫ v in (ValidSet.polytope P).flatNormalCoord F, Real.exp (-(‖v‖ ^ 2) / 2)
    have hint : IntegrableOn
        (fun v : E (Module.finrank ℝ (((ValidSet.polytope P).tangent F)ᗮ : Submodule ℝ (E n))) =>
          Real.exp (-(‖v‖ ^ 2) / 2)) ((ValidSet.polytope P).flatNormalCoord F) := by
      have h := integrable_exp_neg_mul_norm_sq
        (n := Module.finrank ℝ (((ValidSet.polytope P).tangent F)ᗮ : Submodule ℝ (E n)))
        (c := (1 / 2 : ℝ)) (by positivity)
      exact (h.congr (Filter.Eventually.of_forall fun v => by ring_nf)).integrableOn
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hint]
    have hsupp : Function.support
        (fun v : E (Module.finrank ℝ (((ValidSet.polytope P).tangent F)ᗮ : Submodule ℝ (E n))) =>
          Real.exp (-(‖v‖ ^ 2) / 2)) = Set.univ := by
      ext v; simp [(Real.exp_pos _).ne']
    rw [hsupp, univ_inter]
    rcases P.exists_open_subset_normalCone F.1 with ⟨U, hUopen, hUne, hUsub⟩
    have hsub : U ⊆ (ValidSet.polytope P).flatNormalCoord F := by
      intro v hv x hx
      exact (hUsub v hv).2 ((ValidSet.polytope P).basePoint F)
        ((ValidSet.polytope P).basePoint_mem F) x hx
    exact lt_of_lt_of_le (hUopen.measure_pos volume hUne) (measure_mono hsub)

lemma faceWeight_eq_integral_flatNormalCoord {F : K.FaceIdx} (hF : K.isFlat F) :
    K.faceWeight F = ∫ v in K.flatNormalCoord F, Real.exp (-(‖v‖ ^ 2) / 2) := by
  cases K with
  | ball A hA hn2 =>
    change F = false at hF
    subst hF
    have hbot : ((ValidSet.ball A hA hn2).tangent false)ᗮ = ⊥ := by
      simp [tangent]
    have hdim : Module.finrank ℝ (((ValidSet.ball A hA hn2).tangent false)ᗮ : Submodule ℝ (E n)) = 0 := by
      rw [hbot]; exact finrank_bot ℝ (E n)
    have hdom : (ValidSet.ball A hA hn2).flatNormalCoord false = Set.univ := by
      ext v
      simp only [flatNormalCoord, mem_ofPred_eq, mem_univ, iff_true]
      intro x _
      have hv0 : normalMap ((ValidSet.ball A hA hn2).tangent false) v = 0 :=
        (Submodule.mem_bot ℝ).mp (hbot ▸ normalMap_mem _ v)
      simp [hv0]
    rw [hdom, Measure.restrict_univ]
    have : IsEmpty (Fin (Module.finrank ℝ (((ValidSet.ball A hA hn2).tangent false)ᗮ : Submodule ℝ (E n)))) := by
      rw [hdim]; infer_instance
    rw [volume_euclideanSpace_eq_dirac, integral_dirac]
    simp [faceWeight]
  | polytope P => rfl

/-- The geometric density factor `h(y)` on `ℝ^n`:
equals `w_F` on flat fibers `E_F`, and `w_{∂B_A} (A / ‖y‖)^{(n-1)/2}` on `E_{∂B_A}`. -/
def hFun (y : E n) : ℝ :=
  match K with
  | .ball A _ _ =>
      if ‖y‖ < A then 1
      else (ValidSet.ball A ‹_› ‹_›).faceWeight true * (A / ‖y‖) ^ (((n - 1 : ℕ) : ℝ) / 2)
  | .polytope P =>
      (ValidSet.polytope P).faceWeight ((ValidSet.polytope P).faceOf ((ValidSet.polytope P).proj y))

lemma hFun_pos (y : E n) : 0 < K.hFun y := by
  cases K with
  | ball A hA hn2 =>
    simp only [hFun]
    split_ifs with hy
    · exact zero_lt_one
    · push Not at hy
      have hypos : 0 < ‖y‖ := lt_of_lt_of_le hA hy
      exact mul_pos ((ValidSet.ball A hA hn2).faceWeight_pos true)
        (Real.rpow_pos_of_pos (div_pos hA hypos) _)
  | polytope P =>
    exact (ValidSet.polytope P).faceWeight_pos _

lemma hFun_eq_faceWeight_of_flat {F : K.FaceIdx} (hF : K.isFlat F) {y : E n} (hy : y ∈ K.fiber F) :
    K.hFun y = K.faceWeight F := by
  cases K with
  | ball A hA hn2 =>
    change F = false at hF
    subst hF
    rw [fiber_ball_interior hA hn2, Metric.mem_ball, dist_zero_right] at hy
    simp [hFun, faceWeight, hy]
  | polytope P =>
    simp only [hFun]
    congr 1
    exact (ValidSet.polytope P).faceOf_eq_of_mem hy

lemma hFun_le_faceWeight (F : K.FaceIdx) {y : E n} (hy : y ∈ K.fiber F) :
    K.hFun y ≤ K.faceWeight F := by
  cases K with
  | ball A hA hn2 =>
    cases F
    · rw [(ValidSet.ball A hA hn2).hFun_eq_faceWeight_of_flat rfl hy]
    · rw [fiber_ball_sphere hA hn2, mem_ofPred_eq] at hy
      simp only [hFun, not_lt.mpr hy, ↓reduceIte]
      have hypos : 0 < ‖y‖ := lt_of_lt_of_le hA hy
      have hdiv : A / ‖y‖ ≤ 1 := (div_le_one hypos).mpr hy
      have hrpow : (A / ‖y‖) ^ (((n - 1 : ℕ) : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hA.le hypos.le) hdiv (by positivity)
      calc (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ (((n - 1 : ℕ) : ℝ) / 2)
          ≤ (ValidSet.ball A hA hn2).faceWeight true * 1 := by
            gcongr; exact ((ValidSet.ball A hA hn2).faceWeight_pos true).le
        _ = (ValidSet.ball A hA hn2).faceWeight true := mul_one _
  | polytope P =>
    rw [(ValidSet.polytope P).hFun_eq_faceWeight_of_flat trivial hy]

/-- Local Gaussian volume `D_α(y) = (2π / α)^{k(y) / 2} h(y)`. -/
def DAlpha (α : ℝ) (y : E n) : ℝ :=
  (2 * Real.pi / α) ^ ((K.dimAt y : ℝ) / 2) * K.hFun y

lemma DAlpha_pos {α : ℝ} (hα : 0 < α) (y : E n) : 0 < K.DAlpha α y :=
  mul_pos (Real.rpow_pos_of_pos (div_pos (by positivity) hα) _) (K.hFun_pos y)

/-- Normalized kernel `u_α(y; μ) = f_α(y; μ) / (g(y)^α D_α(y))`. -/
def uAlpha (α : ℝ) (y : E n) (μ : ProbabilityMeasure K.toSet) : ℝ :=
  K.fAlpha α y μ / ((K.envG y) ^ α * K.DAlpha α y)

lemma uAlpha_pos {α : ℝ} (hα : 0 < α) (y : E n) (μ : ProbabilityMeasure K.toSet) :
    0 < K.uAlpha α y μ :=
  div_pos (K.fAlpha_pos α y μ)
    (mul_pos (Real.rpow_pos_of_pos (K.envG_pos y) _) (K.DAlpha_pos hα y))

/-- Excess squared distance `Δ(y, x) = ‖y - x‖^2 - ‖y - π(y)‖^2`. -/
def deltaSq (y x : E n) : ℝ := ‖y - x‖ ^ 2 - ‖y - K.proj y‖ ^ 2

lemma deltaSq_ge_norm_proj_sub_sq (y : E n) {x : E n} (hx : x ∈ K.toSet) :
    ‖K.proj y - x‖ ^ 2 ≤ K.deltaSq y x := by
  unfold deltaSq
  have hexp : ‖y - x‖ ^ 2 = ‖y - K.proj y‖ ^ 2 + 2 * inner ℝ (y - K.proj y) (K.proj y - x) +
      ‖K.proj y - x‖ ^ 2 := by
    have : y - x = (y - K.proj y) + (K.proj y - x) := by abel
    rw [this, norm_add_sq_real]
  have hinner : inner ℝ (y - K.proj y) (K.proj y - x) ≥ 0 := by
    have h := K.inner_sub_proj_le_zero y hx
    have : K.proj y - x = -(x - K.proj y) := by abel
    rw [this, inner_neg_right]
    linarith
  linarith

lemma uAlpha_eq_integral_deltaSq {α : ℝ} (y : E n)
    (μ : ProbabilityMeasure K.toSet) :
    K.uAlpha α y μ =
      (K.DAlpha α y)⁻¹ * ∫ x : K.toSet, Real.exp (-α * K.deltaSq y x.1 / 2) ∂(μ : Measure K.toSet) := by
  unfold uAlpha fAlpha envG deltaSq
  rw [← Real.exp_mul, div_eq_mul_inv, mul_inv, mul_comm _ (K.DAlpha α y)⁻¹,
      ← mul_assoc, mul_comm (∫ x : K.toSet, _ ∂_), mul_assoc,
      mul_comm (∫ x : K.toSet, _ ∂_), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder
