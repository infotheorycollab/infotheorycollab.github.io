import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.OrthoBlocks

/-! # Commuting data: total correlation and the global linear bound (Theorem 2)

Everything here is proved without any cited structure theorem for extremizers. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)]

namespace Datum
variable (D : Datum ι V H)

/-- The block coordinate map `x ↦ x_i ∈ V_i`. -/
def pr (i : Fin D.r) : V →L[ℝ] D.Vb i := (D.Vb i).orthogonalProjectionOnto

/-- The orthogonal projection onto `⨁_{i ∈ T} V_i`. -/
def PT (T : BlockSet D.r) : V →L[ℝ] V := ∑ i ∈ T, (D.Vb i).starProjection

variable {D}

theorem PT_apply (T : BlockSet D.r) (x : V) : D.PT T x = ∑ i ∈ T, (D.Vb i).starProjection x := by
  simp [PT, ContinuousLinearMap.sum_apply]

theorem coe_pr (i : Fin D.r) (x : V) : ((D.pr i x : D.Vb i) : V) = (D.Vb i).starProjection x := rfl

theorem star_star_ne {i k : Fin D.r} (h : i ≠ k) (x : V) :
    (D.Vb i).starProjection ((D.Vb k).starProjection x) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, (Vb_ortho h).starProjection_comp_starProjection]
  rfl

theorem star_star_self (i : Fin D.r) (x : V) :
    (D.Vb i).starProjection ((D.Vb i).starProjection x) = (D.Vb i).starProjection x :=
  (D.Vb i).starProjection_eq_self_iff.mpr ((D.Vb i).starProjection_apply_mem x)

theorem star_PT (i : Fin D.r) (T : BlockSet D.r) (x : V) :
    (D.Vb i).starProjection (D.PT T x) = if i ∈ T then (D.Vb i).starProjection x else 0 := by
  classical
  rw [PT_apply, map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem i h fun k _ hk => star_star_ne hk.symm x, star_star_self]
  · exact Finset.sum_eq_zero fun k hk => star_star_ne (fun h' => h (by rw [h']; exact hk)) x

theorem PT_PT (S T : BlockSet D.r) (x : V) : D.PT S (D.PT T x) = D.PT (S ∩ T) x := by
  rw [PT_apply]
  simp_rw [star_PT]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, PT_apply]

theorem PT_union {S T : BlockSet D.r} (h : Disjoint S T) (x : V) :
    D.PT (S ∪ T) x = D.PT S x + D.PT T x := by
  rw [PT_apply, PT_apply, PT_apply, Finset.sum_union h]

@[simp] theorem PT_empty (x : V) : D.PT ∅ x = 0 := by simp [PT_apply]

theorem PT_symm (T : BlockSet D.r) (x y : V) : ⟪D.PT T x, y⟫ = ⟪x, D.PT T y⟫ := by
  rw [PT_apply, PT_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (D.Vb i).inner_starProjection_left_eq_right x y

theorem adjoint_PT (T : BlockSet D.r) : ContinuousLinearMap.adjoint (D.PT T) = D.PT T := by
  ext x
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PT_symm]

theorem PT_univ (hU : D.dep = ⊥) (x : V) : D.PT Finset.univ x = x := by
  have hO : OrthogonalFamily ℝ (fun i => D.Vb i) fun i => (D.Vb i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun i k h => Vb_ortho h
  rw [PT_apply]
  exact hO.sum_projection_of_mem_iSup x (by rw [dep_eq_bot_iff.mp hU]; trivial)

theorem P_eq_PT (hU : D.dep = ⊥) (j : ι) (x : V) : D.P j x = D.PT (D.blk j) x := by
  classical
  have h : ∀ i, D.P j ((D.Vb i).starProjection x) =
      if i ∈ D.blk j then (D.Vb i).starProjection x else 0 := fun i => by
    have hm : (D.Vb i).starProjection x ∈ D.blockSpace (D.pat i) :=
      (D.Vb i).starProjection_apply_mem x
    split_ifs with hi
    · exact (hm j).1 (mem_blk.mp hi)
    · exact (hm j).2 fun h' => hi (mem_blk.mpr h')
  conv_lhs => rw [← PT_univ hU x, PT_apply, map_sum]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, PT_apply]

section Meas
variable [MeasurableSpace V] [BorelSpace V] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

/-- Relative entropy of the coordinates in `T` against the Gaussian reference. The negative of
this set function is the differential entropy of the coordinates up to a modular term. -/
def blkKL (D : Datum ι V H) (μ : Measure V) (T : BlockSet D.r) : ℝ :=
  (klDiv (μ.map (D.PT T)) ((stdGaussian V).map (D.PT T))).toReal

theorem blkKL_ne_top {μ : Measure V} (h : IsAdm μ) (T : BlockSet D.r) :
    klDiv (μ.map (D.PT T)) ((stdGaussian V).map (D.PT T)) ≠ ∞ :=
  have := h.prob
  ne_top_of_le_ne_top h.kl_ne_top (klDiv_map_le _ _ (D.PT T).measurable)

theorem blkKL_empty {μ : Measure V} (h : IsAdm μ) : D.blkKL μ ∅ = 0 := by
  have := h.prob
  have : ((D.PT ∅ : V →L[ℝ] V) : V → V) = fun _ => 0 := funext fun x => PT_empty x
  unfold blkKL
  rw [this]
  simp

theorem blkKL_univ (hU : D.dep = ⊥) (μ : Measure V) : D.blkKL μ Finset.univ = gkl μ := by
  have : ((D.PT Finset.univ : V →L[ℝ] V) : V → V) = id := funext fun x => PT_univ hU x
  unfold blkKL gkl
  rw [this, Measure.map_id, Measure.map_id]

theorem blkKL_blk (hG₁ : ∀ j, D.B j ∘L (ContinuousLinearMap.adjoint (D.B j)) =
    ContinuousLinearMap.id ℝ (H j)) (hU : D.dep = ⊥) {μ : Measure V} (h : IsAdm μ) (j : ι) :
    D.blkKL μ (D.blk j) = gkl (μ.map (D.B j)) := by
  have := h.prob
  unfold blkKL gkl
  rw [← stdGaussian_map_coisometry (D.B j) (hG₁ j)]
  congr 1
  refine klDiv_map_congr_factor μ _ (D.PT _).measurable (D.B j).measurable
    (h := ContinuousLinearMap.adjoint (D.B j)) (ContinuousLinearMap.adjoint (D.B j)).measurable
    ?_ (k := D.B j) (D.B j).measurable ?_
  · ext x; exact (P_eq_PT hU j x).symm
  · ext x
    rw [Function.comp_apply, ← P_eq_PT hU, B_P hG₁]

/-- Strong subadditivity of the block entropies. -/
theorem blkKL_super {μ : Measure V} (h : IsAdm μ) (S T : BlockSet D.r) :
    D.blkKL μ S + D.blkKL μ T ≤ D.blkKL μ (S ∪ T) + D.blkKL μ (S ∩ T) := by
  classical
  have := h.prob
  let a := D.PT (S \ T)
  let b := D.PT (T \ S)
  let c := D.PT (S ∩ T)
  have hm {f : V → V} (hf : Measurable f) := hf
  have hind0 : IndepFun a (D.PT T) (stdGaussian V) := by
    refine gaussian_indep _ _ fun x y => ?_
    rw [adjoint_PT, adjoint_PT, PT_symm, PT_PT, Finset.sdiff_inter_self, PT_empty,
      inner_zero_right]
  have hind1 : IndepFun a (fun x => (b x, c x)) (stdGaussian V) := by
    have h1 := hind0.comp (φ := id) (ψ := fun y => (b y, c y)) measurable_id
      (b.measurable.prodMk c.measurable)
    have h2 : (fun y => (b y, c y)) ∘ (D.PT T) = fun x => (b x, c x) := by
      ext x
      · change D.PT (T \ S) (D.PT T x) = D.PT (T \ S) x
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.sdiff_subset]
      · change D.PT (S ∩ T) (D.PT T x) = D.PT (S ∩ T) x
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.inter_subset_right]
    rwa [h2] at h1
  have key := klDiv_supermodular μ (stdGaussian V) a.measurable b.measurable c.measurable
    ((indepFun_iff_map_prod_eq_prod_map_map a.measurable.aemeasurable
      (b.measurable.prodMk c.measurable).aemeasurable).mp hind1)
  have dS : S = S \ T ∪ S ∩ T := (Finset.sdiff_union_inter S T).symm
  have dT : T = T \ S ∪ S ∩ T := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have jS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have jT : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have dU : S ∪ T = S \ T ∪ T := (Finset.sdiff_union_self_eq_union).symm
  have jU : Disjoint (S \ T) T := Finset.sdiff_disjoint
  have eS : klDiv (μ.map (fun x => (a x, c x))) ((stdGaussian V).map (fun x => (a x, c x))) =
      klDiv (μ.map (D.PT S)) ((stdGaussian V).map (D.PT S)) := by
    refine klDiv_map_congr_factor μ _ (a.measurable.prodMk c.measurable) (D.PT S).measurable
      (h := fun y => (a y, c y)) (a.measurable.prodMk c.measurable) ?_
      (k := fun z => z.1 + z.2) (measurable_fst.add measurable_snd) ?_
    · ext x
      · change D.PT (S \ T) x = D.PT (S \ T) (D.PT S x)
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.sdiff_subset]
      · change D.PT (S ∩ T) x = D.PT (S ∩ T) (D.PT S x)
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.inter_subset_left]
    · ext x
      change D.PT S x = D.PT (S \ T) x + D.PT (S ∩ T) x
      rw [← PT_union jS, ← dS]
  have eT : klDiv (μ.map (fun x => (b x, c x))) ((stdGaussian V).map (fun x => (b x, c x))) =
      klDiv (μ.map (D.PT T)) ((stdGaussian V).map (D.PT T)) := by
    refine klDiv_map_congr_factor μ _ (b.measurable.prodMk c.measurable) (D.PT T).measurable
      (h := fun y => (b y, c y)) (b.measurable.prodMk c.measurable) ?_
      (k := fun z => z.1 + z.2) (measurable_fst.add measurable_snd) ?_
    · ext x
      · change D.PT (T \ S) x = D.PT (T \ S) (D.PT T x)
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.sdiff_subset]
      · change D.PT (S ∩ T) x = D.PT (S ∩ T) (D.PT T x)
        rw [PT_PT, Finset.inter_eq_left.mpr Finset.inter_subset_right]
    · ext x
      change D.PT T x = D.PT (T \ S) x + D.PT (S ∩ T) x
      rw [← PT_union jT, ← dT]
  have eU : klDiv (μ.map (fun x => (a x, (b x, c x))))
      ((stdGaussian V).map (fun x => (a x, (b x, c x)))) =
      klDiv (μ.map (D.PT (S ∪ T))) ((stdGaussian V).map (D.PT (S ∪ T))) := by
    have hmt := a.measurable.prodMk (b.measurable.prodMk c.measurable)
    refine klDiv_map_congr_factor μ _ hmt (D.PT (S ∪ T)).measurable
      (h := fun y => (a y, (b y, c y))) hmt ?_
      (k := fun z => z.1 + (z.2.1 + z.2.2)) (by fun_prop) ?_
    · ext x
      · change D.PT (S \ T) x = D.PT (S \ T) (D.PT (S ∪ T) x)
        rw [PT_PT, Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans Finset.subset_union_left)]
      · change D.PT (T \ S) x = D.PT (T \ S) (D.PT (S ∪ T) x)
        rw [PT_PT, Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans Finset.subset_union_right)]
      · change D.PT (S ∩ T) x = D.PT (S ∩ T) (D.PT (S ∪ T) x)
        rw [PT_PT, Finset.inter_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)]
    · ext x
      change D.PT (S ∪ T) x = D.PT (S \ T) x + (D.PT (T \ S) x + D.PT (S ∩ T) x)
      rw [← PT_union jT, ← dT, ← PT_union jU, ← dU]
  rw [eS, eT, eU] at key
  unfold blkKL
  rw [← ENNReal.toReal_add (blkKL_ne_top h S) (blkKL_ne_top h T),
    ← ENNReal.toReal_add (blkKL_ne_top h (S ∪ T)) (blkKL_ne_top h (S ∩ T))]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨blkKL_ne_top h _, blkKL_ne_top h _⟩) key

/-- Total correlation of the blocks. -/
def blkTC (D : Datum ι V H) (μ : Measure V) : ℝ :=
  blockTotalCorrelation fun T => -D.blkKL μ T

theorem blkTC_eq (hU : D.dep = ⊥) (μ : Measure V) :
    D.blkTC μ = gkl μ - ∑ i, D.blkKL μ {i} := by
  unfold blkTC blockTotalCorrelation
  beta_reduce
  rw [blkKL_univ hU, Finset.sum_neg_distrib]
  ring

theorem IsGeom.deficit_eq_block (hG : D.IsGeom) (hU : D.dep = ⊥) {μ : Measure V} (h : IsAdm μ) :
    D.deficit μ = blockDeficit D.blk D.c fun T => -D.blkKL μ T := by
  rw [hG.deficit_eq h]
  unfold blockDeficit
  simp_rw [blkKL_blk hG.coisom hU h, blkKL_univ hU, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The sharp constant `K_*` of a datum with at least two blocks. -/
def Kstar (D : Datum ι V H) (hr : 2 ≤ D.r) : ℝ := commutingConstant D.blk D.c hr

theorem IsGeom.Kstar_pos (hG : D.IsGeom) (hr : 2 ≤ D.r) : 0 < D.Kstar hr :=
  commutingConstant_pos _ _ hr D.cpos (balance hG.resolve) incident_injective

/-- `T_c(X) ≤ K_* δ(X)`. -/
theorem IsGeom.blkTC_le (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) {μ : Measure V}
    (h : IsAdm μ) : D.blkTC μ ≤ D.Kstar hr * D.deficit μ := by
  rw [hG.deficit_eq_block hU h]
  refine blockTotalCorrelation_le_commutingConstant_deficit D.blk D.c hr D.cpos
    (balance hG.resolve) incident_injective _ (by simp [blkKL_empty h]) fun S T => ?_
  have := blkKL_super h S T
  linarith

theorem blkKL_superadd {μ : Measure V} (h : IsAdm μ) (T : BlockSet D.r) :
    ∑ i ∈ T, D.blkKL μ {i} ≤ D.blkKL μ T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [blkKL_empty h]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := blkKL_super h {i} T
    rw [Finset.singleton_inter_of_notMem hi, blkKL_empty h, add_zero, ← Finset.insert_eq] at h1
    linarith

/-- `δ(X) ≤ T_c(X)` for commuting data. -/
theorem IsGeom.deficit_le_blkTC (hG : D.IsGeom) (hU : D.dep = ⊥) {μ : Measure V} (h : IsAdm μ) :
    D.deficit μ ≤ D.blkTC μ := by
  rw [hG.deficit_eq h, blkTC_eq hU]
  have h1 : ∑ i, D.blkKL μ {i} = ∑ j, D.c j * ∑ i ∈ D.blk j, D.blkKL μ {i} := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => incident D.blk i)
      (by intro j i; simp [incident])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, balance hG.resolve, one_mul]
  rw [h1]
  have : ∑ j, D.c j * ∑ i ∈ D.blk j, D.blkKL μ {i} ≤ ∑ j, D.c j * gkl (μ.map (D.B j)) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (D.cpos j).le
    rw [← blkKL_blk hG.coisom hU h]
    exact blkKL_superadd h _
  linarith

/-! ### Block-product laws -/

theorem isDecomp_Vb (hU : D.dep = ⊥) : IsDecomp D.Vb where
  ortho _ _ h := Vb_ortho h
  span := dep_eq_bot_iff.mp hU

/-- The law with independent blocks of prescribed laws. -/
def blockProd (D : Datum ι V H) (hU : D.dep = ⊥) (ρ : ∀ i, Measure (D.Vb i)) : Measure V :=
  compProd (isDecomp_Vb hU) ρ

/-- The product of the block marginals of a law. -/
def margProd (D : Datum ι V H) (hU : D.dep = ⊥) (μ : Measure V) : Measure V :=
  compMarg (isDecomp_Vb hU) μ

variable (hU : D.dep = ⊥)

theorem blockProd_prob (ρ : ∀ i, Measure (D.Vb i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    IsProbabilityMeasure (D.blockProd hU ρ) := compProd_prob _ ρ

theorem map_pr_blockProd (ρ : ∀ i, Measure (D.Vb i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (i : Fin D.r) : (D.blockProd hU ρ).map (D.pr i) = ρ i := map_proj_compProd _ ρ i

theorem stdGaussian_eq_blockProd :
    stdGaussian V = D.blockProd hU fun i => stdGaussian (D.Vb i) := stdGaussian_eq_compProd _

/-- Pythagorean identity for block-product references. -/
theorem klDiv_blockProd (μ : Measure V) [IsProbabilityMeasure μ] (ρ : ∀ i, Measure (D.Vb i))
    [∀ i, IsProbabilityMeasure (ρ i)] :
    klDiv μ (D.blockProd hU ρ) = klDiv μ (D.margProd hU μ) +
      ∑ i, klDiv (μ.map (D.pr i)) (ρ i) := klDiv_compProd' _ μ ρ

theorem margProd_blockProd (ρ : ∀ i, Measure (D.Vb i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    D.margProd hU (D.blockProd hU ρ) = D.blockProd hU ρ := compMarg_compProd _ ρ

theorem blkKL_singleton {μ : Measure V} (h : IsAdm μ) (i : Fin D.r) :
    D.blkKL μ {i} = gkl (μ.map (D.pr i)) := by
  have := h.prob
  have hco : D.pr i ∘L (ContinuousLinearMap.adjoint (D.pr i)) =
      ContinuousLinearMap.id ℝ (D.Vb i) := by
    unfold pr
    rw [Submodule.adjoint_orthogonalProjectionOnto]
    ext x; simp
  unfold blkKL gkl
  rw [← stdGaussian_map_coisometry (D.pr i) hco]
  congr 1
  have h1 : ∀ x, D.PT {i} x = (D.Vb i).starProjection x := fun x => by simp [PT_apply]
  refine klDiv_map_congr_factor μ _ (D.PT _).measurable (D.pr i).measurable
    (h := Subtype.val) measurable_subtype_coe ?_ (k := D.pr i) (D.pr i).measurable ?_
  · ext x; exact h1 x
  · ext x
    change (D.Vb i).starProjection x = (D.Vb i).starProjection (D.PT {i} x)
    rw [h1, star_star_self]

theorem isAdm_pr {μ : Measure V} (h : IsAdm μ) (i : Fin D.r) : IsAdm (μ.map (D.pr i)) :=
  h.map_surjective _ fun y => ⟨y, by simp [pr]⟩

/-- `D(P_X ‖ ⊗ P_{X_i}) = T_c(X)`. -/
theorem klDiv_margProd {μ : Measure V} (h : IsAdm μ) :
    klDiv μ (D.margProd hU μ) = ENNReal.ofReal (D.blkTC μ) := by
  have := h.prob
  have h1 := klDiv_blockProd hU μ fun i => stdGaussian (D.Vb i)
  rw [← stdGaussian_eq_blockProd] at h1
  have hne : klDiv μ (D.margProd hU μ) ≠ ∞ :=
    ne_top_of_le_ne_top h.kl_ne_top (h1 ▸ le_self_add)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add hne (ENNReal.sum_ne_top.mpr fun i _ => (isAdm_pr h i).kl_ne_top),
    ENNReal.toReal_sum fun i _ => (isAdm_pr h i).kl_ne_top] at h2
  rw [blkTC_eq hU]
  simp_rw [blkKL_singleton h]
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  unfold gkl
  linarith

/-- A product of admissible block laws is admissible. -/
theorem isAdm_blockProd {ρ : ∀ i, Measure (D.Vb i)} (hρ : ∀ i, IsAdm (ρ i)) :
    IsAdm (D.blockProd hU ρ) := isAdm_compProd _ hρ

theorem IsGeom.blkTC_blockProd {ρ : ∀ i, Measure (D.Vb i)} (hρ : ∀ i, IsAdm (ρ i)) :
    D.blkTC (D.blockProd hU ρ) = 0 := by
  have hp (i : Fin D.r) := (hρ i).prob
  have := blockProd_prob hU ρ
  have h1 := klDiv_blockProd hU (D.blockProd hU ρ) fun i => stdGaussian (D.Vb i)
  rw [← stdGaussian_eq_blockProd, margProd_blockProd, klDiv_self, zero_add] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum fun i _ => (isAdm_pr (isAdm_blockProd hU hρ) i).kl_ne_top] at h2
  rw [blkTC_eq hU]
  simp_rw [blkKL_singleton (isAdm_blockProd hU hρ)]
  unfold gkl
  linarith

/-- Products of admissible block laws are extremizers. -/
theorem IsGeom.blockProd_mem (hG : D.IsGeom) {ρ : ∀ i, Measure (D.Vb i)}
    (hρ : ∀ i, IsAdm (ρ i)) : D.blockProd hU ρ ∈ D.extremizers := by
  have h := isAdm_blockProd hU hρ
  have h1 := hG.deficit_le_blkTC hU h
  rw [IsGeom.blkTC_blockProd hU hρ] at h1
  exact ⟨h, le_antisymm h1 (deficit_nonneg h hG.BL_ne_top)⟩

theorem IsGeom.margProd_mem (hG : D.IsGeom) {μ : Measure V} (h : IsAdm μ) :
    D.margProd hU μ ∈ D.extremizers := hG.blockProd_mem hU fun i => isAdm_pr h i

/-- With `r ≥ 2`, every extremizer has independent blocks. -/
theorem IsGeom.eq_margProd (hG : D.IsGeom) (hr : 2 ≤ D.r) {ν : Measure V}
    (hν : ν ∈ D.extremizers) : ν = D.margProd hU ν := by
  have := hν.1.prob
  have hp (i : Fin D.r) := isProb_map ν (D.pr i).measurable
  have : IsProbabilityMeasure (D.margProd hU ν) := blockProd_prob hU fun i => ν.map (D.pr i)
  have h1 := hG.blkTC_le hU hr hν.1
  rw [hν.2, mul_zero] at h1
  have h2 := klDiv_margProd hU hν.1
  rw [ENNReal.ofReal_of_nonpos h1] at h2
  exact klDiv_eq_zero_iff.mp h2

include hU in
/-- `D(X ‖ E) = D(P_X ‖ ⊗ P_{X_i}) = T_c(X)`. -/
theorem IsGeom.klE_eq (hG : D.IsGeom) (hr : 2 ≤ D.r) {μ : Measure V} (h : IsAdm μ) :
    D.klE μ = ENNReal.ofReal (D.blkTC μ) := by
  have := h.prob
  rw [← klDiv_margProd hU h]
  refine le_antisymm (iInf₂_le _ (hG.margProd_mem hU h)) (le_iInf₂ fun ν hν => ?_)
  have := hν.1.prob
  have hp (i : Fin D.r) := isProb_map ν (D.pr i).measurable
  rw [hG.eq_margProd hU hr hν]
  change _ ≤ klDiv μ (D.blockProd hU fun i => ν.map (D.pr i))
  rw [klDiv_blockProd]
  exact le_self_add

include hU in
/-- **Theorem 2(b), upper bound.** `D(X ‖ E) ≤ K_* δ(X)` for every admissible law. -/
theorem IsGeom.klE_le (hG : D.IsGeom) (hr : 2 ≤ D.r) {μ : Measure V} (h : IsAdm μ) :
    D.klE μ ≤ ENNReal.ofReal (D.Kstar hr * D.deficit μ) := by
  rw [hG.klE_eq hU hr h]
  exact ENNReal.ofReal_le_ofReal (hG.blkTC_le hU hr h)

include hU in
/-- **Theorem 2(a), deficit.** With at most one block the deficit vanishes identically. -/
theorem IsGeom.deficit_eq_zero_of_r_le_one (hG : D.IsGeom) (hr : D.r ≤ 1) {μ : Measure V}
    (h : IsAdm μ) : D.deficit μ = 0 := by
  refine le_antisymm ((hG.deficit_le_blkTC hU h).trans_eq ?_) (deficit_nonneg h hG.BL_ne_top)
  rw [blkTC_eq hU, ← blkKL_univ hU]
  have hs : Subsingleton (Fin D.r) := ⟨fun a b => Fin.ext (by omega)⟩
  rcases isEmpty_or_nonempty (Fin D.r) with he | ⟨⟨i⟩⟩
  · rw [Finset.univ_eq_empty, blkKL_empty h]; simp
  · have hu : (Finset.univ : Finset (Fin D.r)) = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun k _ => Subsingleton.elim _ _⟩
    rw [hu]; simp

end Meas
end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
