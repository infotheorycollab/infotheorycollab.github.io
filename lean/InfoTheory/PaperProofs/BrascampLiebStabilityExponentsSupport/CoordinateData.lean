import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Classification
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Examples

/-! # Example 2 as actual data: coordinate projections of `ℝ^r` -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- `K_*` only depends on the incidence structure up to relabelling of the blocks. -/
theorem commutingConstant_congr {J : Type*} [Fintype J] {r r' : ℕ}
    (A : J → BlockSet r) (A' : J → BlockSet r') (c : J → ℝ) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (σ : Fin r ≃ Fin r') (h : ∀ j k, k ∈ A j ↔ σ k ∈ A' j) :
    commutingConstant A c hr = commutingConstant A' c hr' := by
  have key : ∀ {r r' : ℕ} (A : J → BlockSet r) (A' : J → BlockSet r') (hr : 2 ≤ r) (hr' : 2 ≤ r')
      (σ : Fin r ≃ Fin r') (_ : ∀ j k, k ∈ A j ↔ σ k ∈ A' j),
      commutingConstant A c hr ≤ commutingConstant A' c hr' := by
    intro r r' A A' hr hr' σ h
    obtain ⟨S, hS, he⟩ := commutingConstant_attained A c hr
    have hcard : (S.map σ.toEmbedding).card = S.card := Finset.card_map _
    have hhit : ∀ j, hit (S.map σ.toEmbedding) (A' j) = hit S (A j) := fun j => by
      unfold hit
      have : (S.map σ.toEmbedding ∩ A' j).Nonempty ↔ (S ∩ A j).Nonempty := by
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h1
          exact ⟨k, Finset.mem_inter.mpr ⟨hk, (h j k).mpr h2⟩⟩
        · rintro ⟨k, hk⟩
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
          exact ⟨σ k, Finset.mem_inter.mpr
            ⟨Finset.mem_map.mpr ⟨k, h1, rfl⟩, (h j k).mp h2⟩⟩
      simp only [this]
    have hc : coverageRatio A' c (S.map σ.toEmbedding) = coverageRatio A c S := by
      unfold coverageRatio touchingWeight
      simp_rw [hhit, hcard]
    rw [← he, ← hc]
    exact le_commutingConstant A' c hr' (by rw [hcard]; exact hS)
  refine le_antisymm (key A A' hr hr' σ h) (key A' A hr' hr σ.symm fun j k => ?_)
  rw [h, Equiv.apply_symm_apply]

section Coord
variable {ι : Type*} [Fintype ι] {r : ℕ} (A : ι → BlockSet r) (c : ι → ℝ) (hc : ∀ j, 0 < c j)

/-- Restriction of coordinates to a subset. -/
def coordRestrict (S : BlockSet r) : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x i.1
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun a x => by ext i; rfl }

theorem coordRestrict_apply (S : BlockSet r) (x : EuclideanSpace ℝ (Fin r)) (i : S) :
    coordRestrict S x i = x i.1 := rfl

/-- Extension by zero. -/
def coordExtend (S : BlockSet r) (y : EuclideanSpace ℝ S) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i => if h : i ∈ S then y ⟨i, h⟩ else 0

theorem coordExtend_apply (S : BlockSet r) (y : EuclideanSpace ℝ S) (i : Fin r) :
    coordExtend S y i = if h : i ∈ S then y ⟨i, h⟩ else 0 := rfl

theorem adjoint_coordRestrict (S : BlockSet r) (y : EuclideanSpace ℝ S) :
    ContinuousLinearMap.adjoint (coordRestrict S) y = coordExtend S y := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  have h1 : ∀ i : Fin r, i ∉ S → ⟪coordExtend S y i, x i⟫ = 0 := fun i hi => by
    rw [coordExtend_apply, dif_neg hi, inner_zero_left]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => h1 i hi, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordExtend_apply, dif_pos i.2, coordRestrict_apply]

/-- The datum of the coordinate projections onto `ℝ^{A_j}`. -/
def coordDatum : Datum ι (EuclideanSpace ℝ (Fin r)) (fun j => EuclideanSpace ℝ (A j)) where
  B j := coordRestrict (A j)
  c := c
  surj j := fun y => ⟨coordExtend (A j) y, by
    ext i; rw [coordRestrict_apply, coordExtend_apply, dif_pos i.2]⟩
  cpos := hc

theorem coordDatum_P (j : ι) (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    (coordDatum A c hc).P j x i = if i ∈ A j then x i else 0 := by
  have h : (coordDatum A c hc).P j x = coordExtend (A j) (coordRestrict (A j) x) :=
    adjoint_coordRestrict _ _
  rw [h, coordExtend_apply]
  split_ifs with hi
  · rfl
  · rfl

theorem coordDatum_geom
    (hBL : GeometricBrascampLieb ι (EuclideanSpace ℝ (Fin r)) (fun j => EuclideanSpace ℝ (A j)))
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) : (coordDatum A c hc).IsGeom := by
  have h1 : ∀ j, (coordDatum A c hc).B j ∘L
      (ContinuousLinearMap.adjoint ((coordDatum A c hc).B j)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (A j)) := fun j => by
    refine ContinuousLinearMap.ext fun y => ?_
    change coordRestrict (A j) (ContinuousLinearMap.adjoint (coordRestrict (A j)) y) = y
    rw [adjoint_coordRestrict]
    ext i
    rw [coordRestrict_apply, coordExtend_apply, dif_pos i.2]
  have h2 : ∑ j, (coordDatum A c hc).c j • ((ContinuousLinearMap.adjoint
      ((coordDatum A c hc).B j)) ∘L (coordDatum A c hc).B j) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.sum_apply]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have h3 : ∀ j, (((coordDatum A c hc).c j • ((ContinuousLinearMap.adjoint
        ((coordDatum A c hc).B j)) ∘L (coordDatum A c hc).B j)) x) i =
        (if i ∈ A j then c j else 0) * x i := fun j => by
      have h4 := coordDatum_P A c hc j x i
      change c j * ((coordDatum A c hc).P j x i) = _
      rw [h4]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => h3 j, ← Finset.sum_mul, ← Finset.sum_filter]
    change (∑ j ∈ incident A i, c j) * x i = x i
    rw [hbal, one_mul]
  exact ⟨h1, h2, hBL _ h1 h2⟩

theorem mem_blockSpace_coord {J : Finset ι} {v : EuclideanSpace ℝ (Fin r)} :
    v ∈ (coordDatum A c hc).blockSpace J ↔ ∀ i, v i ≠ 0 → incident A i = J := by
  constructor
  · intro hv i hi
    ext j
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hij
      by_contra hj
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin r) => w i) ((hv j).2 hj)
      simp only [coordDatum_P, if_pos hij] at h1
      exact hi h1
    · intro hj
      by_contra hij
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin r) => w i) ((hv j).1 hj)
      simp only [coordDatum_P, if_neg hij] at h1
      exact hi h1.symm
  · intro h j
    have hm : ∀ i, v i ≠ 0 → (i ∈ A j ↔ j ∈ J) := fun i hi => by
      rw [← h i hi]; simp [incident]
    constructor
    · intro hj
      ext i
      rw [coordDatum_P]
      split_ifs with hi
      · rfl
      · by_contra hne
        exact hi ((hm i (Ne.symm hne)).mpr hj)
    · intro hj
      ext i
      rw [coordDatum_P]
      split_ifs with hi
      · by_contra hne
        exact hj ((hm i hne).mp hi)
      · rfl

theorem coord_blockSpace_ne_bot (i : Fin r) :
    (coordDatum A c hc).blockSpace (incident A i) ≠ ⊥ := by
  intro h
  have hm : EuclideanSpace.single i (1 : ℝ) ∈ (coordDatum A c hc).blockSpace (incident A i) := by
    rw [mem_blockSpace_coord]
    intro k hk
    by_cases hki : k = i
    · rw [hki]
    · exact absurd (by simp [hki]) hk
  rw [h, Submodule.mem_bot] at hm
  have := congrArg (fun w : EuclideanSpace ℝ (Fin r) => w i) hm
  simp at this

/-- With distinct incidence patterns the blocks are the coordinate axes. -/
theorem coord_index (hinj : Function.Injective (incident A)) :
    ∃ σ : Fin (coordDatum A c hc).r ≃ Fin r,
      ∀ k, (coordDatum A c hc).pat k = incident A (σ k) := by
  let φ : Fin r → (coordDatum A c hc).Idx := fun i => ⟨incident A i, coord_blockSpace_ne_bot A c hc i⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro i k h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨J, hJ⟩
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hJ
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv0 (by ext i; exact hcon i)
      exact ⟨i, Subtype.ext ((mem_blockSpace_coord A c hc).mp hv i hi)⟩
  let e := Equiv.ofBijective φ hφ
  refine ⟨(coordDatum A c hc).enum.trans e.symm, fun k => ?_⟩
  have h1 : φ (e.symm ((coordDatum A c hc).enum k)) = (coordDatum A c hc).enum k :=
    e.apply_symm_apply _
  exact (congrArg Subtype.val h1).symm

theorem coord_r (hinj : Function.Injective (incident A)) : (coordDatum A c hc).r = r := by
  obtain ⟨σ, _⟩ := coord_index A c hc hinj
  simpa using Fintype.card_congr σ

/-- The coordinate projections commute, so `U = 0`. -/
theorem coord_dep : (coordDatum A c hc).dep = ⊥ := by
  rw [Datum.dep, Submodule.orthogonal_eq_bot_iff, eq_top_iff]
  intro x _
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp
    · intro i _ hik; simp [hik.symm]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine (le_iSup (coordDatum A c hc).blockSpace (incident A i)) ?_
  rw [mem_blockSpace_coord]
  intro k hk
  by_cases hki : k = i
  · rw [hki]
  · exact absurd (by simp [hki]) hk

theorem coord_Kstar (hinj : Function.Injective (incident A)) (hr : 2 ≤ r)
    (hr' : 2 ≤ (coordDatum A c hc).r) :
    (coordDatum A c hc).Kstar hr' = commutingConstant A c hr := by
  obtain ⟨σ, hσ⟩ := coord_index A c hc hinj
  refine commutingConstant_congr _ _ _ hr' hr σ fun j k => ?_
  rw [Datum.mem_blk, hσ]
  simp [incident]

/-- The sharp linear bound for coordinate data, with the combinatorial constant. -/
theorem coord_sharp
    (hBL : GeometricBrascampLieb ι (EuclideanSpace ℝ (Fin r)) (fun j => EuclideanSpace ℝ (A j)))
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A))
    (hr : 2 ≤ r) :
    (∀ μ, IsAdm μ → (coordDatum A c hc).klE μ ≤
      ENNReal.ofReal (commutingConstant A c hr * (coordDatum A c hc).deficit μ)) ∧
    ∃ X : ℝ → Measure (EuclideanSpace ℝ (Fin r)), ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      IsAdm (X t) ∧ 0 < (coordDatum A c hc).deficit (X t) ∧
      (coordDatum A c hc).klE (X t) =
        ENNReal.ofReal (commutingConstant A c hr * (coordDatum A c hc).deficit (X t)) := by
  have hG := coordDatum_geom A c hc hBL hbal
  have hr' : 2 ≤ (coordDatum A c hc).r := by rw [coord_r A c hc hinj]; exact hr
  rw [← coord_Kstar A c hc hinj hr hr']
  refine ⟨fun μ hμ => hG.klE_le (coord_dep A c hc) hr' hμ, ?_⟩
  obtain ⟨X, hX, _⟩ := hG.exists_sharp_family (coord_dep A c hc) hr'
  exact ⟨X, hX⟩

end Coord

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
