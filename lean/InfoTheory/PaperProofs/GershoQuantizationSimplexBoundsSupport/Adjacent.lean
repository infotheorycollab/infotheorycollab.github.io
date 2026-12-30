import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Star
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Gluing
import Mathlib.Topology.LocallyFinite

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem other_cell {ι : Type*} (C : ι → Set E) (localFin : LocallyFinite C)
    (closed : ∀ i, IsClosed (C i)) (cover : ∀ q, ∃ i, q ∈ C i)
    (i : ι) (q : E) (hq : q ∉ interior (C i)) :
    ∃ j, j ≠ i ∧ q ∈ C j := by
  let U := ⋃ j : {j // j ≠ i}, C j
  have hc : IsClosed U :=
    (localFin.comp_injective Subtype.val_injective).isClosed_iUnion (fun _ => closed _)
  have h : q ∈ U := by
    by_contra hn
    apply hq
    have incl : Uᶜ ⊆ C i := by
      intro p hp
      obtain ⟨j,hj⟩ := cover p
      by_cases eq : j = i
      · rwa [← eq]
      · exact False.elim (hp (Set.mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩))
    exact interior_maximal incl hc.isOpen_compl hn
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact ⟨j,j.property,hj⟩

theorem outside_interior (A : Set E) (q v : E) (hv : v ≠ 0)
    (support : ∀ x ∈ A, 0 ≤ ⟪x,v⟫) (hq : ⟪q,v⟫ = 0) :
    q ∉ interior (convexHull ℝ A) := by
  intro hi
  have sub : convexHull ℝ A ⊆ {x | 0 ≤ ⟪x,v⟫} := by
    apply convexHull_min (fun x hx => support x hx)
    intro x hx y hy a b ha hb _
    change 0 ≤ ⟪a • x + b • y,v⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have mem : q ∈ closure (openSegment ℝ q (-v)) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨x,hx,a,b,ha,hb,hab,rfl⟩ := mem_closure_iff.mp mem
    (interior (convexHull ℝ A)) isOpen_interior hi
  have h : 0 ≤ ⟪a • q + b • (-v),v⟫ := sub (interior_subset hx)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq, inner_neg_left,
    real_inner_self_eq_norm_sq] at h
  linarith [mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr hv))]

theorem face_neighbor {ι : Type*} (X : Set E) (A : ι → Set E) (c : ι → E) (W : ℝ)
    (sites : ∀ i, A i ⊆ X) (sphere : ∀ i, ∀ p ∈ A i, ‖p-c i‖ ^ 2 = W)
    (empty : ∀ i, ∀ p ∈ X, W ≤ ‖p-c i‖ ^ 2)
    (centers : ∀ i, c i ∈ interior (convexHull ℝ (A i)))
    (closed : ∀ i, IsClosed (convexHull ℝ (A i)))
    (cover : ∀ x : E, ∃ i, x ∈ convexHull ℝ (A i))
    (disjoint : ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (A i)))
      (interior (convexHull ℝ (A j))))
    (lf : LocallyFinite (fun i => convexHull ℝ (A i)))
    (i : ι) (a b d v : E) (hv : v ≠ 0)
    (support : ∀ x ∈ A i, 0 ≤ ⟪x,v⟫)
    (ha : a ∈ A i) (hb : b ∈ A i) (hd : d ∈ A i)
    (va : ⟪a,v⟫ = 0) (vb : ⟪b,v⟫ = 0) (vd : ⟪d,v⟫ = 0) :
    ∃ j, j ≠ i ∧ a ∈ A j ∧ b ∈ A j ∧ d ∈ A j := by
  have ties := (glue_cells X A c W sites sphere empty centers closed cover disjoint).1
  let q := (2/3 : ℝ) • ((1/2 : ℝ) • a + (1/2 : ℝ) • b) + (1/3 : ℝ) • d
  have hq : ⟪q,v⟫ = 0 := by
    simp [q, inner_add_left, real_inner_smul_left, va, vb, vd]
  obtain ⟨j,hj,hqj⟩ := other_cell _ lf closed cover i q
    (outside_interior _ q v hv support hq)
  have upper := (power_hull (c j) (c i) (A j) Set.univ (by
    intro x hx
    refine ⟨?_, fun _ => Set.mem_univ _⟩
    rw [powerGap, sphere j x hx]
    exact sub_nonneg.mpr (empty i x (sites j hx))) q hqj).1
  have le : powerGap (c i) (c j) q ≤ 0 := by unfold powerGap at *; linarith
  unfold q at le
  rw [power_affine _ _ _ _ _ _ (by norm_num), power_affine _ _ _ _ _ _ (by norm_num)] at le
  have low (x : E) (hx : x ∈ A i) : 0 ≤ powerGap (c i) (c j) x := by
    rw [powerGap, sphere i x hx]
    exact sub_nonneg.mpr (empty j x (sites i hx))
  have force (x : E) (hx : x ∈ A i) (h : powerGap (c i) (c j) x = 0) : x ∈ A j := by
    rw [powerGap, sphere i x hx, sub_eq_zero] at h
    exact ties j x (sites i hx) h
  refine ⟨j,hj,force a ha ?_,force b hb ?_,force d hd ?_⟩ <;>
    linarith [low a ha, low b hb, low d hd]

variable [Module.Finite ℝ E]

/-- In a locally finite covering by equal-radius empty-sphere cells with
disjoint interiors and interior centers, no edge can be incident only to
regular tetrahedra. Midpoint coordinates put that edge at ±e. -/
theorem no_regular_edge {ι : Type*} (X : Set E) (A : ι → Set E) (c : ι → E) (W : ℝ)
    (sites : ∀ i, A i ⊆ X) (sphere : ∀ i, ∀ p ∈ A i, ‖p-c i‖ ^ 2 = W)
    (empty : ∀ i, ∀ p ∈ X, W ≤ ‖p-c i‖ ^ 2)
    (centers : ∀ i, c i ∈ interior (convexHull ℝ (A i)))
    (closed : ∀ i, IsClosed (convexHull ℝ (A i)))
    (cover : ∀ x : E, ∃ i, x ∈ convexHull ℝ (A i))
    (disjoint : ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (A i)))
      (interior (convexHull ℝ (A j))))
    (lf : LocallyFinite (fun i => convexHull ℝ (A i)))
    (dim : Module.finrank ℝ E = 3) (e : E) (he : 0 < ‖e‖)
    (start : ∃ i, e ∈ A i ∧ -e ∈ A i ∧ ∃ x ∈ A i, x ≠ e ∧ x ≠ -e)
    (tetra : ∀ i, e ∈ A i → -e ∈ A i → ∀ x ∈ A i, x ≠ e → x ≠ -e →
      ∃ y, A i = {e,-e,x,y} ∧ c i = (1/4 : ℝ) • (x+y) ∧
        ‖x-e‖ = 2*‖e‖ ∧ ‖x+e‖ = 2*‖e‖ ∧ ‖y-e‖ = 2*‖e‖ ∧
        ‖y+e‖ = 2*‖e‖ ∧ ‖x-y‖ = 2*‖e‖) : False := by
  let R (x y : E) := ∃ i, A i = {e,-e,x,y} ∧ c i = (1/4 : ℝ) • (x+y) ∧
    ‖x-e‖ = 2*‖e‖ ∧ ‖x+e‖ = 2*‖e‖ ∧ ‖y-e‖ = 2*‖e‖ ∧
    ‖y+e‖ = 2*‖e‖ ∧ ‖x-y‖ = 2*‖e‖
  apply star_obstruction dim e he R
  · obtain ⟨i,ha,hb,x,hx,h₁,h₂⟩ := start
    obtain ⟨y,hy⟩ := tetra i ha hb x hx h₁ h₂
    exact ⟨x,y,i,hy⟩
  · rintro x y ⟨_,_,_,a,b,_,_,h⟩
    exact ⟨a,b,h⟩
  · rintro x y ⟨i,hA,hc,hx,hx',hy,hy',hxy⟩
    let v := x - (1/3 : ℝ) • y
    have x₁ := norm_sub_sq_real x e
    have x₂ := norm_add_sq_real x e
    have y₁ := norm_sub_sq_real y e
    have y₂ := norm_add_sq_real y e
    have xy := norm_sub_sq_real x y
    rw [hx] at x₁
    rw [hx'] at x₂
    rw [hy] at y₁
    rw [hy'] at y₂
    rw [hxy] at xy
    have ve : ⟪e,v⟫ = 0 := by
      rw [real_inner_comm]
      unfold v
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    have vy : ⟪y,v⟫ = 0 := by
      unfold v
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm x y]
      linarith
    have vx : 0 < ⟪x,v⟫ := by
      unfold v
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [sq_pos_of_pos he]
    have hv : v ≠ 0 := by intro h; simp [h] at vx
    have vb : ⟪-e,v⟫ = 0 := by rw [inner_neg_left, ve, neg_zero]
    have hs : ∀ p ∈ A i, 0 ≤ ⟪p,v⟫ := by
      rw [hA]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> linarith
    obtain ⟨j,hji,ha,hb,hd⟩ := face_neighbor X A c W sites sphere empty centers
      closed cover disjoint lf i e (-e) y v hv hs (by simp [hA]) (by simp [hA])
      (by simp [hA]) ve vb vy
    have ne : y ≠ e := by
      intro h
      rw [h, sub_self, norm_zero] at hy
      linarith
    have ne' : y ≠ -e := by
      intro h
      rw [h, neg_add_cancel, norm_zero] at hy'
      linarith
    obtain ⟨z,hz⟩ := tetra j ha hb y hd ne ne'
    refine ⟨z,⟨j,hz⟩,?_⟩
    intro eq
    have heq : c j = c i := by rw [hz.2.1, hc, eq, add_comm y x]
    exact Set.disjoint_left.mp (disjoint j i hji) (centers j) (by rw [heq]; exact centers i)
  · rintro x y a b ⟨i,hA,hc,_⟩ ⟨j,hB,_⟩
    rw [← hc, sphere i x (by simp [hA])]
    exact empty i a (sites j (by simp [hB]))

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
