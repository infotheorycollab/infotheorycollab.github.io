import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Clipped

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real MeasureTheory Set
open scoped RealInnerProductSpace

/-- Geometry of a single nonempty clipped edge in the coordinates of its dual triangle. -/
structure EdgeData where
  A : ℝ
  B : ℝ
  C : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < A
  left : A ≤ B
  right : B ≤ C
  angles : A+B+C = π
  radius : 0 < s
  len : a < b
  lo : s^2+a^2 ≤ 49/36
  hi : s^2+b^2 ≤ 49/36

noncomputable def areaK (e : EdgeData) := 2*e.s^2*sin e.A*sin e.B*sin e.C
noncomputable def signedZ (e : EdgeData) (upper : Bool) := if upper then e.b else -e.a
noncomputable def edgeW (e : EdgeData) (upper : Bool) := e.s^2+(signedZ e upper)^2
noncomputable def edgeT (e : EdgeData) := triangleT e.A e.B e.C (e.s^2)
noncomputable def endFlux (e : EdgeData) (upper : Bool) :=
  areaK e * signedZ e upper * scalarQ (edgeW e upper) (edgeT e)
noncomputable def lineFlux (e : EdgeData) :=
  areaK e * ∫ z in e.a..e.b, weightedFlux e.A e.B e.C (e.s^2+z^2) e.s

theorem areaK_pos (e : EdgeData) : 0 < areaK e := by
  have a := e.pos
  have b := a.trans_le e.left
  have c := b.trans_le e.right
  have h := e.angles
  have p := sin_pos_of_pos_of_lt_pi a (by linarith)
  have q := sin_pos_of_pos_of_lt_pi b (by linarith)
  have r := sin_pos_of_pos_of_lt_pi c (by linarith)
  have hs := e.radius
  unfold areaK
  positivity

theorem line_sum (e : EdgeData) : ∑ i : Bool, endFlux e i ≤ lineFlux e := by
  have hc := clipped_edge e.pos e.left e.right e.angles e.radius e.len.le e.lo e.hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (areaK_pos e).le)
  simp [endFlux,edgePrimitive,edgeW,signedZ,edgeT,Fintype.sum_bool]
  <;> exact le_of_eq (by ring)

theorem end_cutoff (e : EdgeData) (i : Bool) (h : edgeW e i = 49/36) :
    0 < endFlux e i := by
  have z : 0 < signedZ e i := by
    have len := e.len
    cases i
    · simp [edgeW,signedZ] at h ⊢
      by_contra! hp
      nlinarith [e.hi]
    · simp [edgeW,signedZ] at h ⊢
      by_contra! hp
      nlinarith [e.lo]
  have hs := sq_pos_of_pos e.radius
  have ht := triangleT_le e.pos e.left e.right e.angles hs
  have hv : edgeT e ≤ 49/36 := ht.trans (by nlinarith [e.lo])
  unfold endFlux
  rw [h]
  exact mul_pos (mul_pos (areaK_pos e) z) (lt_trans (by norm_num) (cutoff_Q hv))

/-- Incidence data at one Voronoi vertex, in coordinates translated to the origin. -/
structure VertexData where
  p : Fin 4 → EuclideanSpace ℝ (Fin 3)
  n : Fin 4 → EuclideanSpace ℝ (Fin 3)
  l : Fin 4 → ℝ
  z : Fin 4 → ℝ
  K : Fin 4 → ℝ
  h : Fin 4 → ℝ
  w : ℝ
  T : ℝ
  pos : 0 < w
  clip : w ≤ 49/36
  vol : 0 < T
  sphere : ∀ i, ‖p i‖ ^ 2 = w
  weights : ∑ i, l i = 1
  center : ∑ i, l i • p i = 0
  plane : ∀ i j, ⟪p j, n i⟫ = (if j = i then h i else 0) - z i
  volume : ∀ i, K i * h i = 3*T

noncomputable def cornerFlux (v : VertexData) (i : Fin 4) :=
  v.K i * v.z i * scalarQ v.w (faceParameter v.p i)

theorem corner_sum (v : VertexData) : 0 ≤ ∑ i, cornerFlux v i := by
  have hz (i : Fin 4) := bary_height v.p v.l v.weights v.center i (v.n i)
    (v.z i) (v.h i) (v.K i) v.T (v.plane i) (v.volume i)
  simpa [cornerFlux] using (vertex_reduction v.p v.pos v.clip v.sphere v.l v.weights
    v.center v.K v.z v.vol zero_lt_one hz).1

/-- An edge endpoint shares the containing vertex's squared radius, the triangle area
and side-sum parameter, and the signed distance of the origin from the face plane. -/
def Linked (e : EdgeData) (b : Bool) (v : VertexData) (i : Fin 4) : Prop :=
  edgeW e b = v.w ∧ areaK e = v.K i ∧ edgeT e = faceParameter v.p i ∧ signedZ e b = v.z i

theorem linked_flux {e : EdgeData} {b : Bool} {v : VertexData} {i : Fin 4}
    (h : Linked e b v i) : endFlux e b = cornerFlux v i := by
  unfold endFlux cornerFlux
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- Cancellation and nonnegativity after summing the signed line integrals over a
finite set of clipped edges. The incidence equivalence records exactly two
endpoints per edge and four edge incidences per interior vertex. -/
theorem assembled_edges {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (E : I → EdgeData) (V : J → VertexData) (idx : (I × Bool) ≃ (J × Fin 4) ⊕ K)
    (inside : ∀ i b j f, idx (i,b) = Sum.inl (j,f) → Linked (E i) b (V j) f)
    (outside : ∀ i b k, idx (i,b) = Sum.inr k → edgeW (E i) b = 49/36) :
    0 ≤ ∑ i, lineFlux (E i) := by
  let F := fun t : I × Bool => endFlux (E t.1) t.2
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => line_sum (E i)))
  rw [← Fintype.sum_prod_type' (f := fun i b => endFlux (E i) b)]
  change 0 ≤ ∑ i, F i
  rw [← Equiv.sum_comp idx.symm F, Fintype.sum_sum_type]
  apply add_nonneg
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_nonneg
    intro j _
    apply le_trans (corner_sum (V j))
    apply Finset.sum_le_sum
    intro f _
    have h := idx.apply_symm_apply (Sum.inl (j,f))
    exact (linked_flux (inside _ _ _ _ h)).symm.le
  · apply Finset.sum_nonneg
    intro k _
    have h := idx.apply_symm_apply (Sum.inr k)
    exact (end_cutoff _ _ (outside _ _ _ h)).le

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
