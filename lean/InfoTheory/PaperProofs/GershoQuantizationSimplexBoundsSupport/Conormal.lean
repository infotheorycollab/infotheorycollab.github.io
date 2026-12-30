import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Assembly
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Spatial

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real MeasureTheory

noncomputable def conormal (s z A : ℝ) := facetComponent (s*sin A) z (s*cos A)

theorem conormal_formula (s z A : ℝ) :
    conormal s z A = 1/15*s^2*sideValue (s^2+z^2) s A := by
  have h : (s*sin A)^2+(s*cos A)^2=s^2 := by linear_combination s^2*sin_sq_add_cos_sq A
  unfold conormal facetComponent sideValue
  rw [h]
  ring

noncomputable def sixFacets (e : EdgeData) (z : ℝ) :=
  2 * (conormal e.s z e.A + conormal e.s z e.B + conormal e.s z e.C)

theorem six_formula (e : EdgeData) (z : ℝ) :
    sixFacets e z = 2/15 * areaK e * weightedFlux e.A e.B e.C (e.s^2+z^2) e.s := by
  have h : e.s^2 * (sin e.A*cos e.A + sin e.B*cos e.B + sin e.C*cos e.C) = areaK e := by
    rw [triangle_sum e.angles]
    unfold areaK
    ring
  have hn : sin e.A*cos e.A + sin e.B*cos e.B + sin e.C*cos e.C ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at h
    exact (areaK_pos e).ne h
  unfold sixFacets weightedFlux
  rw [conormal_formula,conormal_formula,conormal_formula,← h]
  field_simp

theorem six_integral (e : EdgeData) :
    (∫ z in e.a..e.b, sixFacets e z) = 2/15 * lineFlux e := by
  simp_rw [six_formula]
  rw [intervalIntegral.integral_const_mul,lineFlux,mul_assoc]

theorem boundary_total {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (E : I → EdgeData) (V : J → VertexData) (idx : (I × Bool) ≃ (J × Fin 4) ⊕ K)
    (inside : ∀ i b j f, idx (i,b) = Sum.inl (j,f) → Linked (E i) b (V j) f)
    (outside : ∀ i b k, idx (i,b) = Sum.inr k → edgeW (E i) b = 49/36) :
    0 ≤ ∑ i, ∫ z in (E i).a..(E i).b, sixFacets (E i) z := by
  simp_rw [six_integral]
  rw [← Finset.mul_sum]
  exact mul_nonneg (by norm_num) (assembled_edges E V idx inside outside)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
