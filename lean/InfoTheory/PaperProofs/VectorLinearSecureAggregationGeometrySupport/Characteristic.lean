import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicPencil
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.IntegerPair

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.IntegerPair
open MvPolynomial MovingLines ArcBounds ConicModel VLSAInstance UniformInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {F : Type} [Field F] {p : ℕ} [CharP F p]

def T : Matrix (Fin 3) (Fin 3) F := !![-5,3,0;2,0,0;-5,0,3]

lemma eval_conic (x : Fin 3 → F) :
    eval x (linSubst T Q) =
    3*(7*x 0^2-5*x 0*x 1-5*x 0*x 2+3*x 1*x 2) := by
  rw [eval_linSubst]
  simp [T,Q,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

lemma on_conic (i : Fin 5) : eval (U i) (linSubst T Q : Plane F) = 0 := by
  rw [eval_conic]
  fin_cases i <;> simp [U] <;> ring <;> simp

include p in
theorem jump [Fintype F] [DecidableEq F] (hp : 7 ≤ p) :
    ∃ inst : VLSAInstance F 2 1 5, inst.F = A ∧ inst.G = B ∧
    Uniform inst.F 2 ∧ Uniform (stackMatrix inst.F inst.G) 3 ∧
    (p = 7 → inst.R_lin = inst.P_bin ∧ inst.R_Z_lin_star = 3/5) ∧
    (11 ≤ p → inst.R_lin = upwardHull (convexHull ℝ (insert (half 5) inst.P_bin)) ∧
      inst.R_Z_lin_star = 1/2) := by
  obtain ⟨inst,H,hA,hB,h1,h2,hF,hG⟩ := instance_exists (F := F) hp
  have hx (i : Fin 5) : point H i = U i := by
    ext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp [point,h1,h2]
  have hs : Separate (point H) := by
    intro i j hij
    rw [hx,hx]
    exact ⟨1,2,(minors hp).1 i j hij⟩
  have hn (i : Fin 5) : point H i ≠ 0 := by
    intro hz
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨a,b,hab⟩ := hs i j hj.symm
    simp [hz] at hab
  have ht : (T (F := F)).det ≠ 0 := by
    have ht' : (T (F := F)).det = -(2*3*3 : F) := by simp [T,Matrix.det_fin_three];ring; simp
    rw [ht']
    have ht2 : (2:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 2 (by decide) (by omega)
    have ht3 : (3:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 3 (by decide) (by omega)
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht2 ht3) ht3)
  have hq := split_image hn hs ht (fun _ => 1)
    (fun i => Or.inl ⟨rfl,by rw [hx]; exact on_conic _⟩)
  have hv := valid (M := 2) (d := 2) (by decide) hG
  have h0 : eval (basePoint 2) (linSubst T Q : Plane F) = 3*7 := by
    rw [eval_conic];simp [basePoint]
  refine ⟨inst,hA,hB,hF,hG,?_,?_⟩
  · intro he
    have hh : (7:F) = 0 := by
      have h := (CharP.cast_eq_zero_iff F p 7).mpr (by rw [he])
      simpa using h
    obtain ⟨hr,_,hs⟩ := conic_inside H hq (by rw [h0,hh,mul_zero]) (by decide) hv
    exact ⟨hr,by norm_num at hs ⊢; exact hs⟩
  · intro he
    have h3 : (3:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 3 (by decide) (by omega)
    have h7 : (7:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 7 (by decide) (by omega)
    have ho := h0.trans_ne (mul_ne_zero h3 h7)
    have hhalf : half 5 ∈ inst.R_lin_single 2 :=
      split_single H T ho (fun _ => 1) (fun i => Or.inr ⟨rfl,by rw [hx];exact on_conic _⟩)
    obtain ⟨_,hr,_,hs⟩ := conic_outside H hq ho (by decide) hv hhalf
    exact ⟨hr,hs⟩
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.IntegerPair
