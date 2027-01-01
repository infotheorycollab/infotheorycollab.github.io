import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.CubicForms
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FivePoints

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Cubic
open MvPolynomial MovingLines ArcBounds ConicModel
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F]

def star : Fin 3 → F := ![0,0,1]

lemma double_coeff {a : Fin 10 → F} (hn : form a ≠ 0) (h : 2 ≤ mvPolyMult (form a) star) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 4 = 0 := by
  have h0 : a 0 = 0 := by
    have he := (mvPolyMult_pos_iff hn).mp (show 0 < mvPolyMult (form a) star by omega)
    simpa [form,star] using he
  have hz (i : Fin 3) : (shiftPoly (form a) star).coeff (Finsupp.single i 1) = 0 := by
    by_contra he
    have hu := (mvPolyMult_le_of_mem_support (mem_support_iff.mpr he)).trans_eq
      (monomDeg_single _ _)
    omega
  have hne (i : Fin 3) : 0 ≠ (Finsupp.single i 1 : Fin 3 →₀ ℕ) := by
    intro h; have he := DFunLike.congr_fun h i; simp at he
  have hd (i j : Fin 3) (hi : i ≠ j) :
      (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h; have he := DFunLike.congr_fun h i; simp [Finsupp.single_apply,hi,hi.symm] at he
  have h1 := hz 1
  have h4 := hz 0
  simp [shiftPoly,form,star,h0,pow_succ,mul_add,add_mul,mul_assoc,coeff_X_mul',coeff_X,
    coeff_C_mul,coeff_C,hne,hd 0 1 (by decide),hd 1 0 (by decide),
    hd 2 0 (by decide),hd 2 1 (by decide)] at h1 h4
  exact ⟨h0,h1,h4⟩

/-- On the line u p₀ + v p*, normalization and the double point leave
u³ + c u²v. Contact of order exactly two is equivalent to c ≠ 0. -/
def Transverse (P : Plane F) (p : Fin 3 → F) : Prop :=
  linSubst (columns (basePoint 2) 0 p) P ≠ X 0^3

lemma coordinates (p : Fin 3 → F) (hp : p 1 ≠ 0 ∨ p 2 ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧
      T.mulVec (basePoint 2) = basePoint 2 ∧ T.mulVec star = p ∧
      T * !![1,0,0;0,0,0;0,0,1] = columns (basePoint 2) 0 p := by
  rcases hp with h|h
  · refine ⟨!![1,0,p 0;0,0,p 1;0,1,p 2],by simp [Matrix.det_fin_three,h],?_,?_,?_⟩
    all_goals first | ext i j | ext i
    all_goals fin_cases i <;> (try fin_cases j) <;>
      simp [basePoint,star,columns,Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_three]
  · refine ⟨!![1,0,p 0;0,1,p 1;0,0,p 2],by simp [Matrix.det_fin_three,h],?_,?_,?_⟩
    all_goals first | ext i j | ext i
    all_goals fin_cases i <;> (try fin_cases j) <;>
      simp [basePoint,star,columns,Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_three]

theorem double_pencil {P : Plane F} (hh : P.IsHomogeneous 3)
    (h0 : eval (basePoint 2) P = 1) {p : Fin 3 → F} (hp : p 1 ≠ 0 ∨ p 2 ≠ 0)
    (hd : 2 ≤ mvPolyMult P p) (ht : Transverse P p) :
    ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) F, (linearPencil A).det = P ∧
      ((linearPencil A).map (eval p)).rank = 1 ∧
      ∀ x : Fin 3 → F, eval x P = 0 → ((linearPencil A).map (eval x)).rank ≤ 2 := by
  obtain ⟨T,hT,he,hp',hm⟩ := coordinates p hp
  have hn : P ≠ 0 := fun h => by simp [h] at h0
  have ht1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  have ht2 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  obtain ⟨a,ha⟩ := expansion _ (homogeneous T hh)
  have h9 : a 9 = 1 := by
    have h := congrArg (eval (basePoint 2)) ha
    rw [eval_linSubst,he,h0] at h
    simpa [basePoint,form] using h.symm
  have hne : form a ≠ 0 := by intro h; have := congrArg (eval (basePoint 2)) h;simp [form,basePoint,h9] at this
  have hD : 2 ≤ mvPolyMult (form a) star := by
    rw [← ha,mvPolyMult_linSubst_eq ht1 ht2 _ _ hn,hp'];exact hd
  obtain ⟨ha0,ha1,ha4⟩ := double_coeff hne hD
  have hc : a 7 ≠ 0 := by
    intro hz
    apply ht
    rw [← hm,← linSubst_mul,ha]
    simp [linSubst,form,ha0,ha1,ha4,h9,hz,Fin.sum_univ_three]
  refine thm_syzygy_c_cubic P p T T⁻¹ ht1 ht2 he hp' (a 7) (a 5) (a 2) (a 8) (a 6) (a 3) hc ?_
  rw [ha]
  simp [form,ha0,ha1,ha4,h9]
  ring

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Cubic
