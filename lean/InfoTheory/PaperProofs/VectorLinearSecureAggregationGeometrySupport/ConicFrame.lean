import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicPencil

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K M : ℕ}

/-- A conic through the coordinate triangle with no linear component is split. -/
lemma triangle {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ S : Matrix (Fin 3) (Fin 3) F, S.det ≠ 0 ∧ ∀ x : Fin 3 → F,
    eval x (linSubst S Q) = 0 ↔ a*x 0*x 1 + b*x 0*x 2 + c*x 1*x 2 = 0 := by
  let S : Matrix (Fin 3) (Fin 3) F := !![b/c,1,0;0,1,0;0,1,b/a]
  refine ⟨S,by simp [S,Matrix.det_fin_three,ha,hb,hc],fun x => ?_⟩
  have he : eval x (linSubst S Q) =
      b/(a*c)*(a*x 0*x 1 + b*x 0*x 2 + c*x 1*x 2) := by
    rw [eval_linSubst]
    simp [Q,S,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    field_simp; ring
  rw [he,mul_eq_zero,or_iff_right (div_ne_zero hb (mul_ne_zero ha hc))]

lemma frame [Fintype F] [DecidableEq F] {P : Plane F} (hp : Irreducible P) (hh : P.IsHomogeneous 2)
    {R : Matrix (Fin 3) (Fin 3) F} (hr : R.det ≠ 0) (h : ∀ j, eval (fun i => R i j) P = 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧ ∀ x, eval x (linSubst T Q) = 0 ↔ eval x P = 0 := by
  classical
  have hinv := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr)
  have hnu (A : Plane F) (ha : eval 0 A = 0) : ¬ IsUnit (linSubst R⁻¹ A) := by
    intro hunit
    have hn := (hunit.map (eval 0)).ne_zero
    rw [eval_linSubst,Matrix.mulVec_zero] at hn
    exact hn ha
  have hf (A B : Plane F) (ha : eval 0 A = 0) (hb : eval 0 B = 0)
      (hm : linSubst R P = A * B) : False := by
    have he := congrArg (linSubst R⁻¹) hm
    rw [linSubst_mul,hinv,linSubst_one] at he
    exact (hp.isUnit_or_isUnit (he.trans (map_mul _ _ _))).elim (hnu _ ha) (hnu _ hb)
  obtain ⟨u,a,b,v,c,w,he⟩ := plane_quadratic_expansion _ (homogeneous R hh)
  have hv (j : Fin 3) : eval (Pi.single j 1) (linSubst R P) = 0 := by
    rw [eval_linSubst,Matrix.mulVec_single_one]
    exact h j
  have hu : u = 0 := by simpa [he,Pi.single_apply] using hv 0
  have hv' : v = 0 := by simpa [he,Pi.single_apply] using hv 1
  have hw : w = 0 := by simpa [he,Pi.single_apply] using hv 2
  simp [hu,hv',hw] at he
  have ha : a ≠ 0 := by
    intro hz
    exact hf (X 2) (C b*X 0+C c*X 1) (by simp) (by simp) (by rw [he,hz];simp;ring)
  have hb : b ≠ 0 := by
    intro hz
    exact hf (X 1) (C a*X 0+C c*X 2) (by simp) (by simp) (by rw [he,hz];simp;ring)
  have hc : c ≠ 0 := by
    intro hz
    exact hf (X 0) (C a*X 1+C b*X 2) (by simp) (by simp) (by rw [he,hz];simp;ring)
  obtain ⟨S,hs,hs'⟩ := triangle ha hb hc
  refine ⟨S*R⁻¹,by simp [hs,hr],fun x => ?_⟩
  rw [← linSubst_mul,eval_linSubst,hs']
  have ht := congrArg (eval (R⁻¹.mulVec x)) he
  rw [eval_linSubst,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec] at ht
  simp only [ht,map_add,map_mul,eval_C,eval_X]

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
