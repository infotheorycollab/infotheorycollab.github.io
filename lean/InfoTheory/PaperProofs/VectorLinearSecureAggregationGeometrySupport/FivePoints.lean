import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFrame

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K : ℕ}

def columns (x y z : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => ![x,y,z] j i

def Arc (x : Fin K → Fin 3 → F) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (columns (x i) (x j) (x k)).det ≠ 0

lemma arc_transform {x : Fin K → Fin 3 → F} (h : Arc x)
    {R : Matrix (Fin 3) (Fin 3) F} (hr : R.det ≠ 0) :
    Arc (fun i => R.mulVec (x i)) := by
  intro i j k hij hik hjk
  have he : columns (R.mulVec (x i)) (R.mulVec (x j)) (R.mulVec (x k)) =
      R * columns (x i) (x j) (x k) := by
    ext a b; fin_cases b <;> rfl
  rw [he,Matrix.det_mul]
  exact mul_ne_zero hr (h i j k hij hik hjk)

/-- The coefficients in triangle coordinates are obtained by crossing
the two remaining rows of pairwise products. -/
lemma five_points {x : Fin 5 → Fin 3 → F} (h : Arc x) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧
      ∀ i, eval (x i) (linSubst T Q) = 0 := by
  let R := columns (x 0) (x 1) (x 2)
  have hr : R.det ≠ 0 := h 0 1 2 (by decide) (by decide) (by decide)
  have hi := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hr)
  let u (i : Fin 5) := R⁻¹.mulVec (x i)
  have hu : Arc u := arc_transform h (by simp [hr])
  have hb (j : Fin 3) : u (Fin.castLE (by decide : 3 ≤ 5) j) = Pi.single j 1 := by
    have he : x (Fin.castLE (by decide : 3 ≤ 5) j) = R.mulVec (Pi.single j 1) := by
      rw [Matrix.mulVec_single_one]
      fin_cases j <;> rfl
    unfold u
    rw [he,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  have h0 : u 0 = Pi.single 0 1 := hb 0
  have h1 : u 1 = Pi.single 1 1 := hb 1
  have h2 : u 2 = Pi.single 2 1 := hb 2
  let y := u 3
  let z := u 4
  have hy0 : y 0 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y] using
      hu 3 1 2 (by decide) (by decide) (by decide)
  have hz0 : z 0 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,z] using
      hu 4 1 2 (by decide) (by decide) (by decide)
  have hm0 : y 1*z 2 - y 2*z 1 ≠ 0 := by
    have ht := hu 0 3 4 (by decide) (by decide) (by decide)
    apply Eq.trans_ne _ ht
    simp [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y,z] <;> ring
  have hy1 : y 1 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y] using
      hu 3 2 0 (by decide) (by decide) (by decide)
  have hz1 : z 1 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,z] using
      hu 4 2 0 (by decide) (by decide) (by decide)
  have hm1 : y 2*z 0 - y 0*z 2 ≠ 0 := by
    have ht := hu 1 3 4 (by decide) (by decide) (by decide)
    apply Eq.trans_ne _ ht
    simp [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y,z] <;> ring
  have hy2 : y 2 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y] using
      hu 3 0 1 (by decide) (by decide) (by decide)
  have hz2 : z 2 ≠ 0 := by
    simpa [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,z] using
      hu 4 0 1 (by decide) (by decide) (by decide)
  have hm2 : y 0*z 1 - y 1*z 0 ≠ 0 := by
    have ht := hu 2 3 4 (by decide) (by decide) (by decide)
    apply Eq.trans_ne _ ht
    simp [columns,Matrix.det_fin_three,h0,h1,h2,Pi.single_apply,y,z] <;> ring
  obtain ⟨S,hs,he⟩ := triangle (mul_ne_zero (mul_ne_zero hy2 hz2) hm2)
    (mul_ne_zero (mul_ne_zero hy1 hz1) hm1) (mul_ne_zero (mul_ne_zero hy0 hz0) hm0)
  refine ⟨S*R⁻¹,by simp [hr,hs],fun i => ?_⟩
  rw [← linSubst_mul,eval_linSubst,he]
  change _ * u i 0 * u i 1 + _ * u i 0 * u i 2 + _ * u i 1 * u i 2 = 0
  fin_cases i <;> simp [h0,h1,h2,Pi.single_apply,y,z] <;> ring

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
