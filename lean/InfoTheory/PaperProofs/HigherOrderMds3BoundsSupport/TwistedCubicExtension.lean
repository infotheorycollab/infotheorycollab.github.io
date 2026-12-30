import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubicTangent

/-! Scalar extension for twisted-cubic projections and the conjugate cases of Theorem 3. -/

open scoped Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u v w

/-- Extending the projection matrix and the evaluation vectors along a field
embedding preserves surjectivity and all third-order MDS intersections. -/
theorem isProjectedMds3_map {K : Type u} {L : Type v} [Field K] [Field L]
    (φ : K →+* L) {n : ℕ} (hn : 3 ≤ n) {O : Fin 4 → K} {pts : Fin n → Option K}
    (h : IsProjectedMds3 O pts) :
    IsProjectedMds3 (φ ∘ O) (fun i => (pts i).map φ) := by
  obtain ⟨π, hsurj, hO, hmds⟩ := h
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let M := π.toMatrix'
  let πL := (M.map φ).mulVecLin
  have hRight : M.map φ * σ.toMatrix'.map φ = 1 := by
    have hm : M * σ.toMatrix' = 1 := by
      rw [show M = π.toMatrix' from rfl, ← LinearMap.toMatrix'_comp, hσ, LinearMap.toMatrix'_id]
    simpa [Matrix.map_mul] using congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A.map φ) hm
  have hπ (x : Fin 4 → K) : πL (φ ∘ x) = φ ∘ π x := by
    ext i
    change ((M.map φ).mulVec (φ ∘ x)) i = φ (π x i)
    rw [← RingHom.map_mulVec, show M = π.toMatrix' from rfl, LinearMap.toMatrix'_mulVec]
  refine ⟨πL, ?_, ?_, ?_⟩
  · intro y
    refine ⟨(σ.toMatrix'.map φ).mulVec y, ?_⟩
    change (M.map φ).mulVec ((σ.toMatrix'.map φ).mulVec y) = y
    rw [Matrix.mulVec_mulVec, hRight, Matrix.one_mulVec]
  · rw [hπ, hO]
    ext i
    exact map_zero φ
  · have hD (t : Option K) : twistedCubic (t.map φ) = φ ∘ twistedCubic t := by
      cases t <;> ext i <;> fin_cases i <;> simp [twistedCubic]
    simp_rw [hD, hπ]
    exact isMdsL_map_ringHom φ _ hmds fun A hA =>
      isMds_linearIndependent_of_le _ (mds3_implies_mds _ hmds) hn hA

private theorem isProjectedMds3_common_extension {F : Type u} {K : Type v} {L : Type w}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] {n : ℕ} (hn : 3 ≤ n) {O : Fin 4 → K} {pts : Fin n → Option F}
    (h : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    IsProjectedMds3 (algebraMap K L ∘ O) (fun i => liftOpt (pts i)) := by
  have hpts : (fun i => (liftOpt (F := F) (K := K) (pts i)).map (algebraMap K L)) =
      (fun i => liftOpt (F := F) (K := L) (pts i)) := by
    funext i
    cases pts i <;> simp [liftOpt, IsScalarTower.algebraMap_apply F K L]
  rw [← hpts]
  exact isProjectedMds3_map (algebraMap K L) hn h

private theorem mapped_center_ne_zero {K : Type v} {L : Type w} [Field K] [Field L]
    (φ : K →+* L) {O : Fin 4 → K} (hO : O ≠ 0) : φ ∘ O ≠ 0 := by
  intro h
  apply hO
  funext i
  apply φ.injective
  simpa [Function.comp_def] using congrFun h i

/-- Theorem 3(2), with the projection over `K` and the conjugate chord in any
common extension `L`, in particular `K ⋅ 𝔽_(q²)` inside an algebraic closure. -/
theorem thm3_imaginary_chord_over_extension {F : Type u} {K : Type v} {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {n : ℕ} (hn : 4 ≤ n) (pts : Fin n → Option F) (hpts : Function.Injective pts)
    (α : L) (hα : α ^ Fintype.card F ≠ α) (hα₂ : α ^ (Fintype.card F ^ 2) = α)
    (O : Fin 4 → K) (hO : O ≠ 0)
    (hchord : algebraMap K L ∘ O ∈
      Submodule.span L {twistedCubic (some α), twistedCubic (some (α ^ Fintype.card F))})
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    n.choose 2 ≤ 2 * (Fintype.card F + 1) := by
  classical
  exact thm3_imaginary_chord hn pts hpts α hα hα₂ _
    (mapped_center_ne_zero (algebraMap K L) hO) hchord
    (isProjectedMds3_common_extension (by omega) hproj)

/-- Theorem 3(4), including the tangency-point case. Proportionality to the
nonzero evaluation vector expresses equality of projective points. -/
theorem thm3_odd_conjugate_tangent_over_extension {F : Type u} {K : Type v} {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {n : ℕ} (hn : 4 ≤ n) (hodd : Odd (Fintype.card F))
    (pts : Fin n → Option F) (hpts : Function.Injective pts)
    (α : L) (hα : α ^ Fintype.card F ≠ α) (hα₂ : α ^ (Fintype.card F ^ 2) = α)
    (O : Fin 4 → K) (hO : O ≠ 0)
    (htan : algebraMap K L ∘ O ∈ twistedCubicTangent (some α))
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    ((∀ s : L, algebraMap K L ∘ O ≠ s • twistedCubic (some α)) →
      2 * n ≤ Fintype.card F + 5) ∧
    ((∃ s : L, algebraMap K L ∘ O = s • twistedCubic (some α)) →
      n.choose 2 ≤ 2 * (Fintype.card F + 1)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hoff
    have hdet : (1 : L) * (-α) - (-α ^ Fintype.card F) * 1 ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hα
    have hinfty : mobius 1 (-α ^ Fintype.card F) 1 (-α) (some α) = none := by
      simp [mobius]
    exact thm3_odd_conjugate_tangent hn hodd pts hpts α hα hα₂ _
      (mapped_center_ne_zero (algebraMap K L) hO)
      (sym3Action_tangent_normal_form _ _ _ _ _ hdet hinfty htan hoff)
      (isProjectedMds3_common_extension (by omega) hproj)
  · rintro ⟨s, hs⟩
    apply thm3_imaginary_chord_over_extension hn pts hpts α hα hα₂ O hO _ hproj
    rw [hs]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
