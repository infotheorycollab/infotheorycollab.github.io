import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubic

/-! Geometric tangent membership gives the normal forms used in Theorem 3. -/

open scoped Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u v

variable {L : Type u} [Field L]

/-- The affine derivative, using the local parameter `1/t` at infinity. -/
def twistedCubicDeriv : Option L → (Fin 4 → L)
  | none => ![0, 0, 1, 0]
  | some t => ![0, 1, 2 * t, 3 * t ^ 2]

/-- The two-dimensional vector space representing the projective tangent. -/
def twistedCubicTangent (t : Option L) : Submodule L (Fin 4 → L) :=
  Submodule.span L {twistedCubic t, twistedCubicDeriv t}

/-- When the point is sent to infinity, its derivative acquires a nonzero
coefficient in the infinity tangent direction, in every characteristic. -/
private theorem sym3Action_deriv_to_infty (a b c d : L) (t : Option L)
    (hdet : a * d - b * c ≠ 0) (hinfty : mobius a b c d t = none) :
    ∃ r s : L, r ≠ 0 ∧
      (sym3Action a b c d).mulVec (twistedCubicDeriv t) =
        r • twistedCubicDeriv none + s • twistedCubic none := by
  classical
  cases t with
  | none =>
    have hc : c = 0 := by
      by_contra h
      simp [mobius, h] at hinfty
    subst c
    have ha : a ≠ 0 := fun h => hdet (by simp [h])
    have hd : d ≠ 0 := fun h => hdet (by simp [h])
    refine ⟨a ^ 2 * d, 3 * a ^ 2 * b, mul_ne_zero (pow_ne_zero _ ha) hd, ?_⟩
    ext i
    fin_cases i <;>
      simp [sym3Action, twistedCubicDeriv, twistedCubic, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]
  | some t =>
    have hcd : c * t + d = 0 := by
      by_contra h
      simp [mobius, h] at hinfty
    have hd : d = -c * t := by linear_combination hcd
    subst d
    have hc : c ≠ 0 := fun h => hdet (by simp [h])
    have hnum : a * t + b ≠ 0 := by
      intro h
      apply hdet
      linear_combination -c * h
    refine ⟨c * (a * t + b) ^ 2, 3 * a * (a * t + b) ^ 2,
      mul_ne_zero hc (pow_ne_zero _ hnum), ?_⟩
    ext i
    fin_cases i <;>
      simp [sym3Action, twistedCubicDeriv, twistedCubic, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] <;> ring

/-- Every tangent center other than the point of tangency has the required
normal form after moving the tangency point to infinity. -/
theorem sym3Action_tangent_normal_form (a b c d : L) (t : Option L)
    (hdet : a * d - b * c ≠ 0) (hinfty : mobius a b c d t = none)
    {O : Fin 4 → L} (hO : O ∈ twistedCubicTangent t)
    (hoff : ∀ s : L, O ≠ s • twistedCubic t) :
    ∃ sc γ : L, sc ≠ 0 ∧ (sym3Action a b c d).mulVec O = sc • ![0, 0, 1, γ] := by
  obtain ⟨r, hr, hpoint⟩ := sym3Action_twistedCubic a b c d hdet t
  rw [hinfty] at hpoint
  obtain ⟨u, v, hu, hderiv⟩ := sym3Action_deriv_to_infty a b c d t hdet hinfty
  rw [twistedCubicTangent, Submodule.mem_span_pair] at hO
  obtain ⟨s, w, heq⟩ := hO
  have hw : w ≠ 0 := by
    intro h
    exact hoff s (by simpa [h] using heq.symm)
  have hsc : w * u ≠ 0 := mul_ne_zero hw hu
  refine ⟨w * u, (s * r + w * v) / (w * u), hsc, ?_⟩
  rw [← heq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpoint, hderiv]
  ext i
  fin_cases i <;> simp [twistedCubicDeriv, twistedCubic, mul_div_cancel₀ _ hsc]

private theorem mobius_infty_lift {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    (a b c d : F) (t : Option F) (ht : mobius a b c d t = none) :
    mobius (algebraMap F K a) (algebraMap F K b) (algebraMap F K c) (algebraMap F K d)
      (liftOpt t) = none := by
  classical
  cases t with
  | none =>
    have hc : c = 0 := by
      by_contra h
      simp [mobius, h] at ht
    simp [liftOpt, mobius, hc]
  | some t =>
    have hcd : c * t + d = 0 := by
      by_contra h
      simp [mobius, h] at ht
    have hmap : algebraMap F K c * algebraMap F K t + algebraMap F K d = 0 := by
      rw [← map_mul, ← map_add, hcd, map_zero]
    simp [liftOpt, mobius, hmap]

/-- Theorem 3(3), stated using geometric membership in the rational tangent. -/
theorem thm3_rational_tangent_geometric {F : Type u} {K : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [DecidableEq K] [Algebra F K] {n : ℕ} (hn : 4 ≤ n)
    (pts : Fin n → Option F) (hpts : Function.Injective pts) (t : Option F)
    (O : Fin 4 → K) (hO : O ∈ twistedCubicTangent (liftOpt t))
    (hoff : ∀ s : K, O ≠ s • twistedCubic (liftOpt t))
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    (n - 1).choose 2 ≤ if ringChar F = 2 then 2 * (Fintype.card F - 1) else 2 * Fintype.card F := by
  have hO_ne : O ≠ 0 := by simpa using hoff 0
  apply thm3_rational_tangent hn pts hpts t O hO_ne _ hproj
  intro a b c d hdet hmap
  have hdetK : algebraMap F K a * algebraMap F K d -
      algebraMap F K b * algebraMap F K c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero (algebraMap F K)).mpr hdet
  exact sym3Action_tangent_normal_form _ _ _ _ _ hdetK
    (mobius_infty_lift a b c d t hmap) hO hoff

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
