import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Root existence from the BSSC Krawczyk certificate

The interval program verifies containment of the correction map in its box and
bounds the row sums of its derivative. This is the fixed-point implication of those bounds.
-/

open Set
open scoped NNReal

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

/-- The interval Jacobian row sums bound its action in the box's maximum norm. -/
theorem krawczyk_matrix_norm_le_of_row_sum {n : ℕ} (M : Fin n → Fin n → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hRows : ∀ i, ∑ j, |M i j| ≤ q) (v : Fin n → ℝ) :
    ‖(fun i => ∑ j, M i j * v j)‖ ≤ q * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg v))).mpr fun i => ?_
  calc ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |M i j| * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Real.norm_eq_abs (M i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ q * ‖v‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hRows i) (norm_nonneg _)

/-- The same row-sum certificate bounds the operator norm of the derivative. -/
theorem krawczyk_operator_norm_le_of_row_sum {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (M : Fin n → Fin n → ℝ) (q : ℝ≥0)
    (hMatrix : ∀ v, L v = fun i => ∑ j, M i j * v j)
    (hRows : ∀ i, ∑ j, |M i j| ≤ (q : ℝ)) :
    ‖L‖₊ ≤ q := by
  change ‖L‖ ≤ (q : ℝ)
  refine L.opNorm_le_bound q.2 fun v => ?_
  rw [hMatrix v]
  exact krawczyk_matrix_norm_le_of_row_sum M q q.2 hRows v

/-- If `I - A J` contracts, then the square preconditioner `A` is injective. -/
private theorem krawczyk_preconditioner_injective {n : ℕ} (A J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {q : ℝ} (hq : q < 1) (h : ∀ v, ‖v - A (J v)‖ ≤ q * ‖v‖) : Function.Injective A := by
  have hAJ : Function.Injective (A.comp J) := by
    intro u v huv
    have hzero : A (J (u - v)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact huv
    have hBound := h (u - v)
    rw [hzero, sub_zero] at hBound
    by_contra hne
    have hPos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith only [hBound, mul_lt_mul_of_pos_right hq hPos]
  have hSurj : Function.Surjective (A.comp J) := LinearMap.injective_iff_surjective.mp hAJ
  exact LinearMap.injective_iff_surjective.mpr (fun y => by
    obtain ⟨v, hv⟩ := hSurj y
    exact ⟨J v, hv⟩)

/-- Coordinatewise bounds on the derivative of the correction map along the box's
displacements imply the interval inclusion used in the Krawczyk check. -/
theorem krawczyk_mapsTo_of_interval_derivative {n : ℕ}
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (lower upper center l u : Fin n → ℝ)
    (hCenter : center ∈ Set.Icc lower upper)
    (hDiff : ∀ y ∈ Set.Icc lower upper, DifferentiableAt ℝ G y)
    (hBounds : ∀ x ∈ Set.Icc lower upper, ∀ y ∈ Set.Icc lower upper, ∀ i,
      fderiv ℝ G y (x - center) i ∈ Set.Icc (l i) (u i))
    (hInclusion : ∀ i, lower i ≤ G center i + l i ∧ G center i + u i ≤ upper i) :
    MapsTo G (Set.Icc lower upper) (Set.Icc lower upper) := by
  intro x hx
  let path := fun t : ℝ => center + t • (x - center)
  have hPath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : path t ∈ Set.Icc lower upper := by
    have h := (convex_Icc (𝕜 := ℝ) lower upper) hCenter hx (sub_nonneg.mpr ht.2) ht.1
      (by ring : 1 - t + t = 1)
    have he : (1 - t) • center + t • x = path t := by
      funext i
      simp only [path, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact he ▸ h
  have hp (t : ℝ) : HasDerivAt path (x - center) t := by
    refine (((hasDerivAt_id t).smul_const (x - center)).const_add center).congr_deriv ?_
    exact one_smul ℝ _
  have h0 : path 0 = center := by simp [path]
  have h1 : path 1 = x := by
    funext i
    simp only [path, one_smul, Pi.add_apply, Pi.sub_apply]
    ring
  have hCoord (i : Fin n) : G x i - G center i ∈ Set.Icc (l i) (u i) := by
    let g := fun t : ℝ => G (path t) i
    have hDer (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt g (fderiv ℝ G (path t) (x - center) i) t := by
      let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hG := (hDiff (path t) (hPath t ht)).hasFDerivAt.comp_hasDerivAt t (hp t)
      exact proj.hasFDerivAt.comp_hasDerivAt t hG
    obtain ⟨t, ht, hSlope⟩ := exists_deriv_eq_slope g (show (0 : ℝ) < 1 by norm_num)
      (fun s hs => (hDer s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hDer s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have h := hBounds x hx (path t) (hPath t ht') i
    rw [← (hDer t ht').deriv, hSlope] at h
    simpa [g, h0, h1] using h
  exact ⟨fun i => by linarith [(hCoord i).1, (hInclusion i).1],
    fun i => by linarith [(hCoord i).2, (hInclusion i).2]⟩

/-- A certified box invariant under the preconditioned correction contains one exact root. -/
theorem bssc_krawczyk_root_of_norm_bounds {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (A J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (box : Set (Fin n → ℝ)) (center : Fin n → ℝ) (hCenter : center ∈ box)
    (hClosed : IsClosed box) (hConvex : Convex ℝ box) (q : ℝ≥0) (hq : q < 1)
    (hJac : ∀ v, ‖v - A (J v)‖ ≤ (q : ℝ) * ‖v‖)
    (hBox : MapsTo (fun x => x - A (F x)) box box)
    (hDiff : ∀ x ∈ box, DifferentiableAt ℝ (fun x => x - A (F x)) x)
    (hBound : ∀ x ∈ box, ‖fderiv ℝ (fun x => x - A (F x)) x‖₊ ≤ q) :
    ∃! x, x ∈ box ∧ F x = 0 := by
  let G (x : Fin n → ℝ) := x - A (F x)
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  have hA := krawczyk_preconditioner_injective A J hq' hJac
  have hLip : LipschitzOnWith q G box := Convex.lipschitzOnWith_of_nnNorm_fderiv_le hDiff hBound hConvex
  have hMap : MapsTo G box box := hBox
  have hCon : ContractingWith q (hMap.restrict G box box) := ⟨hq, hLip.mapsToRestrict hMap⟩
  obtain ⟨x, hx, hxFix, _, _⟩ := hCon.exists_fixedPoint' hClosed.isComplete hMap hCenter (edist_ne_top _ _)
  have hFxZero : A (F x) = 0 := by
    have h : x - A (F x) = x := hxFix
    have he := congrArg (fun y => x - y) h
    rwa [sub_sub_cancel, sub_self] at he
  have hRoot : F x = 0 := by
    apply hA
    simpa only [map_zero] using hFxZero
  refine ⟨x, ⟨hx, hRoot⟩, ?_⟩
  rintro y ⟨hy, hyRoot⟩
  have hyFix : G y = y := by simp [G, hyRoot]
  have hDist := hLip.dist_le_mul y hy x hx
  rw [hyFix, hxFix] at hDist
  by_contra hne
  have hPos : 0 < dist y x := dist_pos.mpr hne
  nlinarith only [hDist, mul_lt_mul_of_pos_right hq' hPos]

/-- The coordinatewise inclusion and maximum row-sum checks in the interval
certificate imply a unique root of the original equation in the checked box. -/
theorem bssc_krawczyk_root_of_interval_bounds {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (A J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (lower upper center l u : Fin n → ℝ) (hCenter : center ∈ Set.Icc lower upper)
    (q : ℝ≥0) (hq : q < 1) (M : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hDiff : ∀ x ∈ Set.Icc lower upper, DifferentiableAt ℝ (fun y => y - A (F y)) x)
    (hCenterJac : ∀ v, v - A (J v) = fderiv ℝ (fun y => y - A (F y)) center v)
    (hMatrix : ∀ x ∈ Set.Icc lower upper, ∀ v,
      fderiv ℝ (fun y => y - A (F y)) x v = fun i => ∑ j, M x i j * v j)
    (hRows : ∀ x ∈ Set.Icc lower upper, ∀ i, ∑ j, |M x i j| ≤ (q : ℝ))
    (hRange : ∀ x ∈ Set.Icc lower upper, ∀ y ∈ Set.Icc lower upper, ∀ i,
      (∑ j, M y i j * (x j - center j)) ∈ Set.Icc (l i) (u i))
    (hInclusion : ∀ i, lower i ≤ (center - A (F center)) i + l i ∧
      (center - A (F center)) i + u i ≤ upper i) :
    ∃! x, x ∈ Set.Icc lower upper ∧ F x = 0 := by
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun y => y - A (F y)
  have hJac : ∀ v, ‖v - A (J v)‖ ≤ (q : ℝ) * ‖v‖ := by
    intro v
    rw [hCenterJac, hMatrix center hCenter]
    exact krawczyk_matrix_norm_le_of_row_sum (M center) q q.2 (hRows center hCenter) v
  have hBox : MapsTo G (Set.Icc lower upper) (Set.Icc lower upper) := by
    apply krawczyk_mapsTo_of_interval_derivative G lower upper center l u hCenter hDiff ?_ hInclusion
    intro x hx y hy i
    rw [hMatrix y hy]
    exact hRange x hx y hy i
  refine bssc_krawczyk_root_of_norm_bounds F A J (Set.Icc lower upper) center hCenter
    isClosed_Icc (convex_Icc lower upper) q hq hJac hBox hDiff ?_
  intro x hx
  exact krawczyk_operator_norm_le_of_row_sum (fderiv ℝ G x) (M x) q (hMatrix x hx) (hRows x hx)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.krawczyk_matrix_norm_le_of_row_sum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.krawczyk_mapsTo_of_interval_derivative,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.krawczyk_operator_norm_le_of_row_sum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_krawczyk_root_of_norm_bounds,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_krawczyk_root_of_interval_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
