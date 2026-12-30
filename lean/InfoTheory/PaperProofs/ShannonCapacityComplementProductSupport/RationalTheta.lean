import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExactTheta
import Lean.Util.CollectAxioms

/-!
# The exact theta formula over the rational Eberlein submatrix
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-- The normalized Eberlein polynomial evaluated in (mathbb Q). -/
def rationalNormEberlein (r k t s : ℕ) : ℚ :=
  (∑ u ∈ Finset.range (min t s + 1),
    (-1 : ℚ) ^ u * (Nat.choose t u : ℚ) * (Nat.choose (k - t) (s - u) : ℚ) *
      (Nat.choose (r - k - t) (s - u) : ℚ)) /
    ((Nat.choose k s : ℚ) * (Nat.choose (r - k) s : ℚ))

/-- The rational matrix (A_{j,i}=P_{t_i,s_j}) in Theorem 2. -/
def rationalEberleinSubmatrix (r p m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun j i => rationalNormEberlein r ((m + 1) * p - 1) ((i.1 + 1) * p) ((m - j.1) * p)

private lemma rationalEberleinSubmatrix_cast (r p m : ℕ) :
    (rationalEberleinSubmatrix r p m).map (Rat.castHom ℝ) = eberleinSubmatrix r p m := by
  ext j i
  simp only [Matrix.map_apply, rationalEberleinSubmatrix, eberleinSubmatrix,
    rationalNormEberlein, normEberlein, eberlein, johnsonValency,
    map_div₀, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]

/-- Theorem 2 in its printed rational-matrix formulation, including both relative-error
intervals and the exact complementary theta ratio. -/
theorem exact_lovasz_theta_rational_modIntGraph
    (hJSDP : JohnsonSchemeSDP) (hLovasz : LovaszComplementBounds)
    (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hr : 64 * ((m + 1) * p - 1) ^ 9 ≤ r) :
    let k := (m + 1) * p - 1
    let G := modIntGraph r k p
    let A := rationalEberleinSubmatrix r p m
    let u := (k : ℝ) ^ 9 / (r : ℝ)
    let B := ckp m p * (r : ℝ) ^ m
    let N := (Nat.choose r k : ℝ)
    IsUnit A.det ∧
    lovaszTheta Gᶜ = 1 + ∑ i : Fin m, (((-A)⁻¹.mulVec (fun _ => 1)) i : ℝ) ∧
    (1 - 32 * u) * B ≤ lovaszTheta Gᶜ ∧
    lovaszTheta Gᶜ ≤ (1 + 32 * u) * B ∧
    lovaszTheta G = N / lovaszTheta Gᶜ ∧
    (1 - 32 * u) * (N / B) ≤ lovaszTheta G ∧
    lovaszTheta G ≤ (1 + 32 * u) * (N / B) := by
  intro k G A u B N
  let AReal := eberleinSubmatrix r p m
  have hCast : A.map (Rat.castHom ℝ) = AReal := rationalEberleinSubmatrix_cast r p m
  obtain ⟨hReal, hValue, hLow, hHigh, hProd, hInvLow, hInvHigh⟩ :=
    exact_lovasz_theta_modIntGraph_complete hJSDP hLovasz r p m hp hm hr
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro h
    have hRealZero : AReal.det = 0 := by
      rw [← hCast]
      change ((Rat.castHom ℝ).mapMatrix A).det = 0
      rw [← RingHom.map_det, h, map_zero]
    exact hReal.ne_zero hRealZero)
  have hNeg : IsUnit (-A).det := by
    rw [Matrix.det_neg]
    exact (isUnit_neg_one.pow _).mul hA
  have hNegReal : IsUnit (-AReal).det := by
    rw [Matrix.det_neg]
    exact (isUnit_neg_one.pow _).mul hReal
  have hCastNeg : (-A).map (Rat.castHom ℝ) = -AReal := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hCast
    simpa [Matrix.map_apply, Matrix.neg_apply, map_neg] using congrArg Neg.neg h
  have hInvRight : (-AReal) * ((-A)⁻¹).map (Rat.castHom ℝ) = 1 := by
    rw [← hCastNeg, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hNeg]
    simp
  have hInvCast : ((-A)⁻¹).map (Rat.castHom ℝ) = (-AReal)⁻¹ := by
    calc
      _ = (-AReal)⁻¹ * ((-AReal) * ((-A)⁻¹).map (Rat.castHom ℝ)) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hNegReal).symm
      _ = _ := by rw [hInvRight, mul_one]
  have hVec (i : Fin m) :
      (((-A)⁻¹.mulVec (fun _ => 1)) i : ℝ) = ((-AReal)⁻¹.mulVec (fun _ => 1)) i := by
    have h := (Rat.castHom ℝ).map_mulVec ((-A)⁻¹) (fun _ => 1) i
    rw [hInvCast] at h
    simpa [Function.comp_def] using h
  exact ⟨hA, by simpa only [hVec] using hValue, hLow, hHigh, hProd, hInvLow, hInvHigh⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``exact_lovasz_theta_rational_modIntGraph
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
